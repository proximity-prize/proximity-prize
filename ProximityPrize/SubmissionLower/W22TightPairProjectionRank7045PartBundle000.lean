import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightPairstats001 : triStatsFast 132 36 36 15 = (40480, 3025176, 932392) := endProjstats001

theorem w22TightPairrank001 : triRankFastB 96 132 36 36 15 = 1148152 := endProjrank001

theorem w22TightPairug001 : pluckerUGFast 132 36 36 15 168 21 = (1829417, 89336347) := endProjug001

theorem w22TightPairug002 : pluckerUGFast 132 36 36 15 168 15 = (2055384, 91857180) := endProjug002

theorem w22TightPairstats002 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := endProjstats020

theorem w22TightPairrank002 : triRankFastB 96 131 39 39 14 = 1239500 := endProjrank020

theorem w22TightPairug003 : pluckerUGFast 131 39 39 14 170 12 = (2349362, 97510006) := endProjug033

theorem w22TightPairug004 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := endProjug034

theorem w22TightPairstats003 : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := w141stats003

theorem w22TightPairrank003 : triRankFastB 72 98 29 29 10 = 396986 := w141rank003

private def cML_w22TightPairug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w22TightPairug005 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205]
private theorem cMF_w22TightPairug005 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w22TightPairug005 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w22TightPairug005 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w22TightPairug005 := by decide +kernel
private theorem rl_w22TightPairug005 : buildRInf 7 220 200 1 = rIL_w22TightPairug005 := by decide +kernel
private theorem w22TightPairug005_0 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 130 0 0 = (137019, 1355432) := by decide +kernel
private theorem w22TightPairug005_1 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 104 137019 1355432 = (498508, 8610212) := by decide +kernel
private theorem w22TightPairug005_2 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 78 498508 8610212 = (717974, 18467748) := by decide +kernel
private theorem w22TightPairug005_3 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 52 717974 18467748 = (790470, 23443689) := by decide +kernel
private theorem w22TightPairug005_4 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 26 790470 23443689 = (791356, 23523505) := by decide +kernel
private theorem w22TightPairug005_5 : pluckerChunk 98 29 29 10 127 7 14 cML_w22TightPairug005 rIL_w22TightPairug005 220 26 0 791356 23523505 = (791356, 23523505) := by decide +kernel
theorem w22TightPairug005 : pluckerUGFast 98 29 29 10 127 7 = (791356, 23523505) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug005 root_w22TightPairug005 cm_w22TightPairug005 rl_w22TightPairug005
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug005_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug005_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug005_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug005_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug005_4]
  exact w22TightPairug005_5

theorem w22TightPairug006 : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := w141ug006

theorem w22TightPairstats004 : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := w21Longstats008


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightPairrank004 : triRankFastB 54 74 21 21 7 = 124244 := w21Longrank008

theorem w22TightPairug007 : pluckerUGFast 74 21 21 7 95 3 = (274792, 5748782) := w21Longug015

theorem w22TightPairug008 : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := w21Longug016

theorem w22TightPairstats005 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := endProjstats005

theorem w22TightPairrank005 : triRankFastB 45 62 17 17 5 = 57030 := endProjrank005

theorem w22TightPairug009 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := endProjug009

theorem w22TightPairug010 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := endProjug010

theorem w22TightPairstats006 : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := endProjstats006

theorem w22TightPairrank006 : triRankFastB 73 100 31 31 13 = 483585 := endProjrank006

private def cML_w22TightPairug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w22TightPairug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem cMF_w22TightPairug011 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w22TightPairug011 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w22TightPairug011 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w22TightPairug011 := by decide +kernel
private theorem rl_w22TightPairug011 : buildRInf 8 266 200 1 = rIL_w22TightPairug011 := by decide +kernel
private theorem w22TightPairug011_0 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 136 0 0 = (139825, 1516885) := by decide +kernel
private theorem w22TightPairug011_1 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 110 139825 1516885 = (580523, 10114224) := by decide +kernel
private theorem w22TightPairug011_2 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 84 580523 10114224 = (860777, 22391853) := by decide +kernel
private theorem w22TightPairug011_3 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 58 860777 22391853 = (962506, 29295381) := by decide +kernel
private theorem w22TightPairug011_4 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 32 962506 29295381 = (965241, 29538757) := by decide +kernel
private theorem w22TightPairug011_5 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 26 6 965241 29538757 = (965241, 29538757) := by decide +kernel
private theorem w22TightPairug011_6 : pluckerChunk 100 31 31 13 131 8 16 cML_w22TightPairug011 rIL_w22TightPairug011 266 6 0 965241 29538757 = (965241, 29538757) := by decide +kernel
theorem w22TightPairug011 : pluckerUGFast 100 31 31 13 131 8 = (965241, 29538757) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug011 root_w22TightPairug011 cm_w22TightPairug011 rl_w22TightPairug011
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug011_5]
  exact w22TightPairug011_6

theorem w22TightPairug012 : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := endProjug012

theorem w22TightPairstats007 : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := w141stats055

theorem w22TightPairrank007 : triRankFastB 47 64 19 19 7 = 80835 := w141rank055


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22TightPairug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w22TightPairug013 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem cMF_w22TightPairug013 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w22TightPairug013 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w22TightPairug013 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w22TightPairug013 := by decide +kernel
private theorem rl_w22TightPairug013 : buildRInf 3 104 200 1 = rIL_w22TightPairug013 := by decide +kernel
private theorem w22TightPairug013_0 : pluckerChunk 64 19 19 7 83 3 10 cML_w22TightPairug013 rIL_w22TightPairug013 104 26 76 0 0 = (71830, 489246) := by decide +kernel
private theorem w22TightPairug013_1 : pluckerChunk 64 19 19 7 83 3 10 cML_w22TightPairug013 rIL_w22TightPairug013 104 26 50 71830 489246 = (156415, 2392057) := by decide +kernel
private theorem w22TightPairug013_2 : pluckerChunk 64 19 19 7 83 3 10 cML_w22TightPairug013 rIL_w22TightPairug013 104 26 24 156415 2392057 = (174560, 3191231) := by decide +kernel
private theorem w22TightPairug013_3 : pluckerChunk 64 19 19 7 83 3 10 cML_w22TightPairug013 rIL_w22TightPairug013 104 24 0 174560 3191231 = (174560, 3191231) := by decide +kernel
theorem w22TightPairug013 : pluckerUGFast 64 19 19 7 83 3 = (174560, 3191231) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug013 root_w22TightPairug013 cm_w22TightPairug013 rl_w22TightPairug013
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug013_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug013_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug013_2]
  exact w22TightPairug013_3

theorem w22TightPairug014 : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := w141ug111

theorem w22TightPairstats008 : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel

private theorem w22TightPairrank008_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
theorem w22TightPairrank008 : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact w22TightPairrank008_0

private def cML_w22TightPairug015 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w22TightPairug015 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_w22TightPairug015 : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w22TightPairug015 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w22TightPairug015 : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w22TightPairug015 := by decide +kernel
private theorem rl_w22TightPairug015 : buildRInf 1 54 200 1 = rIL_w22TightPairug015 := by decide +kernel
private theorem w22TightPairug015_0 : pluckerChunk 44 13 13 5 57 1 7 cML_w22TightPairug015 rIL_w22TightPairug015 54 26 44 0 0 = (30925, 190291) := by decide +kernel
private theorem w22TightPairug015_1 : pluckerChunk 44 13 13 5 57 1 7 cML_w22TightPairug015 rIL_w22TightPairug015 54 26 18 30925 190291 = (47381, 558209) := by decide +kernel
private theorem w22TightPairug015_2 : pluckerChunk 44 13 13 5 57 1 7 cML_w22TightPairug015 rIL_w22TightPairug015 54 18 0 47381 558209 = (47415, 559620) := by decide +kernel
theorem w22TightPairug015 : pluckerUGFast 44 13 13 5 57 1 = (47415, 559620) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug015 root_w22TightPairug015 cm_w22TightPairug015 rl_w22TightPairug015
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug015_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug015_1]
  exact w22TightPairug015_2

private def cML_w22TightPairug016 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w22TightPairug016 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w22TightPairug016 : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w22TightPairug016 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w22TightPairug016 : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w22TightPairug016 := by decide +kernel
private theorem rl_w22TightPairug016 : buildRInf 0 54 200 1 = rIL_w22TightPairug016 := by decide +kernel
private theorem w22TightPairug016_0 : pluckerChunk 44 13 13 5 57 0 7 cML_w22TightPairug016 rIL_w22TightPairug016 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem w22TightPairug016_1 : pluckerChunk 44 13 13 5 57 0 7 cML_w22TightPairug016 rIL_w22TightPairug016 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem w22TightPairug016_2 : pluckerChunk 44 13 13 5 57 0 7 cML_w22TightPairug016 rIL_w22TightPairug016 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
theorem w22TightPairug016 : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug016 root_w22TightPairug016 cm_w22TightPairug016 rl_w22TightPairug016
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug016_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug016_1]
  exact w22TightPairug016_2

theorem w22TightPairstats009 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := w21Longstats047

theorem w22TightPairrank009 : triRankFastB 29 40 11 11 4 = 12350 := w21Longrank047

theorem w22TightPairug017 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := w21Longug092

theorem w22TightPairstats010 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := endProjstats010

theorem w22TightPairrank010 : triRankFastB 81 111 32 32 14 = 652439 := endProjrank010

theorem w22TightPairug018 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := endProjug018

theorem w22TightPairug019 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := endProjug019


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightPairstats011 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel

private theorem w22TightPairrank011_0 : triRankChunk 94 40 40 17 70 59 0 = 351291 := by decide +kernel
private theorem w22TightPairrank011_1 : triRankChunk 94 40 40 17 59 0 351291 = 1294116 := by decide +kernel
theorem w22TightPairrank011 : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w22TightPairrank011_0]
  exact w22TightPairrank011_1

private def cML_w22TightPairug020 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w22TightPairug020 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_w22TightPairug020 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_w22TightPairug020 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w22TightPairug020 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_w22TightPairug020 := by decide +kernel
private theorem rl_w22TightPairug020 : buildRInf 24 432 200 1 = rIL_w22TightPairug020 := by decide +kernel
private theorem w22TightPairug020_0 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 182 0 0 = (160573, 4310417) := by decide +kernel
private theorem w22TightPairug020_1 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 156 160573 4310417 = (896917, 27879029) := by decide +kernel
private theorem w22TightPairug020_2 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 130 896917 27879029 = (1514521, 60845417) := by decide +kernel
private theorem w22TightPairug020_3 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 104 1514521 60845417 = (1840093, 86502872) := by decide +kernel
private theorem w22TightPairug020_4 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 78 1840093 86502872 = (1902157, 92812377) := by decide +kernel
private theorem w22TightPairug020_5 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 52 1902157 92812377 = (1902157, 92812377) := by decide +kernel
private theorem w22TightPairug020_6 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 26 1902157 92812377 = (1902157, 92812377) := by decide +kernel
private theorem w22TightPairug020_7 : pluckerChunk 128 40 40 17 168 24 20 cML_w22TightPairug020 rIL_w22TightPairug020 432 26 0 1902157 92812377 = (1902157, 92812377) := by decide +kernel
theorem w22TightPairug020 : pluckerUGFast 128 40 40 17 168 24 = (1902157, 92812377) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug020 root_w22TightPairug020 cm_w22TightPairug020 rl_w22TightPairug020
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug020_6]
  exact w22TightPairug020_7

private def cML_w22TightPairug021 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w22TightPairug021 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420]
private theorem cMF_w22TightPairug021 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_w22TightPairug021 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w22TightPairug021 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_w22TightPairug021 := by decide +kernel
private theorem rl_w22TightPairug021 : buildRInf 0 432 200 1 = rIL_w22TightPairug021 := by decide +kernel
private theorem w22TightPairug021_0 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 182 0 0 = (202069, 573425) := by decide +kernel
private theorem w22TightPairug021_1 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 156 202069 573425 = (1181139, 6751577) := by decide +kernel
private theorem w22TightPairug021_2 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 130 1181139 6751577 = (2174710, 26688879) := by decide +kernel
private theorem w22TightPairug021_3 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 104 2174710 26688879 = (2890489, 58343052) := by decide +kernel
private theorem w22TightPairug021_4 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 78 2890489 58343052 = (3314238, 87793492) := by decide +kernel
private theorem w22TightPairug021_5 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 52 3314238 87793492 = (3460618, 101424482) := by decide +kernel
private theorem w22TightPairug021_6 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 26 3460618 101424482 = (3466979, 102149761) := by decide +kernel
private theorem w22TightPairug021_7 : pluckerChunk 128 40 40 17 168 0 20 cML_w22TightPairug021 rIL_w22TightPairug021 432 26 0 3466979 102149761 = (3466979, 102149761) := by decide +kernel
theorem w22TightPairug021 : pluckerUGFast 128 40 40 17 168 0 = (3466979, 102149761) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug021 root_w22TightPairug021 cm_w22TightPairug021 rl_w22TightPairug021
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug021_6]
  exact w22TightPairug021_7

theorem w22TightPairstats012 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := endProjstats011

theorem w22TightPairrank012 : triRankFastB 69 94 29 29 12 = 382008 := endProjrank011

private def cML_w22TightPairug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w22TightPairug022 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_w22TightPairug022 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w22TightPairug022 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w22TightPairug022 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w22TightPairug022 := by decide +kernel
private theorem rl_w22TightPairug022 : buildRInf 14 234 200 1 = rIL_w22TightPairug022 := by decide +kernel
private theorem w22TightPairug022_0 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 26 126 0 0 = (119077, 2006983) := by decide +kernel
private theorem w22TightPairug022_1 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 26 100 119077 2006983 = (434848, 10608359) := by decide +kernel
private theorem w22TightPairug022_2 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 26 74 434848 10608359 = (597816, 19089936) := by decide +kernel
private theorem w22TightPairug022_3 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 26 48 597816 19089936 = (622092, 20874023) := by decide +kernel
private theorem w22TightPairug022_4 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 26 22 622092 20874023 = (622092, 20874023) := by decide +kernel
private theorem w22TightPairug022_5 : pluckerChunk 94 29 29 12 123 14 15 cML_w22TightPairug022 rIL_w22TightPairug022 234 22 0 622092 20874023 = (622092, 20874023) := by decide +kernel
theorem w22TightPairug022 : pluckerUGFast 94 29 29 12 123 14 = (622092, 20874023) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug022 root_w22TightPairug022 cm_w22TightPairug022 rl_w22TightPairug022
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug022_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug022_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug022_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug022_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug022_4]
  exact w22TightPairug022_5

theorem w22TightPairug023 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := endProjug021

theorem w22TightPairstats013 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := w21Longstats046

theorem w22TightPairrank013 : triRankFastB 47 64 20 20 8 = 89312 := w21Longrank046

theorem w22TightPairug024 : pluckerUGFast 64 20 20 8 84 4 = (185687, 3502084) := endProjug115

theorem w22TightPairug025 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := w21Longug090

theorem w22TightPairstats014 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := w21Longstats067


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightPairrank014 : triRankFastB 35 48 13 13 5 = 24204 := w21Longrank067

private def cML_w22TightPairug026 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w22TightPairug026 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47]
private theorem cMF_w22TightPairug026 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_w22TightPairug026 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w22TightPairug026 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_w22TightPairug026 := by decide +kernel
private theorem rl_w22TightPairug026 : buildRInf 2 54 200 1 = rIL_w22TightPairug026 := by decide +kernel
private theorem w22TightPairug026_0 : pluckerChunk 48 13 13 5 61 2 7 cML_w22TightPairug026 rIL_w22TightPairug026 54 26 48 0 0 = (33386, 251646) := by decide +kernel
private theorem w22TightPairug026_1 : pluckerChunk 48 13 13 5 61 2 7 cML_w22TightPairug026 rIL_w22TightPairug026 54 26 22 33386 251646 = (52676, 730525) := by decide +kernel
private theorem w22TightPairug026_2 : pluckerChunk 48 13 13 5 61 2 7 cML_w22TightPairug026 rIL_w22TightPairug026 54 22 0 52676 730525 = (52815, 736606) := by decide +kernel
theorem w22TightPairug026 : pluckerUGFast 48 13 13 5 61 2 = (52815, 736606) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug026 root_w22TightPairug026 cm_w22TightPairug026 rl_w22TightPairug026
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug026_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug026_1]
  exact w22TightPairug026_2

theorem w22TightPairug027 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := w21Longug132

theorem w22TightPairstats015 : triStatsFast 37 11 11 4 = (1300, 27480, 8810) := by decide +kernel

private theorem w22TightPairrank015_0 : triRankChunk 27 11 11 4 38 0 0 = 10510 := by decide +kernel
theorem w22TightPairrank015 : triRankFastB 27 37 11 11 4 = 10510 := by
  apply triRankFastB_of_chunk
  exact w22TightPairrank015_0

private def cML_w22TightPairug028 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_w22TightPairug028 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_w22TightPairug028 : cFastB 11 11 4 48 11 11 = 40 := by decide +kernel
private theorem root_w22TightPairug028 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_w22TightPairug028 : buildCMid 11 11 4 48 (nmin (37 + 1) 11) 0 = cML_w22TightPairug028 := by decide +kernel
private theorem rl_w22TightPairug028 : buildRInf 0 40 200 1 = rIL_w22TightPairug028 := by decide +kernel
private theorem w22TightPairug028_0 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightPairug028 rIL_w22TightPairug028 40 26 33 0 0 = (20451, 109186) := by decide +kernel
private theorem w22TightPairug028_1 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightPairug028 rIL_w22TightPairug028 40 26 7 20451 109186 = (27449, 251927) := by decide +kernel
private theorem w22TightPairug028_2 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightPairug028 rIL_w22TightPairug028 40 7 0 27449 251927 = (27449, 251927) := by decide +kernel
theorem w22TightPairug028 : pluckerUGFast 37 11 11 4 48 0 = (27449, 251927) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug028 root_w22TightPairug028 cm_w22TightPairug028 rl_w22TightPairug028
  rw [show 11 + 48 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug028_0]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug028_1]
  exact w22TightPairug028_2

theorem w22TightPairstats016 : triStatsFast 37 10 10 3 = (1056, 22072, 6326) := by decide +kernel

private theorem w22TightPairrank016_0 : triRankChunk 27 10 10 3 38 0 0 = 8676 := by decide +kernel
theorem w22TightPairrank016 : triRankFastB 27 37 10 10 3 = 8676 := by
  apply triRankFastB_of_chunk
  exact w22TightPairrank016_0

private def cML_w22TightPairug029 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_w22TightPairug029 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_w22TightPairug029 : cFastB 10 10 3 47 10 10 = 32 := by decide +kernel
private theorem root_w22TightPairug029 : Nat.sqrt 32 = 5 := by decide +kernel
private theorem cm_w22TightPairug029 : buildCMid 10 10 3 47 (nmin (37 + 1) 10) 0 = cML_w22TightPairug029 := by decide +kernel
private theorem rl_w22TightPairug029 : buildRInf 0 32 200 1 = rIL_w22TightPairug029 := by decide +kernel
private theorem w22TightPairug029_0 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightPairug029 rIL_w22TightPairug029 32 26 31 0 0 = (16917, 99167) := by decide +kernel
private theorem w22TightPairug029_1 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightPairug029 rIL_w22TightPairug029 32 26 5 16917 99167 = (21979, 207973) := by decide +kernel
private theorem w22TightPairug029_2 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightPairug029 rIL_w22TightPairug029 32 5 0 21979 207973 = (21979, 207973) := by decide +kernel
theorem w22TightPairug029 : pluckerUGFast 37 10 10 3 47 0 = (21979, 207973) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug029 root_w22TightPairug029 cm_w22TightPairug029 rl_w22TightPairug029
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug029_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug029_1]
  exact w22TightPairug029_2

theorem w22TightPairstats017 : triStatsFast 36 9 9 3 = (910, 18354, 4988) := by decide +kernel

private theorem w22TightPairrank017_0 : triRankChunk 26 9 9 3 37 0 0 = 7190 := by decide +kernel
theorem w22TightPairrank017 : triRankFastB 26 36 9 9 3 = 7190 := by
  apply triRankFastB_of_chunk
  exact w22TightPairrank017_0

private def cML_w22TightPairug030 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 25, 27]
private def rIL_w22TightPairug030 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem cMF_w22TightPairug030 : cFastB 9 9 3 45 9 9 = 28 := by decide +kernel
private theorem root_w22TightPairug030 : Nat.sqrt 28 = 5 := by decide +kernel
private theorem cm_w22TightPairug030 : buildCMid 9 9 3 45 (nmin (36 + 1) 9) 0 = cML_w22TightPairug030 := by decide +kernel
private theorem rl_w22TightPairug030 : buildRInf 0 28 200 1 = rIL_w22TightPairug030 := by decide +kernel
private theorem w22TightPairug030_0 : pluckerChunk 36 9 9 3 45 0 5 cML_w22TightPairug030 rIL_w22TightPairug030 28 26 28 0 0 = (14608, 90290) := by decide +kernel
private theorem w22TightPairug030_1 : pluckerChunk 36 9 9 3 45 0 5 cML_w22TightPairug030 rIL_w22TightPairug030 28 26 2 14608 90290 = (18323, 171827) := by decide +kernel
private theorem w22TightPairug030_2 : pluckerChunk 36 9 9 3 45 0 5 cML_w22TightPairug030 rIL_w22TightPairug030 28 2 0 18323 171827 = (18323, 171827) := by decide +kernel
theorem w22TightPairug030 : pluckerUGFast 36 9 9 3 45 0 = (18323, 171827) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug030 root_w22TightPairug030 cm_w22TightPairug030 rl_w22TightPairug030
  rw [show 9 + 45 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug030_0]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug030_1]
  exact w22TightPairug030_2

theorem w22TightPairstats018 : triStatsFast 34 9 9 3 = (854, 16366, 4672) := by decide +kernel


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22TightPairrank018_0 : triRankChunk 25 9 9 3 35 0 0 = 6588 := by decide +kernel
theorem w22TightPairrank018 : triRankFastB 25 34 9 9 3 = 6588 := by
  apply triRankFastB_of_chunk
  exact w22TightPairrank018_0

private def cML_w22TightPairug031 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 25, 27]
private def rIL_w22TightPairug031 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem cMF_w22TightPairug031 : cFastB 9 9 3 43 9 9 = 28 := by decide +kernel
private theorem root_w22TightPairug031 : Nat.sqrt 28 = 5 := by decide +kernel
private theorem cm_w22TightPairug031 : buildCMid 9 9 3 43 (nmin (34 + 1) 9) 0 = cML_w22TightPairug031 := by decide +kernel
private theorem rl_w22TightPairug031 : buildRInf 0 28 200 1 = rIL_w22TightPairug031 := by decide +kernel
private theorem w22TightPairug031_0 : pluckerChunk 34 9 9 3 43 0 5 cML_w22TightPairug031 rIL_w22TightPairug031 28 26 26 0 0 = (13468, 82162) := by decide +kernel
private theorem w22TightPairug031_1 : pluckerChunk 34 9 9 3 43 0 5 cML_w22TightPairug031 rIL_w22TightPairug031 28 26 0 13468 82162 = (16337, 143289) := by decide +kernel
theorem w22TightPairug031 : pluckerUGFast 34 9 9 3 43 0 = (16337, 143289) := by
  apply pluckerUGFast_of_chunk cMF_w22TightPairug031 root_w22TightPairug031 cm_w22TightPairug031 rl_w22TightPairug031
  rw [show 9 + 43 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22TightPairug031_0]
  exact w22TightPairug031_1


end Koala7039.Projection

end BundlePiece5
