import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22TightPairProjectionRank7045PartBundle000

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairstats001 : triStatsFast 132 36 36 15 = (40480, 3025176, 932392) := endProjstats001

theorem w23Pairrank001 : triRankFastB 96 132 36 36 15 = 1148152 := endProjrank001

theorem w23Pairug001 : pluckerUGFast 132 36 36 15 168 21 = (1829417, 89336347) := endProjug001

theorem w23Pairug002 : pluckerUGFast 132 36 36 15 168 15 = (2055384, 91857180) := endProjug002

theorem w23Pairstats002 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := endProjstats020

theorem w23Pairrank002 : triRankFastB 96 131 39 39 14 = 1239500 := endProjrank020

theorem w23Pairug003 : pluckerUGFast 131 39 39 14 170 12 = (2349362, 97510006) := endProjug033

theorem w23Pairug004 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := endProjug034

theorem w23Pairstats003 : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := endProjstats002

theorem w23Pairrank003 : triRankFastB 78 107 31 31 11 = 534959 := endProjrank002

private def cML_w23Pairug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w23Pairug005 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234]
private theorem cMF_w23Pairug005 : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w23Pairug005 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w23Pairug005 : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w23Pairug005 := by decide +kernel
private theorem rl_w23Pairug005 : buildRInf 8 252 200 1 = rIL_w23Pairug005 := by decide +kernel
private theorem w23Pairug005_0 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 143 0 0 = (151655, 1646420) := by decide +kernel
private theorem w23Pairug005_1 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 117 151655 1646420 = (612702, 10839184) := by decide +kernel
private theorem w23Pairug005_2 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 91 612702 10839184 = (921192, 24554626) := by decide +kernel
private theorem w23Pairug005_3 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 65 921192 24554626 = (1059369, 34127786) := by decide +kernel
private theorem w23Pairug005_4 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 39 1059369 34127786 = (1070820, 35163345) := by decide +kernel
private theorem w23Pairug005_5 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 26 13 1070820 35163345 = (1070820, 35163345) := by decide +kernel
private theorem w23Pairug005_6 : pluckerChunk 107 31 31 11 138 8 15 cML_w23Pairug005 rIL_w23Pairug005 252 13 0 1070820 35163345 = (1070820, 35163345) := by decide +kernel
theorem w23Pairug005 : pluckerUGFast 107 31 31 11 138 8 = (1070820, 35163345) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug005 root_w23Pairug005 cm_w23Pairug005 rl_w23Pairug005
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug005_5]
  exact w23Pairug005_6

theorem w23Pairug006 : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := endProjug004

theorem w23Pairstats004 : triStatsFast 84 24 24 8 = (11169, 533766, 165252) := endProjstats024


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairrank004 : triRankFastB 61 84 24 24 8 = 200655 := endProjrank024

theorem w23Pairug007 : pluckerUGFast 84 24 24 8 108 4 = (438912, 10598474) := endProjug041

theorem w23Pairug008 : pluckerUGFast 84 24 24 8 108 8 = (381174, 10401206) := endProjug042

theorem w23Pairstats005 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := w21Longstats014

theorem w23Pairrank005 : triRankFastB 48 66 18 18 6 = 75607 := w21Longrank014

theorem w23Pairug009 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := w21Longug026

theorem w23Pairug010 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := w21Longug027

theorem w23Pairstats006 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := endProjstats005

theorem w23Pairrank006 : triRankFastB 45 62 17 17 5 = 57030 := endProjrank005

theorem w23Pairug011 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := endProjug009

theorem w23Pairug012 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := endProjug010

theorem w23Pairstats007 : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := endProjstats006

theorem w23Pairrank007 : triRankFastB 73 100 31 31 13 = 483585 := endProjrank006


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairug013 : pluckerUGFast 100 31 31 13 131 8 = (965241, 29538757) := w22TightPairug011

theorem w23Pairug014 : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := endProjug012

theorem w23Pairstats008 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w21Longstats033

theorem w23Pairrank008 : triRankFastB 46 63 19 19 7 = 76935 := w21Longrank033

private def cML_w23Pairug015 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w23Pairug015 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_w23Pairug015 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w23Pairug015 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w23Pairug015 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w23Pairug015 := by decide +kernel
private theorem rl_w23Pairug015 : buildRInf 4 104 200 1 = rIL_w23Pairug015 := by decide +kernel
private theorem w23Pairug015_0 : pluckerChunk 63 19 19 7 82 4 10 cML_w23Pairug015 rIL_w23Pairug015 104 26 75 0 0 = (68803, 543778) := by decide +kernel
private theorem w23Pairug015_1 : pluckerChunk 63 19 19 7 82 4 10 cML_w23Pairug015 rIL_w23Pairug015 104 26 49 68803 543778 = (146539, 2402465) := by decide +kernel
private theorem w23Pairug015_2 : pluckerChunk 63 19 19 7 82 4 10 cML_w23Pairug015 rIL_w23Pairug015 104 26 23 146539 2402465 = (160076, 3010097) := by decide +kernel
private theorem w23Pairug015_3 : pluckerChunk 63 19 19 7 82 4 10 cML_w23Pairug015 rIL_w23Pairug015 104 23 0 160076 3010097 = (160076, 3010097) := by decide +kernel
theorem w23Pairug015 : pluckerUGFast 63 19 19 7 82 4 = (160076, 3010097) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug015 root_w23Pairug015 cm_w23Pairug015 rl_w23Pairug015
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug015_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug015_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug015_2]
  exact w23Pairug015_3

theorem w23Pairug016 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w21Longug065

theorem w23Pairstats009 : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := w22TightPairstats008

theorem w23Pairrank009 : triRankFastB 32 44 13 13 5 = 19749 := w22TightPairrank008

theorem w23Pairug017 : pluckerUGFast 44 13 13 5 57 1 = (47415, 559620) := w22TightPairug015

theorem w23Pairug018 : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := w22TightPairug016

theorem w23Pairstats010 : triStatsFast 36 10 10 4 = (1120, 22855, 6990) := endProjstats015

theorem w23Pairrank010 : triRankFastB 26 36 10 10 4 = 8700 := endProjrank015

theorem w23Pairug019 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := endProjug026


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairstats011 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := endProjstats010

theorem w23Pairrank011 : triRankFastB 81 111 32 32 14 = 652439 := endProjrank010

theorem w23Pairug020 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := endProjug018

theorem w23Pairug021 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := endProjug019

theorem w23Pairstats012 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := w22TightPairstats011

theorem w23Pairrank012 : triRankFastB 94 128 40 40 17 = 1294116 := w22TightPairrank011

private def cML_w23Pairug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w23Pairug022 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431]
private theorem cMF_w23Pairug022 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_w23Pairug022 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w23Pairug022 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_w23Pairug022 := by decide +kernel
private theorem rl_w23Pairug022 : buildRInf 22 432 200 1 = rIL_w23Pairug022 := by decide +kernel
private theorem w23Pairug022_0 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 182 0 0 = (164031, 4075077) := by decide +kernel
private theorem w23Pairug022_1 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 156 164031 4075077 = (919172, 26735239) := by decide +kernel
private theorem w23Pairug022_2 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 130 919172 26735239 = (1559266, 59634521) := by decide +kernel
private theorem w23Pairug022_3 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 104 1559266 59634521 = (1907328, 86394370) := by decide +kernel
private theorem w23Pairug022_4 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 78 1907328 86394370 = (1984094, 94074847) := by decide +kernel
private theorem w23Pairug022_5 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 52 1984094 94074847 = (1984094, 94074847) := by decide +kernel
private theorem w23Pairug022_6 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 26 1984094 94074847 = (1984094, 94074847) := by decide +kernel
private theorem w23Pairug022_7 : pluckerChunk 128 40 40 17 168 22 20 cML_w23Pairug022 rIL_w23Pairug022 432 26 0 1984094 94074847 = (1984094, 94074847) := by decide +kernel
theorem w23Pairug022 : pluckerUGFast 128 40 40 17 168 22 = (1984094, 94074847) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug022 root_w23Pairug022 cm_w23Pairug022 rl_w23Pairug022
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug022_6]
  exact w23Pairug022_7

theorem w23Pairug023 : pluckerUGFast 128 40 40 17 168 0 = (3466979, 102149761) := w22TightPairug021

theorem w23Pairstats013 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := endProjstats011

theorem w23Pairrank013 : triRankFastB 69 94 29 29 12 = 382008 := endProjrank011

private def cML_w23Pairug024 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w23Pairug024 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w23Pairug024 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w23Pairug024 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w23Pairug024 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w23Pairug024 := by decide +kernel
private theorem rl_w23Pairug024 : buildRInf 13 234 200 1 = rIL_w23Pairug024 := by decide +kernel
private theorem w23Pairug024_0 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 26 126 0 0 = (120806, 1915248) := by decide +kernel
private theorem w23Pairug024_1 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 26 100 120806 1915248 = (442737, 10358933) := by decide +kernel
private theorem w23Pairug024_2 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 26 74 442737 10358933 = (611971, 19001970) := by decide +kernel
private theorem w23Pairug024_3 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 26 48 611971 19001970 = (639727, 21019292) := by decide +kernel
private theorem w23Pairug024_4 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 26 22 639727 21019292 = (639727, 21019292) := by decide +kernel
private theorem w23Pairug024_5 : pluckerChunk 94 29 29 12 123 13 15 cML_w23Pairug024 rIL_w23Pairug024 234 22 0 639727 21019292 = (639727, 21019292) := by decide +kernel
theorem w23Pairug024 : pluckerUGFast 94 29 29 12 123 13 = (639727, 21019292) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug024 root_w23Pairug024 cm_w23Pairug024 rl_w23Pairug024
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug024_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug024_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug024_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug024_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug024_4]
  exact w23Pairug024_5

theorem w23Pairug025 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := endProjug021

theorem w23Pairstats014 : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := w21Longstats050


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairrank014 : triRankFastB 46 63 18 18 7 = 72280 := w21Longrank050

private def cML_w23Pairug026 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w23Pairug026 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w23Pairug026 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w23Pairug026 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w23Pairug026 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w23Pairug026 := by decide +kernel
private theorem rl_w23Pairug026 : buildRInf 6 96 200 1 = rIL_w23Pairug026 := by decide +kernel
private theorem w23Pairug026_0 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Pairug026 rIL_w23Pairug026 96 26 73 0 0 = (63109, 651136) := by decide +kernel
private theorem w23Pairug026_1 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Pairug026 rIL_w23Pairug026 96 26 47 63109 651136 = (127433, 2401274) := by decide +kernel
private theorem w23Pairug026_2 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Pairug026 rIL_w23Pairug026 96 26 21 127433 2401274 = (135664, 2792294) := by decide +kernel
private theorem w23Pairug026_3 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Pairug026 rIL_w23Pairug026 96 21 0 135664 2792294 = (135664, 2792294) := by decide +kernel
theorem w23Pairug026 : pluckerUGFast 63 18 18 7 81 6 = (135664, 2792294) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug026 root_w23Pairug026 cm_w23Pairug026 rl_w23Pairug026
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug026_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug026_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug026_2]
  exact w23Pairug026_3

theorem w23Pairug027 : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := w21Longug098

theorem w23Pairstats015 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := w21Longstats058

theorem w23Pairrank015 : triRankFastB 32 44 12 12 5 = 18003 := w21Longrank058

theorem w23Pairug028 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := w21Longug117

theorem w23Pairug029 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := w21Longug118

theorem w23Pairstats016 : triStatsFast 35 10 10 4 = (1085, 21595, 6765) := by decide +kernel

private theorem w23Pairrank016_0 : triRankChunk 26 10 10 4 36 0 0 = 8700 := by decide +kernel
theorem w23Pairrank016 : triRankFastB 26 35 10 10 4 = 8700 := by
  apply triRankFastB_of_chunk
  exact w23Pairrank016_0

private def cML_w23Pairug030 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_w23Pairug030 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_w23Pairug030 : cFastB 10 10 4 45 10 10 = 35 := by decide +kernel
private theorem root_w23Pairug030 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_w23Pairug030 : buildCMid 10 10 4 45 (nmin (35 + 1) 10) 0 = cML_w23Pairug030 := by decide +kernel
private theorem rl_w23Pairug030 : buildRInf 0 35 200 1 = rIL_w23Pairug030 := by decide +kernel
private theorem w23Pairug030_0 : pluckerChunk 35 10 10 4 45 0 5 cML_w23Pairug030 rIL_w23Pairug030 35 26 29 0 0 = (17025, 95897) := by decide +kernel
private theorem w23Pairug030_1 : pluckerChunk 35 10 10 4 45 0 5 cML_w23Pairug030 rIL_w23Pairug030 35 26 3 17025 95897 = (21595, 189926) := by decide +kernel
private theorem w23Pairug030_2 : pluckerChunk 35 10 10 4 45 0 5 cML_w23Pairug030 rIL_w23Pairug030 35 3 0 21595 189926 = (21595, 189926) := by decide +kernel
theorem w23Pairug030 : pluckerUGFast 35 10 10 4 45 0 = (21595, 189926) := by
  apply pluckerUGFast_of_chunk cMF_w23Pairug030 root_w23Pairug030 cm_w23Pairug030 rl_w23Pairug030
  rw [show 10 + 45 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug030_0]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23Pairug030_1]
  exact w23Pairug030_2

theorem w23Pairstats017 : triStatsFast 36 9 9 3 = (910, 18354, 4988) := w22TightPairstats017

theorem w23Pairrank017 : triRankFastB 26 36 9 9 3 = 7190 := w22TightPairrank017

theorem w23Pairug031 : pluckerUGFast 36 9 9 3 45 0 = (18323, 171827) := w22TightPairug030


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Pairstats018 : triStatsFast 34 9 9 3 = (854, 16366, 4672) := w22TightPairstats018

theorem w23Pairrank018 : triRankFastB 25 34 9 9 3 = 6588 := w22TightPairrank018

theorem w23Pairug032 : pluckerUGFast 34 9 9 3 43 0 = (16337, 143289) := w22TightPairug031


end Koala7039.Projection

end BundlePiece5
