import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W22LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle001
import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W23LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22TightTriad8ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22TightPairProjectionRank7045PartBundle000

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats001 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := w21Longstats020

theorem w23Triad8rank001 : triRankFastB 96 132 36 36 14 = 1125675 := w21Longrank020

theorem w23Triad8ug001 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := w21Longug038

theorem w23Triad8ug002 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := w21Longug039

theorem w23Triad8stats002 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := endProjstats026

theorem w23Triad8rank002 : triRankFastB 90 124 33 33 13 = 850199 := endProjrank026

theorem w23Triad8ug003 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := endProjug045

theorem w23Triad8ug004 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := endProjug046

theorem w23Triad8stats003 : triStatsFast 113 32 31 13 = (27358, 1757005, 556326) := by decide +kernel

private theorem w23Triad8rank003_0 : triRankChunk 83 32 31 13 70 44 0 = 250974 := by decide +kernel
private theorem w23Triad8rank003_1 : triRankChunk 83 32 31 13 44 0 250974 = 676798 := by decide +kernel
theorem w23Triad8rank003 : triRankFastB 83 113 32 31 13 = 676798 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w23Triad8rank003_0]
  exact w23Triad8rank003_1

private def cML_w23Triad8ug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277]
private def rIL_w23Triad8ug005 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_w23Triad8ug005 : cFastB 32 31 13 145 31 32 = 279 := by decide +kernel
private theorem root_w23Triad8ug005 : Nat.sqrt 279 = 16 := by decide +kernel
private theorem cm_w23Triad8ug005 : buildCMid 32 31 13 145 (nmin (113 + 1) 31) 0 = cML_w23Triad8ug005 := by decide +kernel
private theorem rl_w23Triad8ug005 : buildRInf 10 279 200 1 = rIL_w23Triad8ug005 := by decide +kernel
private theorem w23Triad8ug005_0 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 151 0 0 = (158844, 2040240) := by decide +kernel
private theorem w23Triad8ug005_1 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 125 158844 2040240 = (692226, 13448840) := by decide +kernel
private theorem w23Triad8ug005_2 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 99 692226 13448840 = (1064923, 30520947) := by decide +kernel
private theorem w23Triad8ug005_3 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 73 1064923 30520947 = (1249016, 43575575) := by decide +kernel
private theorem w23Triad8ug005_4 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 47 1249016 43575575 = (1273946, 45880359) := by decide +kernel
private theorem w23Triad8ug005_5 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 26 21 1273946 45880359 = (1273946, 45880359) := by decide +kernel
private theorem w23Triad8ug005_6 : pluckerChunk 113 32 31 13 145 10 16 cML_w23Triad8ug005 rIL_w23Triad8ug005 279 21 0 1273946 45880359 = (1273946, 45880359) := by decide +kernel
theorem w23Triad8ug005 : pluckerUGFast 113 32 31 13 145 10 = (1273946, 45880359) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug005 root_w23Triad8ug005 cm_w23Triad8ug005 rl_w23Triad8ug005
  rw [show 32 + 145 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_0]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_1]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_2]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_3]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_4]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug005_5]
  exact w23Triad8ug005_6

theorem w23Triad8stats004 : triStatsFast 96 28 27 10 = (17278, 945627, 301041) := w21Longstats012

theorem w23Triad8rank004 : triRankFastB 70 96 28 27 10 = 356305 := w21Longrank012


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug006 : pluckerUGFast 96 28 27 10 124 9 = (675462, 20860818) := w21Longug023

theorem w23Triad8stats005 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := w21Longstats017

theorem w23Triad8rank005 : triRankFastB 62 85 24 24 8 = 208305 := w21Longrank017

private def cML_w23Triad8ug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_w23Triad8ug007 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w23Triad8ug007 : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_w23Triad8ug007 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_w23Triad8ug007 : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_w23Triad8ug007 := by decide +kernel
private theorem rl_w23Triad8ug007 : buildRInf 4 153 200 1 = rIL_w23Triad8ug007 := by decide +kernel
private theorem w23Triad8ug007_0 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 26 107 0 0 = (115145, 816805) := by decide +kernel
private theorem w23Triad8ug007_1 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 26 81 115145 816805 = (325885, 5056711) := by decide +kernel
private theorem w23Triad8ug007_2 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 26 55 325885 5056711 = (433772, 9909650) := by decide +kernel
private theorem w23Triad8ug007_3 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 26 29 433772 9909650 = (450602, 11021547) := by decide +kernel
private theorem w23Triad8ug007_4 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 26 3 450602 11021547 = (450602, 11021547) := by decide +kernel
private theorem w23Triad8ug007_5 : pluckerChunk 85 24 24 8 109 4 12 cML_w23Triad8ug007 rIL_w23Triad8ug007 153 3 0 450602 11021547 = (450602, 11021547) := by decide +kernel
theorem w23Triad8ug007 : pluckerUGFast 85 24 24 8 109 4 = (450602, 11021547) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug007 root_w23Triad8ug007 cm_w23Triad8ug007 rl_w23Triad8ug007
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug007_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug007_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug007_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug007_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug007_4]
  exact w23Triad8ug007_5

theorem w23Triad8ug008 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := w21Longug033

theorem w23Triad8stats006 : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := w21Longstats008

theorem w23Triad8rank006 : triRankFastB 54 74 21 21 7 = 124244 := w21Longrank008

theorem w23Triad8ug009 : pluckerUGFast 74 21 21 7 95 2 = (288685, 5776340) := endProjug043

theorem w23Triad8ug010 : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := w21Longug016

theorem w23Triad8stats007 : triStatsFast 129 35 35 12 = (35100, 2561416, 764582) := w22Longstats009

theorem w23Triad8rank007 : triRankFastB 94 129 35 35 12 = 979550 := w22Longrank009

theorem w23Triad8ug011 : pluckerUGFast 129 35 35 12 164 23 = (1478240, 73130250) := w22Longug016

theorem w23Triad8ug012 : pluckerUGFast 129 35 35 12 164 11 = (1879629, 77273194) := w22Longug017


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats008 : triStatsFast 88 25 25 8 = (12393, 620028, 189864) := endProjstats076

theorem w23Triad8rank008 : triRankFastB 64 88 25 25 8 = 234225 := endProjrank076

private def cML_w23Triad8ug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_w23Triad8ug013 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w23Triad8ug013 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem root_w23Triad8ug013 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem cm_w23Triad8ug013 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_w23Triad8ug013 := by decide +kernel
private theorem rl_w23Triad8ug013 : buildRInf 5 162 200 1 = rIL_w23Triad8ug013 := by decide +kernel
private theorem w23Triad8ug013_0 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 26 112 0 0 = (119047, 959534) := by decide +kernel
private theorem w23Triad8ug013_1 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 26 86 119047 959534 = (350113, 5765515) := by decide +kernel
private theorem w23Triad8ug013_2 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 26 60 350113 5765515 = (472209, 11358830) := by decide +kernel
private theorem w23Triad8ug013_3 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 26 34 472209 11358830 = (494490, 12859838) := by decide +kernel
private theorem w23Triad8ug013_4 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 26 8 494490 12859838 = (494490, 12859838) := by decide +kernel
private theorem w23Triad8ug013_5 : pluckerChunk 88 25 25 8 113 5 12 cML_w23Triad8ug013 rIL_w23Triad8ug013 162 8 0 494490 12859838 = (494490, 12859838) := by decide +kernel
theorem w23Triad8ug013 : pluckerUGFast 88 25 25 8 113 5 = (494490, 12859838) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug013 root_w23Triad8ug013 cm_w23Triad8ug013 rl_w23Triad8ug013
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug013_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug013_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug013_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug013_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug013_4]
  exact w23Triad8ug013_5

theorem w23Triad8ug014 : pluckerUGFast 88 25 25 8 113 8 = (447884, 12688439) := endProjug150

theorem w23Triad8ug015 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := w21Longug032

theorem w23Triad8stats009 : triStatsFast 77 21 21 6 = (7560, 329336, 95452) := w22Longstats008

theorem w23Triad8rank009 : triRankFastB 56 77 21 21 6 = 126252 := w22Longrank008

theorem w23Triad8ug016 : pluckerUGFast 77 21 21 6 98 6 = (247716, 6033578) := w22Longug015

theorem w23Triad8stats010 : triStatsFast 154 43 43 14 = (60075, 5250525, 1595265) := endProjstats029

theorem w23Triad8rank010 : triRankFastB 112 154 43 43 14 = 1981050 := endProjrank029

theorem w23Triad8ug017 : pluckerUGFast 154 43 43 14 197 28 = (2984927, 176351421) := endProjug051

theorem w23Triad8ug018 : pluckerUGFast 154 43 43 14 197 14 = (3778354, 186454352) := endProjug052

theorem w23Triad8ug019 : pluckerUGFast 77 21 21 6 98 3 = (278860, 6117183) := w22Longug014


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats011 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := w21Longstats014

theorem w23Triad8rank011 : triRankFastB 48 66 18 18 6 = 75607 := w21Longrank014

theorem w23Triad8ug020 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := w21Longug026

theorem w23Triad8ug021 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := w21Longug027

theorem w23Triad8stats012 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := w21Longstats018

theorem w23Triad8rank012 : triRankFastB 47 65 17 17 5 = 62958 := w21Longrank018

theorem w23Triad8ug022 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := w21Longug034

theorem w23Triad8ug023 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := w21Longug035

theorem w23Triad8stats013 : triStatsFast 88 23 23 8 = (11160, 553200, 159660) := w22Longstats011

theorem w23Triad8rank013 : triRankFastB 64 88 23 23 8 = 213660 := w22Longrank011

theorem w23Triad8ug024 : pluckerUGFast 88 23 23 8 111 7 = (415380, 11650318) := w22Longug020

theorem w23Triad8stats014 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := endProjstats080

theorem w23Triad8rank014 : triRankFastB 69 94 30 30 13 = 406399 := endProjrank080


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w23Triad8ug025 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w23Triad8ug025 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245]
private theorem cMF_w23Triad8ug025 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_w23Triad8ug025 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w23Triad8ug025 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_w23Triad8ug025 := by decide +kernel
private theorem rl_w23Triad8ug025 : buildRInf 9 252 200 1 = rIL_w23Triad8ug025 := by decide +kernel
private theorem w23Triad8ug025_0 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 26 128 0 0 = (127722, 1513728) := by decide +kernel
private theorem w23Triad8ug025_1 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 26 102 127722 1513728 = (501639, 9439077) := by decide +kernel
private theorem w23Triad8ug025_2 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 26 76 501639 9439077 = (716685, 19277659) := by decide +kernel
private theorem w23Triad8ug025_3 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 26 50 716685 19277659 = (769194, 22869352) := by decide +kernel
private theorem w23Triad8ug025_4 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 26 24 769194 22869352 = (769201, 22870001) := by decide +kernel
private theorem w23Triad8ug025_5 : pluckerChunk 94 30 30 13 124 9 15 cML_w23Triad8ug025 rIL_w23Triad8ug025 252 24 0 769201 22870001 = (769201, 22870001) := by decide +kernel
theorem w23Triad8ug025 : pluckerUGFast 94 30 30 13 124 9 = (769201, 22870001) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug025 root_w23Triad8ug025 cm_w23Triad8ug025 rl_w23Triad8ug025
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug025_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug025_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug025_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug025_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug025_4]
  exact w23Triad8ug025_5

theorem w23Triad8ug026 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := endProjug160

theorem w23Triad8stats015 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := w21Longstats022

theorem w23Triad8rank015 : triRankFastB 52 71 22 22 9 = 130596 := w21Longrank022

theorem w23Triad8ug027 : pluckerUGFast 71 22 22 9 93 3 = (292225, 5750631) := endProjug068

theorem w23Triad8ug028 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := w21Longug043

theorem w23Triad8stats016 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := w21Longstats034

theorem w23Triad8rank016 : triRankFastB 39 53 16 16 6 = 41306 := w21Longrank034

theorem w23Triad8ug029 : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := endProjug070

theorem w23Triad8stats017 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := w21Longstats025

theorem w23Triad8rank017 : triRankFastB 70 96 27 27 10 = 342650 := w21Longrank025

theorem w23Triad8ug030 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := w21Longug047

theorem w23Triad8ug031 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := w21Longug048


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug032 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := w21Longug050

theorem w23Triad8stats018 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := w21Longstats024

theorem w23Triad8rank018 : triRankFastB 35 48 14 14 6 = 27566 := w21Longrank024

theorem w23Triad8ug033 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := w21Longug046

theorem w23Triad8stats019 : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := endProjstats041

theorem w23Triad8rank019 : triRankFastB 60 82 25 25 10 = 218786 := endProjrank041

theorem w23Triad8ug034 : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := endProjug076

theorem w23Triad8ug035 : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := endProjug077

theorem w23Triad8stats020 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := w22Longstats025

theorem w23Triad8rank020 : triRankFastB 78 107 31 31 12 = 551563 := w22Longrank025

theorem w23Triad8ug036 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := w22Longug047

theorem w23Triad8ug037 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := w22Longug048

theorem w23Triad8stats021 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := w141stats048


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8rank021 : triRankFastB 74 101 31 31 13 = 499146 := w141rank048

theorem w23Triad8ug038 : pluckerUGFast 101 31 31 13 132 15 = (816564, 29409661) := w23Longug046

theorem w23Triad8ug039 : pluckerUGFast 101 31 31 13 132 2 = (1218130, 31261451) := w23Longug047

theorem w23Triad8stats022 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := w21Longstats029

theorem w23Triad8rank022 : triRankFastB 52 71 21 21 9 = 123194 := w21Longrank029

theorem w23Triad8ug040 : pluckerUGFast 71 21 21 9 92 4 = (259680, 5396591) := w22Longug051

theorem w23Triad8ug041 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := w21Longug057

theorem w23Triad8ug042 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := w21Longug063

theorem w23Triad8stats023 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := w21Longstats031

theorem w23Triad8rank023 : triRankFastB 30 41 12 12 5 = 15555 := w21Longrank031

theorem w23Triad8ug043 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := w21Longug060

theorem w23Triad8stats024 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := w21Longstats032

theorem w23Triad8rank024 : triRankFastB 62 85 24 24 9 = 217615 := w21Longrank032


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug044 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := w21Longug061

theorem w23Triad8ug045 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := w21Longug062

theorem w23Triad8stats025 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w21Longstats033

theorem w23Triad8rank025 : triRankFastB 46 63 19 19 7 = 76935 := w21Longrank033

theorem w23Triad8ug046 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := w21Longug064

theorem w23Triad8ug047 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w21Longug065

theorem w23Triad8stats026 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := endProjstats007

theorem w23Triad8rank026 : triRankFastB 47 64 19 19 8 = 83879 := endProjrank007

private def cML_w23Triad8ug048 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w23Triad8ug048 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_w23Triad8ug048 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w23Triad8ug048 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w23Triad8ug048 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w23Triad8ug048 := by decide +kernel
private theorem rl_w23Triad8ug048 : buildRInf 6 108 200 1 = rIL_w23Triad8ug048 := by decide +kernel
private theorem w23Triad8ug048_0 : pluckerChunk 64 19 19 8 83 6 10 cML_w23Triad8ug048 rIL_w23Triad8ug048 108 26 76 0 0 = (68803, 685629) := by decide +kernel
private theorem w23Triad8ug048_1 : pluckerChunk 64 19 19 8 83 6 10 cML_w23Triad8ug048 rIL_w23Triad8ug048 108 26 50 68803 685629 = (145503, 2701149) := by decide +kernel
private theorem w23Triad8ug048_2 : pluckerChunk 64 19 19 8 83 6 10 cML_w23Triad8ug048 rIL_w23Triad8ug048 108 26 24 145503 2701149 = (157098, 3245360) := by decide +kernel
private theorem w23Triad8ug048_3 : pluckerChunk 64 19 19 8 83 6 10 cML_w23Triad8ug048 rIL_w23Triad8ug048 108 24 0 157098 3245360 = (157098, 3245360) := by decide +kernel
theorem w23Triad8ug048 : pluckerUGFast 64 19 19 8 83 6 = (157098, 3245360) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug048 root_w23Triad8ug048 cm_w23Triad8ug048 rl_w23Triad8ug048
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug048_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug048_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug048_2]
  exact w23Triad8ug048_3

theorem w23Triad8ug049 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := endProjug014

theorem w23Triad8stats027 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := w21Longstats044

theorem w23Triad8rank027 : triRankFastB 68 93 27 27 10 = 320473 := w21Longrank044

theorem w23Triad8ug050 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := w21Longug085


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug051 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := w21Longug086

theorem w23Triad8stats028 : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := w141stats065

theorem w23Triad8rank028 : triRankFastB 70 96 28 28 11 = 369137 := w141rank065

private def cML_w23Triad8ug052 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w23Triad8ug052 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_w23Triad8ug052 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w23Triad8ug052 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w23Triad8ug052 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w23Triad8ug052 := by decide +kernel
private theorem rl_w23Triad8ug052 : buildRInf 14 216 200 1 = rIL_w23Triad8ug052 := by decide +kernel
private theorem w23Triad8ug052_0 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 26 126 0 0 = (122313, 2062687) := by decide +kernel
private theorem w23Triad8ug052_1 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 26 100 122313 2062687 = (424786, 10546124) := by decide +kernel
private theorem w23Triad8ug052_2 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 26 74 424786 10546124 = (583776, 18988480) := by decide +kernel
private theorem w23Triad8ug052_3 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 26 48 583776 18988480 = (610814, 21008778) := by decide +kernel
private theorem w23Triad8ug052_4 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 26 22 610814 21008778 = (610814, 21008778) := by decide +kernel
private theorem w23Triad8ug052_5 : pluckerChunk 96 28 28 11 124 14 14 cML_w23Triad8ug052 rIL_w23Triad8ug052 216 22 0 610814 21008778 = (610814, 21008778) := by decide +kernel
theorem w23Triad8ug052 : pluckerUGFast 96 28 28 11 124 14 = (610814, 21008778) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug052 root_w23Triad8ug052 cm_w23Triad8ug052 rl_w23Triad8ug052
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug052_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug052_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug052_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug052_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug052_4]
  exact w23Triad8ug052_5

private def cML_w23Triad8ug053 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w23Triad8ug053 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem cMF_w23Triad8ug053 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w23Triad8ug053 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w23Triad8ug053 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w23Triad8ug053 := by decide +kernel
private theorem rl_w23Triad8ug053 : buildRInf 1 216 200 1 = rIL_w23Triad8ug053 := by decide +kernel
private theorem w23Triad8ug053_0 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 26 126 0 0 = (144758, 557862) := by decide +kernel
private theorem w23Triad8ug053_1 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 26 100 144758 557862 = (540309, 5216423) := by decide +kernel
private theorem w23Triad8ug053_2 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 26 74 540309 5216423 = (804209, 14385037) := by decide +kernel
private theorem w23Triad8ug053_3 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 26 48 804209 14385037 = (922377, 21381881) := by decide +kernel
private theorem w23Triad8ug053_4 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 26 22 922377 21381881 = (933834, 22292835) := by decide +kernel
private theorem w23Triad8ug053_5 : pluckerChunk 96 28 28 11 124 1 14 cML_w23Triad8ug053 rIL_w23Triad8ug053 216 22 0 933834 22292835 = (933834, 22292835) := by decide +kernel
theorem w23Triad8ug053 : pluckerUGFast 96 28 28 11 124 1 = (933834, 22292835) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug053 root_w23Triad8ug053 cm_w23Triad8ug053 rl_w23Triad8ug053
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug053_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug053_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug053_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug053_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug053_4]
  exact w23Triad8ug053_5

theorem w23Triad8stats029 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := w141stats067

theorem w23Triad8rank029 : triRankFastB 42 57 17 17 7 = 54795 := w141rank067

private def cML_w23Triad8ug054 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w23Triad8ug054 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_w23Triad8ug054 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w23Triad8ug054 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w23Triad8ug054 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w23Triad8ug054 := by decide +kernel
private theorem rl_w23Triad8ug054 : buildRInf 4 88 200 1 = rIL_w23Triad8ug054 := by decide +kernel
private theorem w23Triad8ug054_0 : pluckerChunk 57 17 17 7 74 4 9 cML_w23Triad8ug054 rIL_w23Triad8ug054 88 26 65 0 0 = (55142, 464790) := by decide +kernel
private theorem w23Triad8ug054_1 : pluckerChunk 57 17 17 7 74 4 9 cML_w23Triad8ug054 rIL_w23Triad8ug054 88 26 39 55142 464790 = (105244, 1724906) := by decide +kernel
private theorem w23Triad8ug054_2 : pluckerChunk 57 17 17 7 74 4 9 cML_w23Triad8ug054 rIL_w23Triad8ug054 88 26 13 105244 1724906 = (109157, 1899879) := by decide +kernel
private theorem w23Triad8ug054_3 : pluckerChunk 57 17 17 7 74 4 9 cML_w23Triad8ug054 rIL_w23Triad8ug054 88 13 0 109157 1899879 = (109157, 1899879) := by decide +kernel
theorem w23Triad8ug054 : pluckerUGFast 57 17 17 7 74 4 = (109157, 1899879) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug054 root_w23Triad8ug054 cm_w23Triad8ug054 rl_w23Triad8ug054
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug054_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug054_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug054_2]
  exact w23Triad8ug054_3

theorem w23Triad8ug055 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := w141ug132

theorem w23Triad8stats030 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := w22TightTriad8stats036

theorem w23Triad8rank030 : triRankFastB 31 42 12 12 5 = 16755 := w22TightTriad8rank036

theorem w23Triad8ug056 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := w22TightTriad8ug069

theorem w23Triad8ug057 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := w22TightTriad8ug070


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats031 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := w21Longstats039

theorem w23Triad8rank031 : triRankFastB 27 37 10 10 4 = 9470 := w21Longrank039

theorem w23Triad8ug058 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := w21Longug076

theorem w23Triad8stats032 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := w21Longstats040

theorem w23Triad8rank032 : triRankFastB 59 81 23 23 8 = 177300 := w21Longrank040

theorem w23Triad8ug059 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := w21Longug077

theorem w23Triad8ug060 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := w21Longug078

theorem w23Triad8stats033 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := w21Longstats042

theorem w23Triad8rank033 : triRankFastB 40 55 16 16 6 = 43771 := w21Longrank042

theorem w23Triad8ug061 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := w21Longug081

theorem w23Triad8ug062 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := w21Longug082

theorem w23Triad8stats034 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := w21Longstats043

theorem w23Triad8rank034 : triRankFastB 36 49 14 14 5 = 28020 := w21Longrank043


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug063 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := w21Longug083

theorem w23Triad8ug064 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := w21Longug084

theorem w23Triad8stats035 : triStatsFast 79 24 24 10 = (11220, 508145, 171050) := w23Longstats039

theorem w23Triad8rank035 : triRankFastB 58 79 24 24 10 = 192276 := w23Longrank039

theorem w23Triad8ug065 : pluckerUGFast 79 24 24 10 103 11 = (320269, 8914605) := w23Longug076

theorem w23Triad8ug066 : pluckerUGFast 79 24 24 10 103 0 = (507947, 9457228) := w23Longug077

theorem w23Triad8stats036 : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := w21Longstats050

theorem w23Triad8rank036 : triRankFastB 46 63 18 18 7 = 72280 := w21Longrank050

private def cML_w23Triad8ug067 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w23Triad8ug067 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w23Triad8ug067 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w23Triad8ug067 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w23Triad8ug067 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w23Triad8ug067 := by decide +kernel
private theorem rl_w23Triad8ug067 : buildRInf 6 96 200 1 = rIL_w23Triad8ug067 := by decide +kernel
private theorem w23Triad8ug067_0 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Triad8ug067 rIL_w23Triad8ug067 96 26 73 0 0 = (63109, 651136) := by decide +kernel
private theorem w23Triad8ug067_1 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Triad8ug067 rIL_w23Triad8ug067 96 26 47 63109 651136 = (127433, 2401274) := by decide +kernel
private theorem w23Triad8ug067_2 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Triad8ug067 rIL_w23Triad8ug067 96 26 21 127433 2401274 = (135664, 2792294) := by decide +kernel
private theorem w23Triad8ug067_3 : pluckerChunk 63 18 18 7 81 6 9 cML_w23Triad8ug067 rIL_w23Triad8ug067 96 21 0 135664 2792294 = (135664, 2792294) := by decide +kernel
theorem w23Triad8ug067 : pluckerUGFast 63 18 18 7 81 6 = (135664, 2792294) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug067 root_w23Triad8ug067 cm_w23Triad8ug067 rl_w23Triad8ug067
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug067_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug067_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug067_2]
  exact w23Triad8ug067_3

theorem w23Triad8ug068 : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := w21Longug098

theorem w23Triad8stats037 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := w21Longstats057

theorem w23Triad8rank037 : triRankFastB 35 48 14 14 5 = 26280 := w21Longrank057

theorem w23Triad8ug069 : pluckerUGFast 48 14 14 5 62 2 = (58331, 799497) := w21Longug115


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8ug070 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := w21Longug116

theorem w23Triad8stats038 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := w21Longstats047

theorem w23Triad8rank038 : triRankFastB 29 40 11 11 4 = 12350 := w21Longrank047

theorem w23Triad8ug071 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := w21Longug092

theorem w23Triad8stats039 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := w21Longstats048

theorem w23Triad8rank039 : triRankFastB 29 40 10 10 3 = 10180 := w21Longrank048

theorem w23Triad8ug072 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := w21Longug093

theorem w23Triad8stats040 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := w21Longstats049

theorem w23Triad8rank040 : triRankFastB 54 74 21 21 8 = 130311 := w21Longrank049

theorem w23Triad8ug073 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := w21Longug094

theorem w23Triad8ug074 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := w21Longug095

theorem w23Triad8stats041 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := w21Longstats041

theorem w23Triad8rank041 : triRankFastB 33 45 13 13 5 = 21180 := w21Longrank041


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w23Triad8ug075 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w23Triad8ug075 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47]
private theorem cMF_w23Triad8ug075 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w23Triad8ug075 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w23Triad8ug075 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w23Triad8ug075 := by decide +kernel
private theorem rl_w23Triad8ug075 : buildRInf 2 54 200 1 = rIL_w23Triad8ug075 := by decide +kernel
private theorem w23Triad8ug075_0 : pluckerChunk 45 13 13 5 58 2 7 cML_w23Triad8ug075 rIL_w23Triad8ug075 54 26 45 0 0 = (30527, 228744) := by decide +kernel
private theorem w23Triad8ug075_1 : pluckerChunk 45 13 13 5 58 2 7 cML_w23Triad8ug075 rIL_w23Triad8ug075 54 26 19 30527 228744 = (45869, 596683) := by decide +kernel
private theorem w23Triad8ug075_2 : pluckerChunk 45 13 13 5 58 2 7 cML_w23Triad8ug075 rIL_w23Triad8ug075 54 19 0 45869 596683 = (45876, 596989) := by decide +kernel
theorem w23Triad8ug075 : pluckerUGFast 45 13 13 5 58 2 = (45876, 596989) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug075 root_w23Triad8ug075 cm_w23Triad8ug075 rl_w23Triad8ug075
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug075_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug075_1]
  exact w23Triad8ug075_2

theorem w23Triad8ug076 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := w21Longug080

theorem w23Triad8stats042 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := w21Longstats030

theorem w23Triad8rank042 : triRankFastB 38 52 15 15 6 = 36134 := w21Longrank030

theorem w23Triad8ug077 : pluckerUGFast 52 15 15 6 67 7 = (61094, 1131368) := endProjug123

theorem w23Triad8ug078 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := w21Longug059

theorem w23Triad8stats043 : triStatsFast 35 10 10 4 = (1085, 21595, 6765) := w22TightTriad8stats044

theorem w23Triad8rank043 : triRankFastB 26 35 10 10 4 = 8700 := w22TightTriad8rank044

theorem w23Triad8ug079 : pluckerUGFast 35 10 10 4 45 0 = (21595, 189926) := w22TightTriad8ug087

theorem w23Triad8stats044 : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := w22TightTriad8stats046

theorem w23Triad8rank044 : triRankFastB 75 102 32 32 13 = 536144 := w22TightTriad8rank046

theorem w23Triad8ug080 : pluckerUGFast 102 32 32 13 134 18 = (810545, 30956321) := w23Longug090

theorem w23Triad8ug081 : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := w22TightTriad8ug091


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats045 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := w21Longstats045

theorem w23Triad8rank045 : triRankFastB 61 83 26 26 11 = 244562 := w21Longrank045

private def cML_w23Triad8ug082 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23Triad8ug082 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w23Triad8ug082 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w23Triad8ug082 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23Triad8ug082 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w23Triad8ug082 := by decide +kernel
private theorem rl_w23Triad8ug082 : buildRInf 13 192 200 1 = rIL_w23Triad8ug082 := by decide +kernel
private theorem w23Triad8ug082_0 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 26 109 0 0 = (101601, 1612618) := by decide +kernel
private theorem w23Triad8ug082_1 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 26 83 101601 1612618 = (309625, 7478493) := by decide +kernel
private theorem w23Triad8ug082_2 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 26 57 309625 7478493 = (388089, 11587430) := by decide +kernel
private theorem w23Triad8ug082_3 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 26 31 388089 11587430 = (389880, 11718555) := by decide +kernel
private theorem w23Triad8ug082_4 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 26 5 389880 11718555 = (389880, 11718555) := by decide +kernel
private theorem w23Triad8ug082_5 : pluckerChunk 83 26 26 11 109 13 13 cML_w23Triad8ug082 rIL_w23Triad8ug082 192 5 0 389880 11718555 = (389880, 11718555) := by decide +kernel
theorem w23Triad8ug082 : pluckerUGFast 83 26 26 11 109 13 = (389880, 11718555) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug082 root_w23Triad8ug082 cm_w23Triad8ug082 rl_w23Triad8ug082
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug082_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug082_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug082_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug082_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug082_4]
  exact w23Triad8ug082_5

theorem w23Triad8ug083 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := w21Longug088

theorem w23Triad8stats046 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := w21Longstats054

theorem w23Triad8rank046 : triRankFastB 52 71 21 21 8 = 119474 := w21Longrank054

theorem w23Triad8ug084 : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := w23Longug094

theorem w23Triad8ug085 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := w21Longug108

private def cML_w23Triad8ug086 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w23Triad8ug086 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70]
private theorem cMF_w23Triad8ug086 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w23Triad8ug086 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w23Triad8ug086 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w23Triad8ug086 := by decide +kernel
private theorem rl_w23Triad8ug086 : buildRInf 4 77 200 1 = rIL_w23Triad8ug086 := by decide +kernel
private theorem w23Triad8ug086_0 : pluckerChunk 55 16 16 6 71 4 8 cML_w23Triad8ug086 rIL_w23Triad8ug086 77 26 61 0 0 = (48201, 425265) := by decide +kernel
private theorem w23Triad8ug086_1 : pluckerChunk 55 16 16 6 71 4 8 cML_w23Triad8ug086 rIL_w23Triad8ug086 77 26 35 48201 425265 = (86798, 1426667) := by decide +kernel
private theorem w23Triad8ug086_2 : pluckerChunk 55 16 16 6 71 4 8 cML_w23Triad8ug086 rIL_w23Triad8ug086 77 26 9 86798 1426667 = (88628, 1509403) := by decide +kernel
private theorem w23Triad8ug086_3 : pluckerChunk 55 16 16 6 71 4 8 cML_w23Triad8ug086 rIL_w23Triad8ug086 77 9 0 88628 1509403 = (88628, 1509403) := by decide +kernel
theorem w23Triad8ug086 : pluckerUGFast 55 16 16 6 71 4 = (88628, 1509403) := by
  apply pluckerUGFast_of_chunk cMF_w23Triad8ug086 root_w23Triad8ug086 cm_w23Triad8ug086 rl_w23Triad8ug086
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug086_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug086_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w23Triad8ug086_2]
  exact w23Triad8ug086_3

theorem w23Triad8ug087 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := w21Longug079

theorem w23Triad8stats047 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := w21Longstats062

theorem w23Triad8rank047 : triRankFastB 27 37 9 9 3 = 7820 := w21Longrank062

theorem w23Triad8ug088 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := w21Longug123


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Triad8stats048 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := w21Longstats067

theorem w23Triad8rank048 : triRankFastB 35 48 13 13 5 = 24204 := w21Longrank067

theorem w23Triad8ug089 : pluckerUGFast 48 13 13 5 61 2 = (52815, 736606) := w22TightPairug026

theorem w23Triad8ug090 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := w21Longug132

theorem w23Triad8stats049 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := w21Longstats065

theorem w23Triad8rank049 : triRankFastB 40 55 15 15 5 = 38340 := w21Longrank065

theorem w23Triad8ug091 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := w21Longug128

theorem w23Triad8ug092 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := w21Longug129

theorem w23Triad8ug093 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := w21Longug131


end Koala7039.Projection

end BundlePiece14
