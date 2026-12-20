import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22LongProjectionRank7045PartBundle000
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

theorem w22TightTriad8stats001 : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := w21Longstats001

theorem w22TightTriad8rank001 : triRankFastB 99 136 38 38 15 = 1321440 := w21Longrank001

theorem w22TightTriad8ug001 : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := w21Longug001

theorem w22TightTriad8ug002 : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := w21Longug002

theorem w22TightTriad8stats002 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := endProjstats026

theorem w22TightTriad8rank002 : triRankFastB 90 124 33 33 13 = 850199 := endProjrank026

theorem w22TightTriad8ug003 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := endProjug045

theorem w22TightTriad8ug004 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := endProjug046

theorem w22TightTriad8stats003 : triStatsFast 120 35 35 14 = (34155, 2338435, 759395) := w22Longstats003

theorem w22TightTriad8rank003 : triRankFastB 88 120 35 35 14 = 888446 := w22Longrank003

theorem w22TightTriad8ug005 : pluckerUGFast 120 35 35 14 155 12 = (1637033, 63778327) := w22Longug005

theorem w22TightTriad8ug006 : pluckerUGFast 120 35 35 14 155 11 = (1674949, 64017006) := w22Longug006

theorem w22TightTriad8stats004 : triStatsFast 113 34 33 12 = (28923, 1870644, 611699) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22TightTriad8rank004_0 : triRankChunk 83 34 33 12 70 44 0 = 272792 := by decide +kernel
private theorem w22TightTriad8rank004_1 : triRankChunk 83 34 33 12 44 0 272792 = 708887 := by decide +kernel
theorem w22TightTriad8rank004 : triRankFastB 83 113 34 33 12 = 708887 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w22TightTriad8rank004_0]
  exact w22TightTriad8rank004_1

private def cML_w22TightTriad8ug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296]
private def rIL_w22TightTriad8ug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem cMF_w22TightTriad8ug007 : cFastB 34 33 12 147 33 34 = 298 := by decide +kernel
private theorem root_w22TightTriad8ug007 : Nat.sqrt 298 = 17 := by decide +kernel
private theorem cm_w22TightTriad8ug007 : buildCMid 34 33 12 147 (nmin (113 + 1) 33) 0 = cML_w22TightTriad8ug007 := by decide +kernel
private theorem rl_w22TightTriad8ug007 : buildRInf 11 298 200 1 = rIL_w22TightTriad8ug007 := by decide +kernel
private theorem w22TightTriad8ug007_0 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 155 0 0 = (157115, 2175200) := by decide +kernel
private theorem w22TightTriad8ug007_1 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 129 157115 2175200 = (708004, 14123498) := by decide +kernel
private theorem w22TightTriad8ug007_2 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 103 708004 14123498 = (1100916, 32015983) := by decide +kernel
private theorem w22TightTriad8ug007_3 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 77 1100916 32015983 = (1292381, 45550345) := by decide +kernel
private theorem w22TightTriad8ug007_4 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 51 1292381 45550345 = (1316726, 47801933) := by decide +kernel
private theorem w22TightTriad8ug007_5 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 26 25 1316726 47801933 = (1316726, 47801933) := by decide +kernel
private theorem w22TightTriad8ug007_6 : pluckerChunk 113 34 33 12 147 11 17 cML_w22TightTriad8ug007 rIL_w22TightTriad8ug007 298 25 0 1316726 47801933 = (1316726, 47801933) := by decide +kernel
theorem w22TightTriad8ug007 : pluckerUGFast 113 34 33 12 147 11 = (1316726, 47801933) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug007 root_w22TightTriad8ug007 cm_w22TightTriad8ug007 rl_w22TightTriad8ug007
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug007_5]
  exact w22TightTriad8ug007_6

theorem w22TightTriad8stats005 : triStatsFast 96 28 27 11 = (17859, 977568, 315538) := w22Longstats005

theorem w22TightTriad8rank005 : triRankFastB 70 96 28 27 11 = 368016 := w22Longrank005

theorem w22TightTriad8ug008 : pluckerUGFast 96 28 27 11 124 8 = (718746, 21643174) := w22Longug008

theorem w22TightTriad8ug009 : pluckerUGFast 96 28 27 11 124 9 = (698084, 21547134) := w22Longug009

theorem w22TightTriad8stats006 : triStatsFast 84 24 24 9 = (11680, 558280, 175955) := w22Longstats006

theorem w22TightTriad8rank006 : triRankFastB 61 84 24 24 9 = 209615 := w22Longrank006

theorem w22TightTriad8ug010 : pluckerUGFast 84 24 24 9 108 5 = (442189, 11028163) := w22Longug010

theorem w22TightTriad8ug011 : pluckerUGFast 84 24 24 9 108 8 = (398544, 10865494) := w22Longug011

theorem w22TightTriad8stats007 : triStatsFast 77 20 20 7 = (7616, 330092, 94696) := by decide +kernel

private theorem w22TightTriad8rank007_0 : triRankChunk 56 20 20 7 70 8 0 = 121842 := by decide +kernel
private theorem w22TightTriad8rank007_1 : triRankChunk 56 20 20 7 8 0 121842 = 127932 := by decide +kernel
theorem w22TightTriad8rank007 : triRankFastB 56 77 20 20 7 = 127932 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w22TightTriad8rank007_0]
  exact w22TightTriad8rank007_1

private def cML_w22TightTriad8ug012 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w22TightTriad8ug012 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_w22TightTriad8ug012 : cFastB 20 20 7 97 20 20 = 112 := by decide +kernel
private theorem root_w22TightTriad8ug012 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w22TightTriad8ug012 : buildCMid 20 20 7 97 (nmin (77 + 1) 20) 0 = cML_w22TightTriad8ug012 := by decide +kernel
private theorem rl_w22TightTriad8ug012 : buildRInf 4 112 200 1 = rIL_w22TightTriad8ug012 := by decide +kernel
private theorem w22TightTriad8ug012_0 : pluckerChunk 77 20 20 7 97 4 10 cML_w22TightTriad8ug012 rIL_w22TightTriad8ug012 112 26 91 0 0 = (91839, 707588) := by decide +kernel
private theorem w22TightTriad8ug012_1 : pluckerChunk 77 20 20 7 97 4 10 cML_w22TightTriad8ug012 rIL_w22TightTriad8ug012 112 26 65 91839 707588 = (217508, 3677256) := by decide +kernel
private theorem w22TightTriad8ug012_2 : pluckerChunk 77 20 20 7 97 4 10 cML_w22TightTriad8ug012 rIL_w22TightTriad8ug012 112 26 39 217508 3677256 = (267519, 6067232) := by decide +kernel
private theorem w22TightTriad8ug012_3 : pluckerChunk 77 20 20 7 97 4 10 cML_w22TightTriad8ug012 rIL_w22TightTriad8ug012 112 26 13 267519 6067232 = (269209, 6181291) := by decide +kernel
private theorem w22TightTriad8ug012_4 : pluckerChunk 77 20 20 7 97 4 10 cML_w22TightTriad8ug012 rIL_w22TightTriad8ug012 112 13 0 269209 6181291 = (269209, 6181291) := by decide +kernel
theorem w22TightTriad8ug012 : pluckerUGFast 77 20 20 7 97 4 = (269209, 6181291) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug012 root_w22TightTriad8ug012 cm_w22TightTriad8ug012 rl_w22TightTriad8ug012
  rw [show 20 + 97 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug012_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug012_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug012_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug012_3]
  exact w22TightTriad8ug012_4


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22TightTriad8ug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w22TightTriad8ug013 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_w22TightTriad8ug013 : cFastB 20 20 7 97 20 20 = 112 := by decide +kernel
private theorem root_w22TightTriad8ug013 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w22TightTriad8ug013 : buildCMid 20 20 7 97 (nmin (77 + 1) 20) 0 = cML_w22TightTriad8ug013 := by decide +kernel
private theorem rl_w22TightTriad8ug013 : buildRInf 6 112 200 1 = rIL_w22TightTriad8ug013 := by decide +kernel
private theorem w22TightTriad8ug013_0 : pluckerChunk 77 20 20 7 97 6 10 cML_w22TightTriad8ug013 rIL_w22TightTriad8ug013 112 26 91 0 0 = (88688, 870574) := by decide +kernel
private theorem w22TightTriad8ug013_1 : pluckerChunk 77 20 20 7 97 6 10 cML_w22TightTriad8ug013 rIL_w22TightTriad8ug013 112 26 65 88688 870574 = (206624, 3965848) := by decide +kernel
private theorem w22TightTriad8ug013_2 : pluckerChunk 77 20 20 7 97 6 10 cML_w22TightTriad8ug013 rIL_w22TightTriad8ug013 112 26 39 206624 3965848 = (248998, 6086124) := by decide +kernel
private theorem w22TightTriad8ug013_3 : pluckerChunk 77 20 20 7 97 6 10 cML_w22TightTriad8ug013 rIL_w22TightTriad8ug013 112 26 13 248998 6086124 = (249555, 6125235) := by decide +kernel
private theorem w22TightTriad8ug013_4 : pluckerChunk 77 20 20 7 97 6 10 cML_w22TightTriad8ug013 rIL_w22TightTriad8ug013 112 13 0 249555 6125235 = (249555, 6125235) := by decide +kernel
theorem w22TightTriad8ug013 : pluckerUGFast 77 20 20 7 97 6 = (249555, 6125235) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug013 root_w22TightTriad8ug013 cm_w22TightTriad8ug013 rl_w22TightTriad8ug013
  rw [show 20 + 97 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug013_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug013_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug013_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug013_3]
  exact w22TightTriad8ug013_4

theorem w22TightTriad8stats008 : triStatsFast 129 35 35 12 = (35100, 2561416, 764582) := w22Longstats009

theorem w22TightTriad8rank008 : triRankFastB 94 129 35 35 12 = 979550 := w22Longrank009

theorem w22TightTriad8ug014 : pluckerUGFast 129 35 35 12 164 23 = (1478240, 73130250) := w22Longug016

theorem w22TightTriad8ug015 : pluckerUGFast 129 35 35 12 164 11 = (1879629, 77273194) := w22Longug017

theorem w22TightTriad8stats009 : triStatsFast 104 28 28 10 = (19019, 1117941, 332981) := w22Longstats010

theorem w22TightTriad8rank009 : triRankFastB 76 104 28 28 10 = 432047 := w22Longrank010

theorem w22TightTriad8ug016 : pluckerUGFast 104 28 28 10 132 12 = (760167, 27018276) := w22Longug018

theorem w22TightTriad8ug017 : pluckerUGFast 104 28 28 10 132 9 = (819793, 27370520) := w22Longug019

theorem w22TightTriad8stats010 : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := w21Longstats006

theorem w22TightTriad8rank010 : triRankFastB 63 86 25 25 10 = 244925 := w21Longrank006

theorem w22TightTriad8ug018 : pluckerUGFast 86 25 25 10 111 8 = (460758, 12739638) := w21Longug012

theorem w22TightTriad8stats011 : triStatsFast 75 19 19 6 = (6517, 274351, 75754) := w22Longstats012


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8rank011 : triRankFastB 54 75 19 19 6 = 104762 := w22Longrank012

theorem w22TightTriad8ug019 : pluckerUGFast 75 19 19 6 94 2 = (243847, 5087914) := w22Longug021

theorem w22TightTriad8ug020 : pluckerUGFast 75 19 19 6 94 6 = (206731, 4998533) := w22Longug022

theorem w22TightTriad8stats012 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := endProjstats032

theorem w22TightTriad8rank012 : triRankFastB 46 63 18 18 6 = 68600 := endProjrank032

private def cML_w22TightTriad8ug021 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_w22TightTriad8ug021 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w22TightTriad8ug021 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_w22TightTriad8ug021 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_w22TightTriad8ug021 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_w22TightTriad8ug021 := by decide +kernel
private theorem rl_w22TightTriad8ug021 : buildRInf 2 91 200 1 = rIL_w22TightTriad8ug021 := by decide +kernel
private theorem w22TightTriad8ug021_0 : pluckerChunk 63 18 18 6 81 2 9 cML_w22TightTriad8ug021 rIL_w22TightTriad8ug021 91 26 73 0 0 = (66667, 401577) := by decide +kernel
private theorem w22TightTriad8ug021_1 : pluckerChunk 63 18 18 6 81 2 9 cML_w22TightTriad8ug021 rIL_w22TightTriad8ug021 91 26 47 66667 401577 = (140609, 2028440) := by decide +kernel
private theorem w22TightTriad8ug021_2 : pluckerChunk 63 18 18 6 81 2 9 cML_w22TightTriad8ug021 rIL_w22TightTriad8ug021 91 26 21 140609 2028440 = (156440, 2717071) := by decide +kernel
private theorem w22TightTriad8ug021_3 : pluckerChunk 63 18 18 6 81 2 9 cML_w22TightTriad8ug021 rIL_w22TightTriad8ug021 91 21 0 156440 2717071 = (156440, 2717071) := by decide +kernel
theorem w22TightTriad8ug021 : pluckerUGFast 63 18 18 6 81 2 = (156440, 2717071) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug021 root_w22TightTriad8ug021 cm_w22TightTriad8ug021 rl_w22TightTriad8ug021
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug021_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug021_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug021_2]
  exact w22TightTriad8ug021_3

theorem w22TightTriad8ug022 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := endProjug058

theorem w22TightTriad8stats013 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := w21Longstats018

theorem w22TightTriad8rank013 : triRankFastB 47 65 17 17 5 = 62958 := w21Longrank018

theorem w22TightTriad8ug023 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := w21Longug034

theorem w22TightTriad8ug024 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := w21Longug035

theorem w22TightTriad8stats014 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := w21Longstats016

theorem w22TightTriad8rank014 : triRankFastB 48 66 18 18 5 = 69930 := w21Longrank016


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug025 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := w21Longug030

theorem w22TightTriad8ug026 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := w21Longug031

theorem w22TightTriad8stats015 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := w21Longstats017

theorem w22TightTriad8rank015 : triRankFastB 62 85 24 24 8 = 208305 := w21Longrank017

theorem w22TightTriad8ug027 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := w21Longug032

theorem w22TightTriad8ug028 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := w21Longug033

theorem w22TightTriad8stats016 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := endProjstats080

theorem w22TightTriad8rank016 : triRankFastB 69 94 30 30 13 = 406399 := endProjrank080

theorem w22TightTriad8ug029 : pluckerUGFast 94 30 30 13 124 10 = (746179, 22743710) := w141ug068

theorem w22TightTriad8ug030 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := endProjug160

theorem w22TightTriad8stats017 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := w21Longstats022

theorem w22TightTriad8rank017 : triRankFastB 52 71 22 22 9 = 130596 := w21Longrank022

theorem w22TightTriad8ug031 : pluckerUGFast 71 22 22 9 93 3 = (292225, 5750631) := endProjug068


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug032 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := w21Longug043

theorem w22TightTriad8stats018 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := w21Longstats023

theorem w22TightTriad8rank018 : triRankFastB 41 56 16 16 6 = 46312 := w21Longrank023

theorem w22TightTriad8ug033 : pluckerUGFast 56 16 16 6 72 2 = (103679, 1624767) := w21Longug044

theorem w22TightTriad8ug034 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := w21Longug045

theorem w22TightTriad8stats019 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := w21Longstats024

theorem w22TightTriad8rank019 : triRankFastB 35 48 14 14 6 = 27566 := w21Longrank024

theorem w22TightTriad8ug035 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := w21Longug046

theorem w22TightTriad8stats020 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := w21Longstats025

theorem w22TightTriad8rank020 : triRankFastB 70 96 27 27 10 = 342650 := w21Longrank025

theorem w22TightTriad8ug036 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := w21Longug047

theorem w22TightTriad8ug037 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := w21Longug048

theorem w22TightTriad8ug038 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := w21Longug050


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug039 : pluckerUGFast 71 22 22 9 93 7 = (244874, 5607666) := w21Longug051

theorem w22TightTriad8stats021 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := w22Longstats025

theorem w22TightTriad8rank021 : triRankFastB 78 107 31 31 12 = 551563 := w22Longrank025

theorem w22TightTriad8ug040 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := w22Longug047

theorem w22TightTriad8ug041 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := w22Longug048

theorem w22TightTriad8stats022 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := w21Longstats021

theorem w22TightTriad8rank022 : triRankFastB 73 99 31 31 13 = 483574 := w21Longrank021

theorem w22TightTriad8ug042 : pluckerUGFast 99 31 31 13 130 9 = (914872, 28417569) := endProjug082

theorem w22TightTriad8ug043 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := w21Longug041

theorem w22TightTriad8stats023 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := w21Longstats029

theorem w22TightTriad8rank023 : triRankFastB 52 71 21 21 9 = 123194 := w21Longrank029

theorem w22TightTriad8ug044 : pluckerUGFast 71 21 21 9 92 4 = (259680, 5396591) := w22Longug051

theorem w22TightTriad8ug045 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := w21Longug057


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8stats024 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := w21Longstats030

theorem w22TightTriad8rank024 : triRankFastB 38 52 15 15 6 = 36134 := w21Longrank030

theorem w22TightTriad8ug046 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := w21Longug058

theorem w22TightTriad8ug047 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := w21Longug059

theorem w22TightTriad8stats025 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := w21Longstats031

theorem w22TightTriad8rank025 : triRankFastB 30 41 12 12 5 = 15555 := w21Longrank031

theorem w22TightTriad8ug048 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := w21Longug060

theorem w22TightTriad8stats026 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := w21Longstats032

theorem w22TightTriad8rank026 : triRankFastB 62 85 24 24 9 = 217615 := w21Longrank032

theorem w22TightTriad8ug049 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := w21Longug061

theorem w22TightTriad8ug050 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := w21Longug062

theorem w22TightTriad8ug051 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := w21Longug063

theorem w22TightTriad8stats027 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w21Longstats033


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8rank027 : triRankFastB 46 63 19 19 7 = 76935 := w21Longrank033

theorem w22TightTriad8ug052 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := w21Longug064

theorem w22TightTriad8ug053 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w21Longug065

theorem w22TightTriad8stats028 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := w21Longstats034

theorem w22TightTriad8rank028 : triRankFastB 39 53 16 16 6 = 41306 := w21Longrank034

theorem w22TightTriad8ug054 : pluckerUGFast 53 16 16 6 69 5 = (77077, 1323375) := w21Longug066

theorem w22TightTriad8ug055 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := w21Longug067

theorem w22TightTriad8stats029 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := w21Longstats044

theorem w22TightTriad8rank029 : triRankFastB 68 93 27 27 10 = 320473 := w21Longrank044

theorem w22TightTriad8ug056 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := w21Longug085

theorem w22TightTriad8ug057 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := w21Longug086

theorem w22TightTriad8stats030 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := w21Longstats020

theorem w22TightTriad8rank030 : triRankFastB 96 132 36 36 14 = 1125675 := w21Longrank020


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug058 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := w21Longug038

theorem w22TightTriad8ug059 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := w21Longug039

theorem w22TightTriad8stats031 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := endProjstats059

theorem w22TightTriad8rank031 : triRankFastB 76 104 32 32 13 = 552955 := endProjrank059

theorem w22TightTriad8ug060 : pluckerUGFast 104 32 32 13 136 17 = (875719, 33386511) := w22Longug067

theorem w22TightTriad8ug061 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := endProjug114

theorem w22TightTriad8stats032 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := w21Longstats054

theorem w22TightTriad8rank032 : triRankFastB 52 71 21 21 8 = 119474 := w21Longrank054

theorem w22TightTriad8ug062 : pluckerUGFast 71 21 21 8 92 5 = (240757, 5202448) := endProjug097

theorem w22TightTriad8ug063 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := w21Longug108

theorem w22TightTriad8stats033 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := w21Longstats043

theorem w22TightTriad8rank033 : triRankFastB 36 49 14 14 5 = 28020 := w21Longrank043

theorem w22TightTriad8ug064 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := w21Longug096


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug065 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := w21Longug084

theorem w22TightTriad8stats034 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := w21Longstats039

theorem w22TightTriad8rank034 : triRankFastB 27 37 10 10 4 = 9470 := w21Longrank039

theorem w22TightTriad8ug066 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := w21Longug076

theorem w22TightTriad8stats035 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := w21Longstats040

theorem w22TightTriad8rank035 : triRankFastB 59 81 23 23 8 = 177300 := w21Longrank040

theorem w22TightTriad8ug067 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := w21Longug077

theorem w22TightTriad8ug068 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := w21Longug078

theorem w22TightTriad8stats036 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel

private theorem w22TightTriad8rank036_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
theorem w22TightTriad8rank036 : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank036_0

private def cML_w22TightTriad8ug069 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w22TightTriad8ug069 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_w22TightTriad8ug069 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_w22TightTriad8ug069 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w22TightTriad8ug069 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_w22TightTriad8ug069 := by decide +kernel
private theorem rl_w22TightTriad8ug069 : buildRInf 1 48 200 1 = rIL_w22TightTriad8ug069 := by decide +kernel
private theorem w22TightTriad8ug069_0 : pluckerChunk 42 12 12 5 54 1 6 cML_w22TightTriad8ug069 rIL_w22TightTriad8ug069 48 26 40 0 0 = (26599, 172373) := by decide +kernel
private theorem w22TightTriad8ug069_1 : pluckerChunk 42 12 12 5 54 1 6 cML_w22TightTriad8ug069 rIL_w22TightTriad8ug069 48 26 14 26599 172373 = (38416, 438945) := by decide +kernel
private theorem w22TightTriad8ug069_2 : pluckerChunk 42 12 12 5 54 1 6 cML_w22TightTriad8ug069 rIL_w22TightTriad8ug069 48 14 0 38416 438945 = (38416, 438945) := by decide +kernel
theorem w22TightTriad8ug069 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug069 root_w22TightTriad8ug069 cm_w22TightTriad8ug069 rl_w22TightTriad8ug069
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug069_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug069_1]
  exact w22TightTriad8ug069_2

private def cML_w22TightTriad8ug070 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w22TightTriad8ug070 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w22TightTriad8ug070 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_w22TightTriad8ug070 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w22TightTriad8ug070 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_w22TightTriad8ug070 := by decide +kernel
private theorem rl_w22TightTriad8ug070 : buildRInf 0 48 200 1 = rIL_w22TightTriad8ug070 := by decide +kernel
private theorem w22TightTriad8ug070_0 : pluckerChunk 42 12 12 5 54 0 6 cML_w22TightTriad8ug070 rIL_w22TightTriad8ug070 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem w22TightTriad8ug070_1 : pluckerChunk 42 12 12 5 54 0 6 cML_w22TightTriad8ug070 rIL_w22TightTriad8ug070 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem w22TightTriad8ug070_2 : pluckerChunk 42 12 12 5 54 0 6 cML_w22TightTriad8ug070 rIL_w22TightTriad8ug070 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
theorem w22TightTriad8ug070 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug070 root_w22TightTriad8ug070 cm_w22TightTriad8ug070 rl_w22TightTriad8ug070
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug070_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug070_1]
  exact w22TightTriad8ug070_2

theorem w22TightTriad8stats037 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := w21Longstats042


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8rank037 : triRankFastB 40 55 16 16 6 = 43771 := w21Longrank042

theorem w22TightTriad8ug071 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := w21Longug081

theorem w22TightTriad8ug072 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := w21Longug082

theorem w22TightTriad8ug073 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := w21Longug083

theorem w22TightTriad8ug074 : pluckerUGFast 86 25 25 10 111 12 = (407365, 12428947) := w22Longug082

theorem w22TightTriad8ug075 : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := w22Longug083

theorem w22TightTriad8stats038 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := w21Longstats046

theorem w22TightTriad8rank038 : triRankFastB 47 64 20 20 8 = 89312 := w21Longrank046

private def cML_w22TightTriad8ug076 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w22TightTriad8ug076 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w22TightTriad8ug076 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w22TightTriad8ug076 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w22TightTriad8ug076 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w22TightTriad8ug076 := by decide +kernel
private theorem rl_w22TightTriad8ug076 : buildRInf 7 117 200 1 = rIL_w22TightTriad8ug076 := by decide +kernel
private theorem w22TightTriad8ug076_0 : pluckerChunk 64 20 20 8 84 7 10 cML_w22TightTriad8ug076 rIL_w22TightTriad8ug076 117 26 78 0 0 = (69769, 749784) := by decide +kernel
private theorem w22TightTriad8ug076_1 : pluckerChunk 64 20 20 8 84 7 10 cML_w22TightTriad8ug076 rIL_w22TightTriad8ug076 117 26 52 69769 749784 = (150486, 2892184) := by decide +kernel
private theorem w22TightTriad8ug076_2 : pluckerChunk 64 20 20 8 84 7 10 cML_w22TightTriad8ug076 rIL_w22TightTriad8ug076 117 26 26 150486 2892184 = (161785, 3424825) := by decide +kernel
private theorem w22TightTriad8ug076_3 : pluckerChunk 64 20 20 8 84 7 10 cML_w22TightTriad8ug076 rIL_w22TightTriad8ug076 117 26 0 161785 3424825 = (161785, 3424825) := by decide +kernel
theorem w22TightTriad8ug076 : pluckerUGFast 64 20 20 8 84 7 = (161785, 3424825) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug076 root_w22TightTriad8ug076 cm_w22TightTriad8ug076 rl_w22TightTriad8ug076
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug076_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug076_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug076_2]
  exact w22TightTriad8ug076_3

theorem w22TightTriad8ug077 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := w21Longug090

private def cML_w22TightTriad8ug078 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w22TightTriad8ug078 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_w22TightTriad8ug078 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w22TightTriad8ug078 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w22TightTriad8ug078 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w22TightTriad8ug078 := by decide +kernel
private theorem rl_w22TightTriad8ug078 : buildRInf 2 77 200 1 = rIL_w22TightTriad8ug078 := by decide +kernel
private theorem w22TightTriad8ug078_0 : pluckerChunk 55 16 16 6 71 2 8 cML_w22TightTriad8ug078 rIL_w22TightTriad8ug078 77 26 61 0 0 = (51117, 331433) := by decide +kernel
private theorem w22TightTriad8ug078_1 : pluckerChunk 55 16 16 6 71 2 8 cML_w22TightTriad8ug078 rIL_w22TightTriad8ug078 77 26 35 51117 331433 = (95876, 1368248) := by decide +kernel
private theorem w22TightTriad8ug078_2 : pluckerChunk 55 16 16 6 71 2 8 cML_w22TightTriad8ug078 rIL_w22TightTriad8ug078 77 26 9 95876 1368248 = (99707, 1531736) := by decide +kernel
private theorem w22TightTriad8ug078_3 : pluckerChunk 55 16 16 6 71 2 8 cML_w22TightTriad8ug078 rIL_w22TightTriad8ug078 77 9 0 99707 1531736 = (99707, 1531736) := by decide +kernel
theorem w22TightTriad8ug078 : pluckerUGFast 55 16 16 6 71 2 = (99707, 1531736) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug078 root_w22TightTriad8ug078 cm_w22TightTriad8ug078 rl_w22TightTriad8ug078
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug078_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug078_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug078_2]
  exact w22TightTriad8ug078_3

theorem w22TightTriad8stats039 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := w21Longstats058

theorem w22TightTriad8rank039 : triRankFastB 32 44 12 12 5 = 18003 := w21Longrank058


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8ug079 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := w21Longug117

theorem w22TightTriad8ug080 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := w21Longug118

theorem w22TightTriad8stats040 : triStatsFast 37 11 11 4 = (1300, 27480, 8810) := by decide +kernel

private theorem w22TightTriad8rank040_0 : triRankChunk 27 11 11 4 38 0 0 = 10510 := by decide +kernel
theorem w22TightTriad8rank040 : triRankFastB 27 37 11 11 4 = 10510 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank040_0

private def cML_w22TightTriad8ug081 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_w22TightTriad8ug081 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_w22TightTriad8ug081 : cFastB 11 11 4 48 11 11 = 40 := by decide +kernel
private theorem root_w22TightTriad8ug081 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_w22TightTriad8ug081 : buildCMid 11 11 4 48 (nmin (37 + 1) 11) 0 = cML_w22TightTriad8ug081 := by decide +kernel
private theorem rl_w22TightTriad8ug081 : buildRInf 0 40 200 1 = rIL_w22TightTriad8ug081 := by decide +kernel
private theorem w22TightTriad8ug081_0 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightTriad8ug081 rIL_w22TightTriad8ug081 40 26 33 0 0 = (20451, 109186) := by decide +kernel
private theorem w22TightTriad8ug081_1 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightTriad8ug081 rIL_w22TightTriad8ug081 40 26 7 20451 109186 = (27449, 251927) := by decide +kernel
private theorem w22TightTriad8ug081_2 : pluckerChunk 37 11 11 4 48 0 6 cML_w22TightTriad8ug081 rIL_w22TightTriad8ug081 40 7 0 27449 251927 = (27449, 251927) := by decide +kernel
theorem w22TightTriad8ug081 : pluckerUGFast 37 11 11 4 48 0 = (27449, 251927) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug081 root_w22TightTriad8ug081 cm_w22TightTriad8ug081 rl_w22TightTriad8ug081
  rw [show 11 + 48 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug081_0]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug081_1]
  exact w22TightTriad8ug081_2

theorem w22TightTriad8stats041 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := w21Longstats048

theorem w22TightTriad8rank041 : triRankFastB 29 40 10 10 3 = 10180 := w21Longrank048

theorem w22TightTriad8ug082 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := w21Longug093

theorem w22TightTriad8stats042 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := w21Longstats049

theorem w22TightTriad8rank042 : triRankFastB 54 74 21 21 8 = 130311 := w21Longrank049

theorem w22TightTriad8ug083 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := w21Longug094

theorem w22TightTriad8ug084 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := w21Longug095

theorem w22TightTriad8stats043 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := w21Longstats057


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8rank043 : triRankFastB 35 48 14 14 5 = 26280 := w21Longrank057

theorem w22TightTriad8ug085 : pluckerUGFast 48 14 14 5 62 2 = (58331, 799497) := w21Longug115

theorem w22TightTriad8ug086 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := w21Longug116

theorem w22TightTriad8stats044 : triStatsFast 35 10 10 4 = (1085, 21595, 6765) := by decide +kernel

private theorem w22TightTriad8rank044_0 : triRankChunk 26 10 10 4 36 0 0 = 8700 := by decide +kernel
theorem w22TightTriad8rank044 : triRankFastB 26 35 10 10 4 = 8700 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank044_0

private def cML_w22TightTriad8ug087 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_w22TightTriad8ug087 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_w22TightTriad8ug087 : cFastB 10 10 4 45 10 10 = 35 := by decide +kernel
private theorem root_w22TightTriad8ug087 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_w22TightTriad8ug087 : buildCMid 10 10 4 45 (nmin (35 + 1) 10) 0 = cML_w22TightTriad8ug087 := by decide +kernel
private theorem rl_w22TightTriad8ug087 : buildRInf 0 35 200 1 = rIL_w22TightTriad8ug087 := by decide +kernel
private theorem w22TightTriad8ug087_0 : pluckerChunk 35 10 10 4 45 0 5 cML_w22TightTriad8ug087 rIL_w22TightTriad8ug087 35 26 29 0 0 = (17025, 95897) := by decide +kernel
private theorem w22TightTriad8ug087_1 : pluckerChunk 35 10 10 4 45 0 5 cML_w22TightTriad8ug087 rIL_w22TightTriad8ug087 35 26 3 17025 95897 = (21595, 189926) := by decide +kernel
private theorem w22TightTriad8ug087_2 : pluckerChunk 35 10 10 4 45 0 5 cML_w22TightTriad8ug087 rIL_w22TightTriad8ug087 35 3 0 21595 189926 = (21595, 189926) := by decide +kernel
theorem w22TightTriad8ug087 : pluckerUGFast 35 10 10 4 45 0 = (21595, 189926) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug087 root_w22TightTriad8ug087 cm_w22TightTriad8ug087 rl_w22TightTriad8ug087
  rw [show 10 + 45 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug087_0]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug087_1]
  exact w22TightTriad8ug087_2

theorem w22TightTriad8ug088 : pluckerUGFast 52 15 15 6 67 7 = (61094, 1131368) := endProjug123

theorem w22TightTriad8stats045 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := w21Longstats047

theorem w22TightTriad8rank045 : triRankFastB 29 40 11 11 4 = 12350 := w21Longrank047

theorem w22TightTriad8ug089 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := w21Longug092

theorem w22TightTriad8stats046 : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := by decide +kernel

private theorem w22TightTriad8rank046_0 : triRankChunk 75 32 32 13 70 33 0 = 286454 := by decide +kernel
private theorem w22TightTriad8rank046_1 : triRankChunk 75 32 32 13 33 0 286454 = 536144 := by decide +kernel
theorem w22TightTriad8rank046 : triRankFastB 75 102 32 32 13 = 536144 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w22TightTriad8rank046_0]
  exact w22TightTriad8rank046_1

private def cML_w22TightTriad8ug090 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22TightTriad8ug090 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w22TightTriad8ug090 : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w22TightTriad8ug090 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22TightTriad8ug090 : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w22TightTriad8ug090 := by decide +kernel
private theorem rl_w22TightTriad8ug090 : buildRInf 20 280 200 1 = rIL_w22TightTriad8ug090 := by decide +kernel
private theorem w22TightTriad8ug090_0 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 140 0 0 = (122535, 2800335) := by decide +kernel
private theorem w22TightTriad8ug090_1 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 114 122535 2800335 = (508295, 14961184) := by decide +kernel
private theorem w22TightTriad8ug090_2 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 88 508295 14961184 = (725785, 27079004) := by decide +kernel
private theorem w22TightTriad8ug090_3 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 62 725785 27079004 = (768545, 30412851) := by decide +kernel
private theorem w22TightTriad8ug090_4 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 36 768545 30412851 = (768545, 30412851) := by decide +kernel
private theorem w22TightTriad8ug090_5 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 26 10 768545 30412851 = (768545, 30412851) := by decide +kernel
private theorem w22TightTriad8ug090_6 : pluckerChunk 102 32 32 13 134 20 16 cML_w22TightTriad8ug090 rIL_w22TightTriad8ug090 280 10 0 768545 30412851 = (768545, 30412851) := by decide +kernel
theorem w22TightTriad8ug090 : pluckerUGFast 102 32 32 13 134 20 = (768545, 30412851) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug090 root_w22TightTriad8ug090 cm_w22TightTriad8ug090 rl_w22TightTriad8ug090
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug090_5]
  exact w22TightTriad8ug090_6


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22TightTriad8ug091 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22TightTriad8ug091 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_w22TightTriad8ug091 : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w22TightTriad8ug091 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22TightTriad8ug091 : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w22TightTriad8ug091 := by decide +kernel
private theorem rl_w22TightTriad8ug091 : buildRInf 0 280 200 1 = rIL_w22TightTriad8ug091 := by decide +kernel
private theorem w22TightTriad8ug091_0 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 140 0 0 = (157115, 446935) := by decide +kernel
private theorem w22TightTriad8ug091_1 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 114 157115 446935 = (708842, 4997393) := by decide +kernel
private theorem w22TightTriad8ug091_2 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 88 708842 4997393 = (1132899, 16749224) := by decide +kernel
private theorem w22TightTriad8ug091_3 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 62 1132899 16749224 = (1368252, 29160080) := by decide +kernel
private theorem w22TightTriad8ug091_4 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 36 1368252 29160080 = (1428988, 33732699) := by decide +kernel
private theorem w22TightTriad8ug091_5 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 26 10 1428988 33732699 = (1429227, 33755821) := by decide +kernel
private theorem w22TightTriad8ug091_6 : pluckerChunk 102 32 32 13 134 0 16 cML_w22TightTriad8ug091 rIL_w22TightTriad8ug091 280 10 0 1429227 33755821 = (1429227, 33755821) := by decide +kernel
theorem w22TightTriad8ug091 : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug091 root_w22TightTriad8ug091 cm_w22TightTriad8ug091 rl_w22TightTriad8ug091
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug091_5]
  exact w22TightTriad8ug091_6

theorem w22TightTriad8stats047 : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := w22Longstats050

theorem w22TightTriad8rank047 : triRankFastB 60 82 24 24 9 = 201774 := w22Longrank050

theorem w22TightTriad8ug092 : pluckerUGFast 82 24 24 9 106 11 = (341600, 9830278) := w22Longug098

theorem w22TightTriad8ug093 : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := w22Longug099

theorem w22TightTriad8stats048 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := endProjstats074

theorem w22TightTriad8rank048 : triRankFastB 49 67 20 20 8 = 98324 := endProjrank074

private def cML_w22TightTriad8ug094 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w22TightTriad8ug094 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w22TightTriad8ug094 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w22TightTriad8ug094 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w22TightTriad8ug094 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w22TightTriad8ug094 := by decide +kernel
private theorem rl_w22TightTriad8ug094 : buildRInf 7 117 200 1 = rIL_w22TightTriad8ug094 := by decide +kernel
private theorem w22TightTriad8ug094_0 : pluckerChunk 67 20 20 8 87 7 10 cML_w22TightTriad8ug094 rIL_w22TightTriad8ug094 117 26 81 0 0 = (74341, 799191) := by decide +kernel
private theorem w22TightTriad8ug094_1 : pluckerChunk 67 20 20 8 87 7 10 cML_w22TightTriad8ug094 rIL_w22TightTriad8ug094 117 26 55 74341 799191 = (164184, 3201370) := by decide +kernel
private theorem w22TightTriad8ug094_2 : pluckerChunk 67 20 20 8 87 7 10 cML_w22TightTriad8ug094 rIL_w22TightTriad8ug094 117 26 29 164184 3201370 = (180760, 3996232) := by decide +kernel
private theorem w22TightTriad8ug094_3 : pluckerChunk 67 20 20 8 87 7 10 cML_w22TightTriad8ug094 rIL_w22TightTriad8ug094 117 26 3 180760 3996232 = (180760, 3996232) := by decide +kernel
private theorem w22TightTriad8ug094_4 : pluckerChunk 67 20 20 8 87 7 10 cML_w22TightTriad8ug094 rIL_w22TightTriad8ug094 117 3 0 180760 3996232 = (180760, 3996232) := by decide +kernel
theorem w22TightTriad8ug094 : pluckerUGFast 67 20 20 8 87 7 = (180760, 3996232) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug094 root_w22TightTriad8ug094 cm_w22TightTriad8ug094 rl_w22TightTriad8ug094
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug094_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug094_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug094_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug094_3]
  exact w22TightTriad8ug094_4

theorem w22TightTriad8ug095 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := w141ug017

theorem w22TightTriad8stats049 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := w21Longstats055

theorem w22TightTriad8rank049 : triRankFastB 43 59 17 17 6 = 55258 := w21Longrank055

private def cML_w22TightTriad8ug096 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w22TightTriad8ug096 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_w22TightTriad8ug096 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w22TightTriad8ug096 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w22TightTriad8ug096 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w22TightTriad8ug096 := by decide +kernel
private theorem rl_w22TightTriad8ug096 : buildRInf 5 84 200 1 = rIL_w22TightTriad8ug096 := by decide +kernel
private theorem w22TightTriad8ug096_0 : pluckerChunk 59 17 17 6 76 5 9 cML_w22TightTriad8ug096 rIL_w22TightTriad8ug096 84 26 67 0 0 = (54416, 524182) := by decide +kernel
private theorem w22TightTriad8ug096_1 : pluckerChunk 59 17 17 6 76 5 9 cML_w22TightTriad8ug096 rIL_w22TightTriad8ug096 84 26 41 54416 524182 = (103296, 1832944) := by decide +kernel
private theorem w22TightTriad8ug096_2 : pluckerChunk 59 17 17 6 76 5 9 cML_w22TightTriad8ug096 rIL_w22TightTriad8ug096 84 26 15 103296 1832944 = (107322, 2020042) := by decide +kernel
private theorem w22TightTriad8ug096_3 : pluckerChunk 59 17 17 6 76 5 9 cML_w22TightTriad8ug096 rIL_w22TightTriad8ug096 84 15 0 107322 2020042 = (107322, 2020042) := by decide +kernel
theorem w22TightTriad8ug096 : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug096 root_w22TightTriad8ug096 cm_w22TightTriad8ug096 rl_w22TightTriad8ug096
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug096_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug096_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug096_2]
  exact w22TightTriad8ug096_3

theorem w22TightTriad8ug097 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := w21Longug112


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8stats050 : triStatsFast 51 14 14 5 = (2700, 77965, 23405) := by decide +kernel

private theorem w22TightTriad8rank050_0 : triRankChunk 37 14 14 5 52 0 0 = 29820 := by decide +kernel
theorem w22TightTriad8rank050 : triRankFastB 37 51 14 14 5 = 29820 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank050_0

private def cML_w22TightTriad8ug098 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w22TightTriad8ug098 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55]
private theorem cMF_w22TightTriad8ug098 : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem root_w22TightTriad8ug098 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w22TightTriad8ug098 : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_w22TightTriad8ug098 := by decide +kernel
private theorem rl_w22TightTriad8ug098 : buildRInf 2 60 200 1 = rIL_w22TightTriad8ug098 := by decide +kernel
private theorem w22TightTriad8ug098_0 : pluckerChunk 51 14 14 5 65 2 7 cML_w22TightTriad8ug098 rIL_w22TightTriad8ug098 60 26 53 0 0 = (39032, 281584) := by decide +kernel
private theorem w22TightTriad8ug098_1 : pluckerChunk 51 14 14 5 65 2 7 cML_w22TightTriad8ug098 rIL_w22TightTriad8ug098 60 26 27 39032 281584 = (65791, 940701) := by decide +kernel
private theorem w22TightTriad8ug098_2 : pluckerChunk 51 14 14 5 65 2 7 cML_w22TightTriad8ug098 rIL_w22TightTriad8ug098 60 26 1 65791 940701 = (66563, 974286) := by decide +kernel
private theorem w22TightTriad8ug098_3 : pluckerChunk 51 14 14 5 65 2 7 cML_w22TightTriad8ug098 rIL_w22TightTriad8ug098 60 1 0 66563 974286 = (66563, 974286) := by decide +kernel
theorem w22TightTriad8ug098 : pluckerUGFast 51 14 14 5 65 2 = (66563, 974286) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug098 root_w22TightTriad8ug098 cm_w22TightTriad8ug098 rl_w22TightTriad8ug098
  rw [show 14 + 65 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug098_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug098_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug098_2]
  exact w22TightTriad8ug098_3

private def cML_w22TightTriad8ug099 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w22TightTriad8ug099 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w22TightTriad8ug099 : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem root_w22TightTriad8ug099 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w22TightTriad8ug099 : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_w22TightTriad8ug099 := by decide +kernel
private theorem rl_w22TightTriad8ug099 : buildRInf 0 60 200 1 = rIL_w22TightTriad8ug099 := by decide +kernel
private theorem w22TightTriad8ug099_0 : pluckerChunk 51 14 14 5 65 0 7 cML_w22TightTriad8ug099 rIL_w22TightTriad8ug099 60 26 53 0 0 = (42013, 187376) := by decide +kernel
private theorem w22TightTriad8ug099_1 : pluckerChunk 51 14 14 5 65 0 7 cML_w22TightTriad8ug099 rIL_w22TightTriad8ug099 60 26 27 42013 187376 = (75344, 885633) := by decide +kernel
private theorem w22TightTriad8ug099_2 : pluckerChunk 51 14 14 5 65 0 7 cML_w22TightTriad8ug099 rIL_w22TightTriad8ug099 60 26 1 75344 885633 = (77836, 985527) := by decide +kernel
private theorem w22TightTriad8ug099_3 : pluckerChunk 51 14 14 5 65 0 7 cML_w22TightTriad8ug099 rIL_w22TightTriad8ug099 60 1 0 77836 985527 = (77836, 985527) := by decide +kernel
theorem w22TightTriad8ug099 : pluckerUGFast 51 14 14 5 65 0 = (77836, 985527) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug099 root_w22TightTriad8ug099 cm_w22TightTriad8ug099 rl_w22TightTriad8ug099
  rw [show 14 + 65 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug099_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug099_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug099_2]
  exact w22TightTriad8ug099_3

theorem w22TightTriad8stats051 : triStatsFast 45 13 13 4 = (1975, 50600, 15485) := by decide +kernel

private theorem w22TightTriad8rank051_0 : triRankChunk 33 13 13 4 46 0 0 = 19650 := by decide +kernel
theorem w22TightTriad8rank051 : triRankFastB 33 45 13 13 4 = 19650 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank051_0

private def cML_w22TightTriad8ug100 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w22TightTriad8ug100 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_w22TightTriad8ug100 : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem root_w22TightTriad8ug100 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w22TightTriad8ug100 : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_w22TightTriad8ug100 := by decide +kernel
private theorem rl_w22TightTriad8ug100 : buildRInf 1 50 200 1 = rIL_w22TightTriad8ug100 := by decide +kernel
private theorem w22TightTriad8ug100_0 : pluckerChunk 45 13 13 4 58 1 7 cML_w22TightTriad8ug100 rIL_w22TightTriad8ug100 50 26 45 0 0 = (29803, 188753) := by decide +kernel
private theorem w22TightTriad8ug100_1 : pluckerChunk 45 13 13 4 58 1 7 cML_w22TightTriad8ug100 rIL_w22TightTriad8ug100 50 26 19 29803 188753 = (45823, 556081) := by decide +kernel
private theorem w22TightTriad8ug100_2 : pluckerChunk 45 13 13 4 58 1 7 cML_w22TightTriad8ug100 rIL_w22TightTriad8ug100 50 19 0 45823 556081 = (45874, 558227) := by decide +kernel
theorem w22TightTriad8ug100 : pluckerUGFast 45 13 13 4 58 1 = (45874, 558227) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug100 root_w22TightTriad8ug100 cm_w22TightTriad8ug100 rl_w22TightTriad8ug100
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug100_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug100_1]
  exact w22TightTriad8ug100_2

private def cML_w22TightTriad8ug101 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w22TightTriad8ug101 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w22TightTriad8ug101 : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem root_w22TightTriad8ug101 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w22TightTriad8ug101 : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_w22TightTriad8ug101 := by decide +kernel
private theorem rl_w22TightTriad8ug101 : buildRInf 0 50 200 1 = rIL_w22TightTriad8ug101 := by decide +kernel
private theorem w22TightTriad8ug101_0 : pluckerChunk 45 13 13 4 58 0 7 cML_w22TightTriad8ug101 rIL_w22TightTriad8ug101 50 26 45 0 0 = (31224, 151843) := by decide +kernel
private theorem w22TightTriad8ug101_1 : pluckerChunk 45 13 13 4 58 0 7 cML_w22TightTriad8ug101 rIL_w22TightTriad8ug101 50 26 19 31224 151843 = (50102, 551756) := by decide +kernel
private theorem w22TightTriad8ug101_2 : pluckerChunk 45 13 13 4 58 0 7 cML_w22TightTriad8ug101 rIL_w22TightTriad8ug101 50 19 0 50102 551756 = (50344, 561403) := by decide +kernel
theorem w22TightTriad8ug101 : pluckerUGFast 45 13 13 4 58 0 = (50344, 561403) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug101 root_w22TightTriad8ug101 cm_w22TightTriad8ug101 rl_w22TightTriad8ug101
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug101_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug101_1]
  exact w22TightTriad8ug101_2

theorem w22TightTriad8stats052 : triStatsFast 39 11 11 4 = (1380, 30560, 9370) := w21Longstats060

theorem w22TightTriad8rank052 : triRankFastB 29 39 11 11 4 = 12350 := w21Longrank060

theorem w22TightTriad8ug102 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := w21Longug121

theorem w22TightTriad8stats053 : triStatsFast 37 10 10 3 = (1056, 22072, 6326) := by decide +kernel

private theorem w22TightTriad8rank053_0 : triRankChunk 27 10 10 3 38 0 0 = 8676 := by decide +kernel
theorem w22TightTriad8rank053 : triRankFastB 27 37 10 10 3 = 8676 := by
  apply triRankFastB_of_chunk
  exact w22TightTriad8rank053_0


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22TightTriad8ug103 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_w22TightTriad8ug103 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_w22TightTriad8ug103 : cFastB 10 10 3 47 10 10 = 32 := by decide +kernel
private theorem root_w22TightTriad8ug103 : Nat.sqrt 32 = 5 := by decide +kernel
private theorem cm_w22TightTriad8ug103 : buildCMid 10 10 3 47 (nmin (37 + 1) 10) 0 = cML_w22TightTriad8ug103 := by decide +kernel
private theorem rl_w22TightTriad8ug103 : buildRInf 0 32 200 1 = rIL_w22TightTriad8ug103 := by decide +kernel
private theorem w22TightTriad8ug103_0 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightTriad8ug103 rIL_w22TightTriad8ug103 32 26 31 0 0 = (16917, 99167) := by decide +kernel
private theorem w22TightTriad8ug103_1 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightTriad8ug103 rIL_w22TightTriad8ug103 32 26 5 16917 99167 = (21979, 207973) := by decide +kernel
private theorem w22TightTriad8ug103_2 : pluckerChunk 37 10 10 3 47 0 5 cML_w22TightTriad8ug103 rIL_w22TightTriad8ug103 32 5 0 21979 207973 = (21979, 207973) := by decide +kernel
theorem w22TightTriad8ug103 : pluckerUGFast 37 10 10 3 47 0 = (21979, 207973) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug103 root_w22TightTriad8ug103 cm_w22TightTriad8ug103 rl_w22TightTriad8ug103
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug103_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug103_1]
  exact w22TightTriad8ug103_2

theorem w22TightTriad8stats054 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := w21Longstats062

theorem w22TightTriad8rank054 : triRankFastB 27 37 9 9 3 = 7820 := w21Longrank062

theorem w22TightTriad8ug104 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := w21Longug123

theorem w22TightTriad8stats055 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := endProjstats071

theorem w22TightTriad8rank055 : triRankFastB 38 52 15 15 5 = 34116 := endProjrank071

private def cML_w22TightTriad8ug105 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w22TightTriad8ug105 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63]
private theorem cMF_w22TightTriad8ug105 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_w22TightTriad8ug105 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w22TightTriad8ug105 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_w22TightTriad8ug105 := by decide +kernel
private theorem rl_w22TightTriad8ug105 : buildRInf 3 66 200 1 = rIL_w22TightTriad8ug105 := by decide +kernel
private theorem w22TightTriad8ug105_0 : pluckerChunk 52 15 15 5 67 3 8 cML_w22TightTriad8ug105 rIL_w22TightTriad8ug105 66 26 56 0 0 = (41287, 334849) := by decide +kernel
private theorem w22TightTriad8ug105_1 : pluckerChunk 52 15 15 5 67 3 8 cML_w22TightTriad8ug105 rIL_w22TightTriad8ug105 66 26 30 41287 334849 = (70464, 1073997) := by decide +kernel
private theorem w22TightTriad8ug105_2 : pluckerChunk 52 15 15 5 67 3 8 cML_w22TightTriad8ug105 rIL_w22TightTriad8ug105 66 26 4 70464 1073997 = (71248, 1108852) := by decide +kernel
private theorem w22TightTriad8ug105_3 : pluckerChunk 52 15 15 5 67 3 8 cML_w22TightTriad8ug105 rIL_w22TightTriad8ug105 66 4 0 71248 1108852 = (71248, 1108852) := by decide +kernel
theorem w22TightTriad8ug105 : pluckerUGFast 52 15 15 5 67 3 = (71248, 1108852) := by
  apply pluckerUGFast_of_chunk cMF_w22TightTriad8ug105 root_w22TightTriad8ug105 cm_w22TightTriad8ug105 rl_w22TightTriad8ug105
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug105_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug105_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22TightTriad8ug105_2]
  exact w22TightTriad8ug105_3

theorem w22TightTriad8ug106 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := endProjug139

theorem w22TightTriad8stats056 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := w21Longstats065

theorem w22TightTriad8rank056 : triRankFastB 40 55 15 15 5 = 38340 := w21Longrank065

theorem w22TightTriad8ug107 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := w21Longug128

theorem w22TightTriad8ug108 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := w21Longug129

theorem w22TightTriad8stats057 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := w21Longstats067


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22TightTriad8rank057 : triRankFastB 35 48 13 13 5 = 24204 := w21Longrank067

theorem w22TightTriad8ug109 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := w21Longug131

theorem w22TightTriad8ug110 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := w21Longug132


end Koala7039.Projection

end BundlePiece17
