import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22LongProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W22TightTriad8ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle001
import ProximityPrize.SubmissionLower.W22TightPairProjectionRank7045PartBundle000

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longstats001 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := w21Longstats020

theorem w23Longrank001 : triRankFastB 96 132 36 36 14 = 1125675 := w21Longrank020

theorem w23Longug001 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := w21Longug038

theorem w23Longug002 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := w21Longug039

theorem w23Longstats002 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := endProjstats026

theorem w23Longrank002 : triRankFastB 90 124 33 33 13 = 850199 := endProjrank026

theorem w23Longug003 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := endProjug045

theorem w23Longug004 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := endProjug046

theorem w23Longstats003 : triStatsFast 120 35 35 14 = (34155, 2338435, 759395) := w22Longstats003

theorem w23Longrank003 : triRankFastB 88 120 35 35 14 = 888446 := w22Longrank003

theorem w23Longug005 : pluckerUGFast 120 35 35 14 155 12 = (1637033, 63778327) := w22Longug005

theorem w23Longug006 : pluckerUGFast 120 35 35 14 155 11 = (1674949, 64017006) := w22Longug006

theorem w23Longstats004 : triStatsFast 99 29 29 13 = (20349, 1150016, 378847) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w23Longrank004_0 : triRankChunk 73 29 29 13 70 30 0 = 248853 := by decide +kernel
private theorem w23Longrank004_1 : triRankChunk 73 29 29 13 30 0 248853 = 442704 := by decide +kernel
theorem w23Longrank004 : triRankFastB 73 99 29 29 13 = 442704 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w23Longrank004_0]
  exact w23Longrank004_1

private def cML_w23Longug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w23Longug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem cMF_w23Longug007 : cFastB 29 29 13 128 29 29 = 238 := by decide +kernel
private theorem root_w23Longug007 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w23Longug007 : buildCMid 29 29 13 128 (nmin (99 + 1) 29) 0 = cML_w23Longug007 := by decide +kernel
private theorem rl_w23Longug007 : buildRInf 10 238 200 1 = rIL_w23Longug007 := by decide +kernel
private theorem w23Longug007_0 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 131 0 0 = (134638, 1730070) := by decide +kernel
private theorem w23Longug007_1 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 105 134638 1730070 = (512612, 10426093) := by decide +kernel
private theorem w23Longug007_2 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 79 512612 10426093 = (736680, 21181890) := by decide +kernel
private theorem w23Longug007_3 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 53 736680 21181890 = (803009, 25910609) := by decide +kernel
private theorem w23Longug007_4 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 27 803009 25910609 = (803235, 25931799) := by decide +kernel
private theorem w23Longug007_5 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 26 1 803235 25931799 = (803235, 25931799) := by decide +kernel
private theorem w23Longug007_6 : pluckerChunk 99 29 29 13 128 10 15 cML_w23Longug007 rIL_w23Longug007 238 1 0 803235 25931799 = (803235, 25931799) := by decide +kernel
theorem w23Longug007 : pluckerUGFast 99 29 29 13 128 10 = (803235, 25931799) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug007 root_w23Longug007 cm_w23Longug007 rl_w23Longug007
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23Longug007_5]
  exact w23Longug007_6

private def cML_w23Longug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w23Longug008 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w23Longug008 : cFastB 29 29 13 128 29 29 = 238 := by decide +kernel
private theorem root_w23Longug008 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w23Longug008 : buildCMid 29 29 13 128 (nmin (99 + 1) 29) 0 = cML_w23Longug008 := by decide +kernel
private theorem rl_w23Longug008 : buildRInf 9 238 200 1 = rIL_w23Longug008 := by decide +kernel
private theorem w23Longug008_0 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 131 0 0 = (136367, 1615858) := by decide +kernel
private theorem w23Longug008_1 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 105 136367 1615858 = (521315, 10038587) := by decide +kernel
private theorem w23Longug008_2 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 79 521315 10038587 = (752741, 20876934) := by decide +kernel
private theorem w23Longug008_3 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 53 752741 20876934 = (825665, 26005880) := by decide +kernel
private theorem w23Longug008_4 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 27 825665 26005880 = (826214, 26056454) := by decide +kernel
private theorem w23Longug008_5 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 26 1 826214 26056454 = (826214, 26056454) := by decide +kernel
private theorem w23Longug008_6 : pluckerChunk 99 29 29 13 128 9 15 cML_w23Longug008 rIL_w23Longug008 238 1 0 826214 26056454 = (826214, 26056454) := by decide +kernel
theorem w23Longug008 : pluckerUGFast 99 29 29 13 128 9 = (826214, 26056454) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug008 root_w23Longug008 cm_w23Longug008 rl_w23Longug008
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23Longug008_5]
  exact w23Longug008_6

theorem w23Longstats005 : triStatsFast 96 28 27 10 = (17278, 945627, 301041) := w21Longstats012

theorem w23Longrank005 : triRankFastB 70 96 28 27 10 = 356305 := w21Longrank012

theorem w23Longug009 : pluckerUGFast 96 28 27 10 124 9 = (675462, 20860818) := w21Longug023

theorem w23Longstats006 : triStatsFast 83 25 24 9 = (12096, 574474, 187880) := by decide +kernel

private theorem w23Longrank006_0 : triRankChunk 61 25 24 9 70 14 0 = 191176 := by decide +kernel
private theorem w23Longrank006_1 : triRankChunk 61 25 24 9 14 0 191176 = 218901 := by decide +kernel
theorem w23Longrank006 : triRankFastB 61 83 25 24 9 = 218901 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w23Longrank006_0]
  exact w23Longrank006_1

private def cML_w23Longug010 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167]
private def rIL_w23Longug010 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_w23Longug010 : cFastB 25 24 9 108 24 25 = 169 := by decide +kernel
private theorem root_w23Longug010 : Nat.sqrt 169 = 13 := by decide +kernel
private theorem cm_w23Longug010 : buildCMid 25 24 9 108 (nmin (83 + 1) 24) 0 = cML_w23Longug010 := by decide +kernel
private theorem rl_w23Longug010 : buildRInf 5 169 200 1 = rIL_w23Longug010 := by decide +kernel
private theorem w23Longug010_0 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 26 107 0 0 = (113191, 901694) := by decide +kernel
private theorem w23Longug010_1 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 26 81 113191 901694 = (333547, 5412848) := by decide +kernel
private theorem w23Longug010_2 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 26 55 333547 5412848 = (440238, 10234353) := by decide +kernel
private theorem w23Longug010_3 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 26 29 440238 10234353 = (452737, 11057752) := by decide +kernel
private theorem w23Longug010_4 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 26 3 452737 11057752 = (452737, 11057752) := by decide +kernel
private theorem w23Longug010_5 : pluckerChunk 83 25 24 9 108 5 13 cML_w23Longug010 rIL_w23Longug010 169 3 0 452737 11057752 = (452737, 11057752) := by decide +kernel
theorem w23Longug010 : pluckerUGFast 83 25 24 9 108 5 = (452737, 11057752) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug010 root_w23Longug010 cm_w23Longug010 rl_w23Longug010
  rw [show 25 + 108 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w23Longug010_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w23Longug010_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w23Longug010_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23Longug010_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23Longug010_4]
  exact w23Longug010_5

private def cML_w23Longug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167]
private def rIL_w23Longug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w23Longug011 : cFastB 25 24 9 108 24 25 = 169 := by decide +kernel
private theorem root_w23Longug011 : Nat.sqrt 169 = 13 := by decide +kernel
private theorem cm_w23Longug011 : buildCMid 25 24 9 108 (nmin (83 + 1) 24) 0 = cML_w23Longug011 := by decide +kernel
private theorem rl_w23Longug011 : buildRInf 8 169 200 1 = rIL_w23Longug011 := by decide +kernel
private theorem w23Longug011_0 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 26 107 0 0 = (108106, 1185883) := by decide +kernel
private theorem w23Longug011_1 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 26 81 108106 1185883 = (311679, 6115009) := by decide +kernel
private theorem w23Longug011_2 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 26 55 311679 6115009 = (401085, 10483202) := by decide +kernel
private theorem w23Longug011_3 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 26 29 401085 10483202 = (406909, 10886777) := by decide +kernel
private theorem w23Longug011_4 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 26 3 406909 10886777 = (406909, 10886777) := by decide +kernel
private theorem w23Longug011_5 : pluckerChunk 83 25 24 9 108 8 13 cML_w23Longug011 rIL_w23Longug011 169 3 0 406909 10886777 = (406909, 10886777) := by decide +kernel
theorem w23Longug011 : pluckerUGFast 83 25 24 9 108 8 = (406909, 10886777) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug011 root_w23Longug011 cm_w23Longug011 rl_w23Longug011
  rw [show 25 + 108 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w23Longug011_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w23Longug011_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w23Longug011_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23Longug011_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23Longug011_4]
  exact w23Longug011_5

theorem w23Longstats007 : triStatsFast 78 22 22 7 = (8704, 385632, 117104) := by decide +kernel

private theorem w23Longrank007_0 : triRankChunk 57 22 22 7 70 9 0 = 139490 := by decide +kernel
private theorem w23Longrank007_1 : triRankChunk 57 22 22 7 9 0 139490 = 147856 := by decide +kernel
theorem w23Longrank007 : triRankFastB 57 78 22 22 7 = 147856 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w23Longrank007_0]
  exact w23Longrank007_1

private def cML_w23Longug012 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w23Longug012 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_w23Longug012 : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem root_w23Longug012 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w23Longug012 : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_w23Longug012 := by decide +kernel
private theorem rl_w23Longug012 : buildRInf 4 128 200 1 = rIL_w23Longug012 := by decide +kernel
private theorem w23Longug012_0 : pluckerChunk 78 22 22 7 100 4 11 cML_w23Longug012 rIL_w23Longug012 128 26 96 0 0 = (97711, 722669) := by decide +kernel
private theorem w23Longug012_1 : pluckerChunk 78 22 22 7 100 4 11 cML_w23Longug012 rIL_w23Longug012 128 26 70 97711 722669 = (247184, 4005956) := by decide +kernel
private theorem w23Longug012_2 : pluckerChunk 78 22 22 7 100 4 11 cML_w23Longug012 rIL_w23Longug012 128 26 44 247184 4005956 = (310276, 6929578) := by decide +kernel
private theorem w23Longug012_3 : pluckerChunk 78 22 22 7 100 4 11 cML_w23Longug012 rIL_w23Longug012 128 26 18 310276 6929578 = (313569, 7148065) := by decide +kernel
private theorem w23Longug012_4 : pluckerChunk 78 22 22 7 100 4 11 cML_w23Longug012 rIL_w23Longug012 128 18 0 313569 7148065 = (313569, 7148065) := by decide +kernel
theorem w23Longug012 : pluckerUGFast 78 22 22 7 100 4 = (313569, 7148065) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug012 root_w23Longug012 cm_w23Longug012 rl_w23Longug012
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23Longug012_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23Longug012_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23Longug012_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23Longug012_3]
  exact w23Longug012_4


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w23Longug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w23Longug013 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w23Longug013 : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem root_w23Longug013 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w23Longug013 : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_w23Longug013 := by decide +kernel
private theorem rl_w23Longug013 : buildRInf 7 128 200 1 = rIL_w23Longug013 := by decide +kernel
private theorem w23Longug013_0 : pluckerChunk 78 22 22 7 100 7 11 cML_w23Longug013 rIL_w23Longug013 128 26 96 0 0 = (92922, 972632) := by decide +kernel
private theorem w23Longug013_1 : pluckerChunk 78 22 22 7 100 7 11 cML_w23Longug013 rIL_w23Longug013 128 26 70 92922 972632 = (229288, 4495441) := by decide +kernel
private theorem w23Longug013_2 : pluckerChunk 78 22 22 7 100 7 11 cML_w23Longug013 rIL_w23Longug013 128 26 44 229288 4495441 = (279280, 6984742) := by decide +kernel
private theorem w23Longug013_3 : pluckerChunk 78 22 22 7 100 7 11 cML_w23Longug013 rIL_w23Longug013 128 26 18 279280 6984742 = (280096, 7042131) := by decide +kernel
private theorem w23Longug013_4 : pluckerChunk 78 22 22 7 100 7 11 cML_w23Longug013 rIL_w23Longug013 128 18 0 280096 7042131 = (280096, 7042131) := by decide +kernel
theorem w23Longug013 : pluckerUGFast 78 22 22 7 100 7 = (280096, 7042131) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug013 root_w23Longug013 cm_w23Longug013 rl_w23Longug013
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23Longug013_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23Longug013_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23Longug013_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23Longug013_3]
  exact w23Longug013_4

theorem w23Longstats008 : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := w21Longstats013

theorem w23Longrank008 : triRankFastB 53 73 20 20 6 = 105924 := w21Longrank013

theorem w23Longug014 : pluckerUGFast 73 20 20 6 93 2 = (245536, 4912501) := w21Longug024

theorem w23Longug015 : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := w21Longug025

theorem w23Longstats009 : triStatsFast 129 35 35 12 = (35100, 2561416, 764582) := w22Longstats009

theorem w23Longrank009 : triRankFastB 94 129 35 35 12 = 979550 := w22Longrank009

theorem w23Longug016 : pluckerUGFast 129 35 35 12 164 23 = (1478240, 73130250) := w22Longug016

theorem w23Longug017 : pluckerUGFast 129 35 35 12 164 11 = (1879629, 77273194) := w22Longug017

theorem w23Longstats010 : triStatsFast 104 28 28 10 = (19019, 1117941, 332981) := w22Longstats010

theorem w23Longrank010 : triRankFastB 76 104 28 28 10 = 432047 := w22Longrank010

theorem w23Longug018 : pluckerUGFast 104 28 28 10 132 12 = (760167, 27018276) := w22Longug018

theorem w23Longug019 : pluckerUGFast 104 28 28 10 132 9 = (819793, 27370520) := w22Longug019


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longstats011 : triStatsFast 96 26 26 9 = (15120, 820875, 244410) := by decide +kernel

private theorem w23Longrank011_0 : triRankChunk 70 26 26 9 70 27 0 = 185085 := by decide +kernel
private theorem w23Longrank011_1 : triRankChunk 70 26 26 9 27 0 185085 = 315510 := by decide +kernel
theorem w23Longrank011 : triRankFastB 70 96 26 26 9 = 315510 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w23Longrank011_0]
  exact w23Longrank011_1

private def cML_w23Longug020 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23Longug020 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w23Longug020 : cFastB 26 26 9 122 26 26 = 180 := by decide +kernel
private theorem root_w23Longug020 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23Longug020 : buildCMid 26 26 9 122 (nmin (96 + 1) 26) 0 = cML_w23Longug020 := by decide +kernel
private theorem rl_w23Longug020 : buildRInf 8 180 200 1 = rIL_w23Longug020 := by decide +kernel
private theorem w23Longug020_0 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 26 122 0 0 = (130200, 1426580) := by decide +kernel
private theorem w23Longug020_1 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 26 96 130200 1426580 = (409517, 8003553) := by decide +kernel
private theorem w23Longug020_2 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 26 70 409517 8003553 = (567337, 15718403) := by decide +kernel
private theorem w23Longug020_3 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 26 44 567337 15718403 = (607447, 18586940) := by decide +kernel
private theorem w23Longug020_4 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 26 18 607447 18586940 = (607447, 18586940) := by decide +kernel
private theorem w23Longug020_5 : pluckerChunk 96 26 26 9 122 8 13 cML_w23Longug020 rIL_w23Longug020 180 18 0 607447 18586940 = (607447, 18586940) := by decide +kernel
theorem w23Longug020 : pluckerUGFast 96 26 26 9 122 8 = (607447, 18586940) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug020 root_w23Longug020 cm_w23Longug020 rl_w23Longug020
  rw [show 26 + 122 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w23Longug020_0]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23Longug020_1]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23Longug020_2]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23Longug020_3]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23Longug020_4]
  exact w23Longug020_5

theorem w23Longstats012 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := endProjstats032

theorem w23Longrank012 : triRankFastB 46 63 18 18 6 = 68600 := endProjrank032

theorem w23Longug021 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := endProjug057

theorem w23Longug022 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := endProjug058

theorem w23Longstats013 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := endProjstats005

theorem w23Longrank013 : triRankFastB 45 62 17 17 5 = 57030 := endProjrank005

theorem w23Longug023 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := endProjug009

theorem w23Longug024 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := endProjug010

theorem w23Longstats014 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := w21Longstats016

theorem w23Longrank014 : triRankFastB 48 66 18 18 5 = 69930 := w21Longrank016


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug025 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := w21Longug030

theorem w23Longug026 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := w21Longug031

theorem w23Longstats015 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := w21Longstats017

theorem w23Longrank015 : triRankFastB 62 85 24 24 8 = 208305 := w21Longrank017

theorem w23Longug027 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := w21Longug032

theorem w23Longug028 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := w21Longug033

theorem w23Longstats016 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := w21Longstats036

theorem w23Longrank016 : triRankFastB 75 102 32 32 14 = 545544 := w21Longrank036

private def cML_w23Longug029 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w23Longug029 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279]
private theorem cMF_w23Longug029 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w23Longug029 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w23Longug029 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w23Longug029 := by decide +kernel
private theorem rl_w23Longug029 : buildRInf 13 285 200 1 = rIL_w23Longug029 := by decide +kernel
private theorem w23Longug029_0 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 140 0 0 = (134638, 2133984) := by decide +kernel
private theorem w23Longug029_1 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 114 134638 2133984 = (577496, 12937291) := by decide +kernel
private theorem w23Longug029_2 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 88 577496 12937291 = (852667, 26336807) := by decide +kernel
private theorem w23Longug029_3 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 62 852667 26336807 = (938342, 32534955) := by decide +kernel
private theorem w23Longug029_4 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 36 938342 32534955 = (938888, 32586859) := by decide +kernel
private theorem w23Longug029_5 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 26 10 938888 32586859 = (938888, 32586859) := by decide +kernel
private theorem w23Longug029_6 : pluckerChunk 102 32 32 14 134 13 16 cML_w23Longug029 rIL_w23Longug029 285 10 0 938888 32586859 = (938888, 32586859) := by decide +kernel
theorem w23Longug029 : pluckerUGFast 102 32 32 14 134 13 = (938888, 32586859) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug029 root_w23Longug029 cm_w23Longug029 rl_w23Longug029
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w23Longug029_5]
  exact w23Longug029_6

theorem w23Longug030 : pluckerUGFast 102 32 32 14 134 2 = (1330661, 34213394) := w141ug058

theorem w23Longstats017 : triStatsFast 78 24 24 9 = (10720, 480040, 161105) := by decide +kernel

private theorem w23Longrank017_0 : triRankChunk 57 24 24 9 70 9 0 = 170796 := by decide +kernel
private theorem w23Longrank017_1 : triRankChunk 57 24 24 9 9 0 170796 = 179211 := by decide +kernel
theorem w23Longrank017 : triRankFastB 57 78 24 24 9 = 179211 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w23Longrank017_0]
  exact w23Longrank017_1

private def cML_w23Longug031 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w23Longug031 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem cMF_w23Longug031 : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_w23Longug031 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w23Longug031 : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_w23Longug031 := by decide +kernel
private theorem rl_w23Longug031 : buildRInf 6 160 200 1 = rIL_w23Longug031 := by decide +kernel
private theorem w23Longug031_0 : pluckerChunk 78 24 24 9 102 6 12 cML_w23Longug031 rIL_w23Longug031 160 26 100 0 0 = (102496, 923669) := by decide +kernel
private theorem w23Longug031_1 : pluckerChunk 78 24 24 9 102 6 12 cML_w23Longug031 rIL_w23Longug031 160 26 74 102496 923669 = (283303, 4975638) := by decide +kernel
private theorem w23Longug031_2 : pluckerChunk 78 24 24 9 102 6 12 cML_w23Longug031 rIL_w23Longug031 160 26 48 283303 4975638 = (356210, 8376406) := by decide +kernel
private theorem w23Longug031_3 : pluckerChunk 78 24 24 9 102 6 12 cML_w23Longug031 rIL_w23Longug031 160 26 22 356210 8376406 = (359105, 8569941) := by decide +kernel
private theorem w23Longug031_4 : pluckerChunk 78 24 24 9 102 6 12 cML_w23Longug031 rIL_w23Longug031 160 22 0 359105 8569941 = (359105, 8569941) := by decide +kernel
theorem w23Longug031 : pluckerUGFast 78 24 24 9 102 6 = (359105, 8569941) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug031 root_w23Longug031 cm_w23Longug031 rl_w23Longug031
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w23Longug031_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w23Longug031_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w23Longug031_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w23Longug031_3]
  exact w23Longug031_4


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w23Longug032 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w23Longug032 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_w23Longug032 : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_w23Longug032 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w23Longug032 : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_w23Longug032 := by decide +kernel
private theorem rl_w23Longug032 : buildRInf 2 160 200 1 = rIL_w23Longug032 := by decide +kernel
private theorem w23Longug032_0 : pluckerChunk 78 24 24 9 102 2 12 cML_w23Longug032 rIL_w23Longug032 160 26 100 0 0 = (109295, 543882) := by decide +kernel
private theorem w23Longug032_1 : pluckerChunk 78 24 24 9 102 2 12 cML_w23Longug032 rIL_w23Longug032 160 26 74 109295 543882 = (315698, 3940766) := by decide +kernel
private theorem w23Longug032_2 : pluckerChunk 78 24 24 9 102 2 12 cML_w23Longug032 rIL_w23Longug032 160 26 48 315698 3940766 = (415903, 8007326) := by decide +kernel
private theorem w23Longug032_3 : pluckerChunk 78 24 24 9 102 2 12 cML_w23Longug032 rIL_w23Longug032 160 26 22 415903 8007326 = (428038, 8747934) := by decide +kernel
private theorem w23Longug032_4 : pluckerChunk 78 24 24 9 102 2 12 cML_w23Longug032 rIL_w23Longug032 160 22 0 428038 8747934 = (428038, 8747934) := by decide +kernel
theorem w23Longug032 : pluckerUGFast 78 24 24 9 102 2 = (428038, 8747934) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug032 root_w23Longug032 cm_w23Longug032 rl_w23Longug032
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w23Longug032_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w23Longug032_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w23Longug032_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w23Longug032_3]
  exact w23Longug032_4

theorem w23Longstats018 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := w21Longstats026

theorem w23Longrank018 : triRankFastB 43 59 17 17 7 = 57832 := w21Longrank026

private def cML_w23Longug033 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w23Longug033 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w23Longug033 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem root_w23Longug033 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w23Longug033 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_w23Longug033 := by decide +kernel
private theorem rl_w23Longug033 : buildRInf 2 88 200 1 = rIL_w23Longug033 := by decide +kernel
private theorem w23Longug033_0 : pluckerChunk 59 17 17 7 76 2 9 cML_w23Longug033 rIL_w23Longug033 88 26 67 0 0 = (60887, 372917) := by decide +kernel
private theorem w23Longug033_1 : pluckerChunk 59 17 17 7 76 2 9 cML_w23Longug033 rIL_w23Longug033 88 26 41 60887 372917 = (122840, 1758359) := by decide +kernel
private theorem w23Longug033_2 : pluckerChunk 59 17 17 7 76 2 9 cML_w23Longug033 rIL_w23Longug033 88 26 15 122840 1758359 = (132183, 2158220) := by decide +kernel
private theorem w23Longug033_3 : pluckerChunk 59 17 17 7 76 2 9 cML_w23Longug033 rIL_w23Longug033 88 15 0 132183 2158220 = (132183, 2158220) := by decide +kernel
theorem w23Longug033 : pluckerUGFast 59 17 17 7 76 2 = (132183, 2158220) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug033 root_w23Longug033 cm_w23Longug033 rl_w23Longug033
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w23Longug033_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w23Longug033_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w23Longug033_2]
  exact w23Longug033_3

theorem w23Longug034 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := w21Longug049

theorem w23Longstats019 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := w21Longstats024

theorem w23Longrank019 : triRankFastB 35 48 14 14 6 = 27566 := w21Longrank024

theorem w23Longug035 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := w21Longug046

theorem w23Longstats020 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := w21Longstats025

theorem w23Longrank020 : triRankFastB 70 96 27 27 10 = 342650 := w21Longrank025

theorem w23Longug036 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := w21Longug047

theorem w23Longug037 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := w21Longug048

theorem w23Longstats021 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := w21Longstats023


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longrank021 : triRankFastB 41 56 16 16 6 = 46312 := w21Longrank023

theorem w23Longug038 : pluckerUGFast 56 16 16 6 72 2 = (103679, 1624767) := w21Longug044

theorem w23Longug039 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := w21Longug045

theorem w23Longstats022 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := w21Longstats022

theorem w23Longrank022 : triRankFastB 52 71 22 22 9 = 130596 := w21Longrank022

theorem w23Longug040 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := w21Longug050

theorem w23Longug041 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := w21Longug043

theorem w23Longstats023 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := endProjstats074

theorem w23Longrank023 : triRankFastB 49 67 20 20 8 = 98324 := endProjrank074

theorem w23Longug042 : pluckerUGFast 67 20 20 8 87 7 = (180760, 3996232) := w22TightTriad8ug094

theorem w23Longug043 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := endProjug145

theorem w23Longstats024 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := w22Longstats025

theorem w23Longrank024 : triRankFastB 78 107 31 31 12 = 551563 := w22Longrank025


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug044 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := w22Longug047

theorem w23Longug045 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := w22Longug048

theorem w23Longstats025 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := w141stats048

theorem w23Longrank025 : triRankFastB 74 101 31 31 13 = 499146 := w141rank048

private def cML_w23Longug046 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23Longug046 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem cMF_w23Longug046 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w23Longug046 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23Longug046 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w23Longug046 := by decide +kernel
private theorem rl_w23Longug046 : buildRInf 15 266 200 1 = rIL_w23Longug046 := by decide +kernel
private theorem w23Longug046_0 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 137 0 0 = (129451, 2310860) := by decide +kernel
private theorem w23Longug046_1 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 111 129451 2310860 = (525563, 13032221) := by decide +kernel
private theorem w23Longug046_2 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 85 525563 13032221 = (757691, 25020964) := by decide +kernel
private theorem w23Longug046_3 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 59 757691 25020964 = (816563, 29409560) := by decide +kernel
private theorem w23Longug046_4 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 33 816563 29409560 = (816564, 29409661) := by decide +kernel
private theorem w23Longug046_5 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 26 7 816564 29409661 = (816564, 29409661) := by decide +kernel
private theorem w23Longug046_6 : pluckerChunk 101 31 31 13 132 15 16 cML_w23Longug046 rIL_w23Longug046 266 7 0 816564 29409661 = (816564, 29409661) := by decide +kernel
theorem w23Longug046 : pluckerUGFast 101 31 31 13 132 15 = (816564, 29409661) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug046 root_w23Longug046 cm_w23Longug046 rl_w23Longug046
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w23Longug046_5]
  exact w23Longug046_6

private def cML_w23Longug047 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23Longug047 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w23Longug047 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w23Longug047 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23Longug047 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w23Longug047 := by decide +kernel
private theorem rl_w23Longug047 : buildRInf 2 266 200 1 = rIL_w23Longug047 := by decide +kernel
private theorem w23Longug047_0 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 137 0 0 = (151928, 736196) := by decide +kernel
private theorem w23Longug047_1 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 111 151928 736196 = (653989, 6558924) := by decide +kernel
private theorem w23Longug047_2 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 85 653989 6558924 = (1011750, 18590640) := by decide +kernel
private theorem w23Longug047_3 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 59 1011750 18590640 = (1189758, 28999491) := by decide +kernel
private theorem w23Longug047_4 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 33 1189758 28999491 = (1218130, 31261451) := by decide +kernel
private theorem w23Longug047_5 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 26 7 1218130 31261451 = (1218130, 31261451) := by decide +kernel
private theorem w23Longug047_6 : pluckerChunk 101 31 31 13 132 2 16 cML_w23Longug047 rIL_w23Longug047 266 7 0 1218130 31261451 = (1218130, 31261451) := by decide +kernel
theorem w23Longug047 : pluckerUGFast 101 31 31 13 132 2 = (1218130, 31261451) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug047 root_w23Longug047 cm_w23Longug047 rl_w23Longug047
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w23Longug047_5]
  exact w23Longug047_6

theorem w23Longstats026 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := w21Longstats029

theorem w23Longrank026 : triRankFastB 52 71 21 21 9 = 123194 := w21Longrank029

theorem w23Longug048 : pluckerUGFast 71 21 21 9 92 5 = (248403, 5364416) := w21Longug056

theorem w23Longug049 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := w21Longug057

theorem w23Longstats027 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := w21Longstats030

theorem w23Longrank027 : triRankFastB 38 52 15 15 6 = 36134 := w21Longrank030

theorem w23Longug050 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := w21Longug058


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug051 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := w21Longug059

theorem w23Longstats028 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := w21Longstats031

theorem w23Longrank028 : triRankFastB 30 41 12 12 5 = 15555 := w21Longrank031

theorem w23Longug052 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := w21Longug060

theorem w23Longstats029 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := w21Longstats032

theorem w23Longrank029 : triRankFastB 62 85 24 24 9 = 217615 := w21Longrank032

theorem w23Longug053 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := w21Longug061

theorem w23Longug054 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := w21Longug062

theorem w23Longug055 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := w21Longug063

theorem w23Longstats030 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w21Longstats033

theorem w23Longrank030 : triRankFastB 46 63 19 19 7 = 76935 := w21Longrank033

theorem w23Longug056 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := w21Longug064

theorem w23Longug057 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w21Longug065


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longstats031 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := w21Longstats034

theorem w23Longrank031 : triRankFastB 39 53 16 16 6 = 41306 := w21Longrank034

theorem w23Longug058 : pluckerUGFast 53 16 16 6 69 5 = (77077, 1323375) := w21Longug066

theorem w23Longug059 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := w21Longug067

theorem w23Longstats032 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := w21Longstats044

theorem w23Longrank032 : triRankFastB 68 93 27 27 10 = 320473 := w21Longrank044

theorem w23Longug060 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := w21Longug085

theorem w23Longug061 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := w21Longug086

private def cML_w23Longug062 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23Longug062 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242]
private theorem cMF_w23Longug062 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w23Longug062 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23Longug062 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w23Longug062 := by decide +kernel
private theorem rl_w23Longug062 : buildRInf 16 266 200 1 = rIL_w23Longug062 := by decide +kernel
private theorem w23Longug062_0 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 137 0 0 = (127722, 2407782) := by decide +kernel
private theorem w23Longug062_1 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 111 127722 2407782 = (517045, 13335517) := by decide +kernel
private theorem w23Longug062_2 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 85 517045 13335517 = (742153, 25181702) := by decide +kernel
private theorem w23Longug062_3 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 59 742153 25181702 = (795589, 29205555) := by decide +kernel
private theorem w23Longug062_4 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 33 795589 29205555 = (795589, 29205555) := by decide +kernel
private theorem w23Longug062_5 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 26 7 795589 29205555 = (795589, 29205555) := by decide +kernel
private theorem w23Longug062_6 : pluckerChunk 101 31 31 13 132 16 16 cML_w23Longug062 rIL_w23Longug062 266 7 0 795589 29205555 = (795589, 29205555) := by decide +kernel
theorem w23Longug062 : pluckerUGFast 101 31 31 13 132 16 = (795589, 29205555) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug062 root_w23Longug062 cm_w23Longug062 rl_w23Longug062
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w23Longug062_5]
  exact w23Longug062_6

private def cML_w23Longug063 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23Longug063 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w23Longug063 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w23Longug063 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23Longug063 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w23Longug063 := by decide +kernel
private theorem rl_w23Longug063 : buildRInf 1 266 200 1 = rIL_w23Longug063 := by decide +kernel
private theorem w23Longug063_0 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 137 0 0 = (153657, 590862) := by decide +kernel
private theorem w23Longug063_1 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 111 153657 590862 = (666214, 5763924) := by decide +kernel
private theorem w23Longug063_2 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 85 666214 5763924 = (1040281, 17468368) := by decide +kernel
private theorem w23Longug063_3 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 59 1040281 17468368 = (1234646, 28395920) := by decide +kernel
private theorem w23Longug063_4 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 33 1234646 28395920 = (1272385, 31334828) := by decide +kernel
private theorem w23Longug063_5 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 26 7 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem w23Longug063_6 : pluckerChunk 101 31 31 13 132 1 16 cML_w23Longug063 rIL_w23Longug063 266 7 0 1272385 31334828 = (1272385, 31334828) := by decide +kernel
theorem w23Longug063 : pluckerUGFast 101 31 31 13 132 1 = (1272385, 31334828) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug063 root_w23Longug063 cm_w23Longug063 rl_w23Longug063
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w23Longug063_5]
  exact w23Longug063_6

theorem w23Longstats033 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := w21Longstats054

theorem w23Longrank033 : triRankFastB 52 71 21 21 8 = 119474 := w21Longrank054

private def cML_w23Longug064 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w23Longug064 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119]
private theorem cMF_w23Longug064 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w23Longug064 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w23Longug064 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w23Longug064 := by decide +kernel
private theorem rl_w23Longug064 : buildRInf 6 126 200 1 = rIL_w23Longug064 := by decide +kernel
private theorem w23Longug064_0 : pluckerChunk 71 21 21 8 92 6 11 cML_w23Longug064 rIL_w23Longug064 126 26 87 0 0 = (84453, 802116) := by decide +kernel
private theorem w23Longug064_1 : pluckerChunk 71 21 21 8 92 6 11 cML_w23Longug064 rIL_w23Longug064 126 26 61 84453 802116 = (199472, 3670355) := by decide +kernel
private theorem w23Longug064_2 : pluckerChunk 71 21 21 8 92 6 11 cML_w23Longug064 rIL_w23Longug064 126 26 35 199472 3670355 = (231035, 5171587) := by decide +kernel
private theorem w23Longug064_3 : pluckerChunk 71 21 21 8 92 6 11 cML_w23Longug064 rIL_w23Longug064 126 26 9 231035 5171587 = (231042, 5172075) := by decide +kernel
private theorem w23Longug064_4 : pluckerChunk 71 21 21 8 92 6 11 cML_w23Longug064 rIL_w23Longug064 126 9 0 231042 5172075 = (231042, 5172075) := by decide +kernel
theorem w23Longug064 : pluckerUGFast 71 21 21 8 92 6 = (231042, 5172075) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug064 root_w23Longug064 cm_w23Longug064 rl_w23Longug064
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w23Longug064_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w23Longug064_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w23Longug064_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w23Longug064_3]
  exact w23Longug064_4


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug065 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := w21Longug108

theorem w23Longstats034 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := w21Longstats043

theorem w23Longrank034 : triRankFastB 36 49 14 14 5 = 28020 := w21Longrank043

theorem w23Longug066 : pluckerUGFast 49 14 14 5 63 2 = (61015, 855160) := w22Longug088

theorem w23Longug067 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := w21Longug084

theorem w23Longstats035 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := w21Longstats039

theorem w23Longrank035 : triRankFastB 27 37 10 10 4 = 9470 := w21Longrank039

theorem w23Longug068 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := w21Longug076

theorem w23Longstats036 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := w21Longstats040

theorem w23Longrank036 : triRankFastB 59 81 23 23 8 = 177300 := w21Longrank040

theorem w23Longug069 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := w21Longug077

theorem w23Longug070 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := w21Longug078

theorem w23Longstats037 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := w22TightTriad8stats036


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longrank037 : triRankFastB 31 42 12 12 5 = 16755 := w22TightTriad8rank036

theorem w23Longug071 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := w22TightTriad8ug069

theorem w23Longug072 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := w22TightTriad8ug070

theorem w23Longstats038 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := w21Longstats042

theorem w23Longrank038 : triRankFastB 40 55 16 16 6 = 43771 := w21Longrank042

theorem w23Longug073 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := w21Longug081

theorem w23Longug074 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := w21Longug082

theorem w23Longug075 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := w21Longug083

theorem w23Longstats039 : triStatsFast 79 24 24 10 = (11220, 508145, 171050) := by decide +kernel

private theorem w23Longrank039_0 : triRankChunk 58 24 24 10 70 10 0 = 181001 := by decide +kernel
private theorem w23Longrank039_1 : triRankChunk 58 24 24 10 10 0 181001 = 192276 := by decide +kernel
theorem w23Longrank039 : triRankFastB 58 79 24 24 10 = 192276 := by
  apply triRankFastB_of_chunk
  rw [show 79 + 1 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w23Longrank039_0]
  exact w23Longrank039_1

private def cML_w23Longug076 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23Longug076 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w23Longug076 : cFastB 24 24 10 103 24 24 = 165 := by decide +kernel
private theorem root_w23Longug076 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23Longug076 : buildCMid 24 24 10 103 (nmin (79 + 1) 24) 0 = cML_w23Longug076 := by decide +kernel
private theorem rl_w23Longug076 : buildRInf 11 165 200 1 = rIL_w23Longug076 := by decide +kernel
private theorem w23Longug076_0 : pluckerChunk 79 24 24 10 103 11 12 cML_w23Longug076 rIL_w23Longug076 165 26 101 0 0 = (96916, 1354187) := by decide +kernel
private theorem w23Longug076_1 : pluckerChunk 79 24 24 10 103 11 12 cML_w23Longug076 rIL_w23Longug076 165 26 75 96916 1354187 = (263852, 6002310) := by decide +kernel
private theorem w23Longug076_2 : pluckerChunk 79 24 24 10 103 11 12 cML_w23Longug076 rIL_w23Longug076 165 26 49 263852 6002310 = (319870, 8885573) := by decide +kernel
private theorem w23Longug076_3 : pluckerChunk 79 24 24 10 103 11 12 cML_w23Longug076 rIL_w23Longug076 165 26 23 319870 8885573 = (320269, 8914605) := by decide +kernel
private theorem w23Longug076_4 : pluckerChunk 79 24 24 10 103 11 12 cML_w23Longug076 rIL_w23Longug076 165 23 0 320269 8914605 = (320269, 8914605) := by decide +kernel
theorem w23Longug076 : pluckerUGFast 79 24 24 10 103 11 = (320269, 8914605) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug076 root_w23Longug076 cm_w23Longug076 rl_w23Longug076
  rw [show 24 + 103 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w23Longug076_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w23Longug076_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w23Longug076_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w23Longug076_3]
  exact w23Longug076_4

private def cML_w23Longug077 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23Longug077 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w23Longug077 : cFastB 24 24 10 103 24 24 = 165 := by decide +kernel
private theorem root_w23Longug077 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23Longug077 : buildCMid 24 24 10 103 (nmin (79 + 1) 24) 0 = cML_w23Longug077 := by decide +kernel
private theorem rl_w23Longug077 : buildRInf 0 165 200 1 = rIL_w23Longug077 := by decide +kernel
private theorem w23Longug077_0 : pluckerChunk 79 24 24 10 103 0 12 cML_w23Longug077 rIL_w23Longug077 165 26 101 0 0 = (115805, 334896) := by decide +kernel
private theorem w23Longug077_1 : pluckerChunk 79 24 24 10 103 0 12 cML_w23Longug077 rIL_w23Longug077 165 26 75 115805 334896 = (351349, 3255551) := by decide +kernel
private theorem w23Longug077_2 : pluckerChunk 79 24 24 10 103 0 12 cML_w23Longug077 rIL_w23Longug077 165 26 49 351349 3255551 = (480686, 7892300) := by decide +kernel
private theorem w23Longug077_3 : pluckerChunk 79 24 24 10 103 0 12 cML_w23Longug077 rIL_w23Longug077 165 26 23 480686 7892300 = (507947, 9457228) := by decide +kernel
private theorem w23Longug077_4 : pluckerChunk 79 24 24 10 103 0 12 cML_w23Longug077 rIL_w23Longug077 165 23 0 507947 9457228 = (507947, 9457228) := by decide +kernel
theorem w23Longug077 : pluckerUGFast 79 24 24 10 103 0 = (507947, 9457228) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug077 root_w23Longug077 cm_w23Longug077 rl_w23Longug077
  rw [show 24 + 103 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w23Longug077_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w23Longug077_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w23Longug077_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w23Longug077_3]
  exact w23Longug077_4

theorem w23Longstats040 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := w21Longstats046


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longrank040 : triRankFastB 47 64 20 20 8 = 89312 := w21Longrank046

theorem w23Longug078 : pluckerUGFast 64 20 20 8 84 5 = (176914, 3477587) := w21Longug089

theorem w23Longug079 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := w21Longug090

theorem w23Longug080 : pluckerUGFast 52 15 15 6 67 3 = (75635, 1174578) := endProjug173

private def cML_w23Longug081 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w23Longug081 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_w23Longug081 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem root_w23Longug081 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w23Longug081 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_w23Longug081 := by decide +kernel
private theorem rl_w23Longug081 : buildRInf 1 48 200 1 = rIL_w23Longug081 := by decide +kernel
private theorem w23Longug081_0 : pluckerChunk 41 12 12 5 53 1 6 cML_w23Longug081 rIL_w23Longug081 48 26 39 0 0 = (25724, 166205) := by decide +kernel
private theorem w23Longug081_1 : pluckerChunk 41 12 12 5 53 1 6 cML_w23Longug081 rIL_w23Longug081 48 26 13 25724 166205 = (36509, 406013) := by decide +kernel
private theorem w23Longug081_2 : pluckerChunk 41 12 12 5 53 1 6 cML_w23Longug081 rIL_w23Longug081 48 13 0 36509 406013 = (36509, 406013) := by decide +kernel
theorem w23Longug081 : pluckerUGFast 41 12 12 5 53 1 = (36509, 406013) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug081 root_w23Longug081 cm_w23Longug081 rl_w23Longug081
  rw [show 12 + 53 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23Longug081_0]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23Longug081_1]
  exact w23Longug081_2

theorem w23Longstats041 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := w21Longstats048

theorem w23Longrank041 : triRankFastB 29 40 10 10 3 = 10180 := w21Longrank048

theorem w23Longug082 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := w21Longug093

theorem w23Longstats042 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := w21Longstats049

theorem w23Longrank042 : triRankFastB 54 74 21 21 8 = 130311 := w21Longrank049

theorem w23Longug083 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := w21Longug094

theorem w23Longug084 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := w21Longug095

theorem w23Longstats043 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := w21Longstats057


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longrank043 : triRankFastB 35 48 14 14 5 = 26280 := w21Longrank057

theorem w23Longug085 : pluckerUGFast 48 14 14 5 62 2 = (58331, 799497) := w21Longug115

theorem w23Longug086 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := w21Longug116

theorem w23Longstats044 : triStatsFast 34 10 10 4 = (1050, 20370, 6540) := by decide +kernel

private theorem w23Longrank044_0 : triRankChunk 25 10 10 4 35 0 0 = 7965 := by decide +kernel
theorem w23Longrank044 : triRankFastB 25 34 10 10 4 = 7965 := by
  apply triRankFastB_of_chunk
  exact w23Longrank044_0

private def cML_w23Longug087 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_w23Longug087 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_w23Longug087 : cFastB 10 10 4 44 10 10 = 35 := by decide +kernel
private theorem root_w23Longug087 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_w23Longug087 : buildCMid 10 10 4 44 (nmin (34 + 1) 10) 0 = cML_w23Longug087 := by decide +kernel
private theorem rl_w23Longug087 : buildRInf 0 35 200 1 = rIL_w23Longug087 := by decide +kernel
private theorem w23Longug087_0 : pluckerChunk 34 10 10 4 44 0 5 cML_w23Longug087 rIL_w23Longug087 35 26 28 0 0 = (16340, 91477) := by decide +kernel
private theorem w23Longug087_1 : pluckerChunk 34 10 10 4 44 0 5 cML_w23Longug087 rIL_w23Longug087 35 26 2 16340 91477 = (20370, 173101) := by decide +kernel
private theorem w23Longug087_2 : pluckerChunk 34 10 10 4 44 0 5 cML_w23Longug087 rIL_w23Longug087 35 2 0 20370 173101 = (20370, 173101) := by decide +kernel
theorem w23Longug087 : pluckerUGFast 34 10 10 4 44 0 = (20370, 173101) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug087 root_w23Longug087 cm_w23Longug087 rl_w23Longug087
  rw [show 10 + 44 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23Longug087_0]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23Longug087_1]
  exact w23Longug087_2

theorem w23Longug088 : pluckerUGFast 52 15 15 6 67 7 = (61094, 1131368) := endProjug123

theorem w23Longstats045 : triStatsFast 37 11 11 4 = (1300, 27480, 8810) := w22TightPairstats015

theorem w23Longrank045 : triRankFastB 27 37 11 11 4 = 10510 := w22TightPairrank015

theorem w23Longug089 : pluckerUGFast 37 11 11 4 48 0 = (27449, 251927) := w22TightPairug028

theorem w23Longstats046 : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := w22TightTriad8stats046

theorem w23Longrank046 : triRankFastB 75 102 32 32 13 = 536144 := w22TightTriad8rank046

private def cML_w23Longug090 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w23Longug090 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w23Longug090 : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w23Longug090 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w23Longug090 : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w23Longug090 := by decide +kernel
private theorem rl_w23Longug090 : buildRInf 18 280 200 1 = rIL_w23Longug090 := by decide +kernel
private theorem w23Longug090_0 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 140 0 0 = (125993, 2627239) := by decide +kernel
private theorem w23Longug090_1 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 114 125993 2627239 = (525725, 14437274) := by decide +kernel
private theorem w23Longug090_2 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 88 525725 14437274 = (757775, 26922734) := by decide +kernel
private theorem w23Longug090_3 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 62 757775 26922734 = (810545, 30956321) := by decide +kernel
private theorem w23Longug090_4 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 36 810545 30956321 = (810545, 30956321) := by decide +kernel
private theorem w23Longug090_5 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 26 10 810545 30956321 = (810545, 30956321) := by decide +kernel
private theorem w23Longug090_6 : pluckerChunk 102 32 32 13 134 18 16 cML_w23Longug090 rIL_w23Longug090 280 10 0 810545 30956321 = (810545, 30956321) := by decide +kernel
theorem w23Longug090 : pluckerUGFast 102 32 32 13 134 18 = (810545, 30956321) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug090 root_w23Longug090 cm_w23Longug090 rl_w23Longug090
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w23Longug090_5]
  exact w23Longug090_6


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug091 : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := w22TightTriad8ug091

theorem w23Longstats047 : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := w141stats066

theorem w23Longrank047 : triRankFastB 57 78 23 23 9 = 170424 := w141rank066

theorem w23Longug092 : pluckerUGFast 78 23 23 9 101 10 = (294212, 7953598) := w141ug129

theorem w23Longug093 : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := w141ug130

private def cML_w23Longug094 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w23Longug094 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w23Longug094 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w23Longug094 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w23Longug094 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w23Longug094 := by decide +kernel
private theorem rl_w23Longug094 : buildRInf 9 126 200 1 = rIL_w23Longug094 := by decide +kernel
private theorem w23Longug094_0 : pluckerChunk 71 21 21 8 92 9 11 cML_w23Longug094 rIL_w23Longug094 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem w23Longug094_1 : pluckerChunk 71 21 21 8 92 9 11 cML_w23Longug094 rIL_w23Longug094 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem w23Longug094_2 : pluckerChunk 71 21 21 8 92 9 11 cML_w23Longug094 rIL_w23Longug094 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem w23Longug094_3 : pluckerChunk 71 21 21 8 92 9 11 cML_w23Longug094 rIL_w23Longug094 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w23Longug094_4 : pluckerChunk 71 21 21 8 92 9 11 cML_w23Longug094 rIL_w23Longug094 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
theorem w23Longug094 : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug094 root_w23Longug094 cm_w23Longug094 rl_w23Longug094
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w23Longug094_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w23Longug094_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w23Longug094_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w23Longug094_3]
  exact w23Longug094_4

private def cML_w23Longug095 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w23Longug095 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w23Longug095 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w23Longug095 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w23Longug095 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w23Longug095 := by decide +kernel
private theorem rl_w23Longug095 : buildRInf 6 104 200 1 = rIL_w23Longug095 := by decide +kernel
private theorem w23Longug095_0 : pluckerChunk 63 19 19 7 82 6 10 cML_w23Longug095 rIL_w23Longug095 104 26 75 0 0 = (65706, 659627) := by decide +kernel
private theorem w23Longug095_1 : pluckerChunk 63 19 19 7 82 6 10 cML_w23Longug095 rIL_w23Longug095 104 26 49 65706 659627 = (136374, 2524997) := by decide +kernel
private theorem w23Longug095_2 : pluckerChunk 63 19 19 7 82 6 10 cML_w23Longug095 rIL_w23Longug095 104 26 23 136374 2524997 = (145829, 2968041) := by decide +kernel
private theorem w23Longug095_3 : pluckerChunk 63 19 19 7 82 6 10 cML_w23Longug095 rIL_w23Longug095 104 23 0 145829 2968041 = (145829, 2968041) := by decide +kernel
theorem w23Longug095 : pluckerUGFast 63 19 19 7 82 6 = (145829, 2968041) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug095 root_w23Longug095 cm_w23Longug095 rl_w23Longug095
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w23Longug095_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w23Longug095_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w23Longug095_2]
  exact w23Longug095_3

theorem w23Longug096 : pluckerUGFast 63 19 19 7 82 0 = (204103, 3074839) := w21Longug110

theorem w23Longstats048 : triStatsFast 57 17 17 6 = (4158, 135506, 43708) := w21Longstats063

theorem w23Longrank048 : triRankFastB 42 57 17 17 6 = 52359 := w21Longrank063

private def cML_w23Longug097 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w23Longug097 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_w23Longug097 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem root_w23Longug097 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w23Longug097 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_w23Longug097 := by decide +kernel
private theorem rl_w23Longug097 : buildRInf 4 84 200 1 = rIL_w23Longug097 := by decide +kernel
private theorem w23Longug097_0 : pluckerChunk 57 17 17 6 74 4 9 cML_w23Longug097 rIL_w23Longug097 84 26 65 0 0 = (53287, 454479) := by decide +kernel
private theorem w23Longug097_1 : pluckerChunk 57 17 17 6 74 4 9 cML_w23Longug097 rIL_w23Longug097 84 26 39 53287 454479 = (100633, 1655705) := by decide +kernel
private theorem w23Longug097_2 : pluckerChunk 57 17 17 6 74 4 9 cML_w23Longug097 rIL_w23Longug097 84 26 13 100633 1655705 = (104182, 1815288) := by decide +kernel
private theorem w23Longug097_3 : pluckerChunk 57 17 17 6 74 4 9 cML_w23Longug097 rIL_w23Longug097 84 13 0 104182 1815288 = (104182, 1815288) := by decide +kernel
theorem w23Longug097 : pluckerUGFast 57 17 17 6 74 4 = (104182, 1815288) := by
  apply pluckerUGFast_of_chunk cMF_w23Longug097 root_w23Longug097 cm_w23Longug097 rl_w23Longug097
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w23Longug097_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23Longug097_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23Longug097_2]
  exact w23Longug097_3

theorem w23Longug098 : pluckerUGFast 57 17 17 6 74 0 = (135180, 1859713) := w21Longug125

theorem w23Longstats049 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := endProjstats071


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longrank049 : triRankFastB 38 52 15 15 5 = 34116 := endProjrank071

theorem w23Longug099 : pluckerUGFast 52 15 15 5 67 3 = (71248, 1108852) := w22TightTriad8ug105

theorem w23Longug100 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := endProjug139

theorem w23Longstats050 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := w21Longstats041

theorem w23Longrank050 : triRankFastB 33 45 13 13 5 = 21180 := w21Longrank041

theorem w23Longug101 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := w21Longug079

theorem w23Longug102 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := w21Longug080

theorem w23Longstats051 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := w21Longstats059

theorem w23Longrank051 : triRankFastB 32 44 12 12 4 = 16900 := w21Longrank059

theorem w23Longug103 : pluckerUGFast 44 12 12 4 56 1 = (39623, 478790) := w21Longug119

theorem w23Longug104 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := w21Longug120

theorem w23Longstats052 : triStatsFast 39 11 11 4 = (1380, 30560, 9370) := w21Longstats060

theorem w23Longrank052 : triRankFastB 29 39 11 11 4 = 12350 := w21Longrank060


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug105 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := w21Longug121

theorem w23Longstats053 : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := w21Longstats061

theorem w23Longrank053 : triRankFastB 32 44 11 11 3 = 13900 := w21Longrank061

theorem w23Longug106 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := w21Longug122

theorem w23Longstats054 : triStatsFast 37 10 10 3 = (1056, 22072, 6326) := w22TightPairstats016

theorem w23Longrank054 : triRankFastB 27 37 10 10 3 = 8676 := w22TightPairrank016

theorem w23Longug107 : pluckerUGFast 37 10 10 3 47 0 = (21979, 207973) := w22TightPairug029

theorem w23Longstats055 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := w21Longstats062

theorem w23Longrank055 : triRankFastB 27 37 9 9 3 = 7820 := w21Longrank062

theorem w23Longug108 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := w21Longug123

theorem w23Longug109 : pluckerUGFast 53 16 16 6 69 3 = (86285, 1346351) := endProjug132

theorem w23Longstats056 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := w21Longstats066

theorem w23Longrank056 : triRankFastB 31 42 12 12 4 = 15730 := w21Longrank066


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w23Longug110 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := endProjug135

theorem w23Longug111 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := w21Longug130

theorem w23Longstats057 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := w21Longstats065

theorem w23Longrank057 : triRankFastB 40 55 15 15 5 = 38340 := w21Longrank065

theorem w23Longug112 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := w21Longug128

theorem w23Longug113 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := w21Longug129

theorem w23Longstats058 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := endProjstats014

theorem w23Longrank058 : triRankFastB 28 38 11 11 4 = 11410 := endProjrank014

theorem w23Longug114 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := endProjug025

theorem w23Longstats059 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := w21Longstats067

theorem w23Longrank059 : triRankFastB 35 48 13 13 5 = 24204 := w21Longrank067

theorem w23Longug115 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := w21Longug131

theorem w23Longug116 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := w21Longug132


end Koala7039.Projection

end BundlePiece17
