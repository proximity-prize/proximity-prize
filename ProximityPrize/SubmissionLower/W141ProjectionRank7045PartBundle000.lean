import ProximityPrize.SubmissionLower.ProjectionRule7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w141stats001 : triStatsFast 171 50 50 21 = (97020, 9469955, 3107863) := by decide +kernel

private theorem w141rank001_0 : triRankChunk 125 50 50 21 70 102 0 = 358745 := by decide +kernel
private theorem w141rank001_1 : triRankChunk 125 50 50 21 70 32 358745 = 2969344 := by decide +kernel
private theorem w141rank001_2 : triRankChunk 125 50 50 21 32 0 2969344 = 3556664 := by decide +kernel
theorem w141rank001 : triRankFastB 125 171 50 50 21 = 3556664 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, w141rank001_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w141rank001_1]
  exact w141rank001_2

private def cML_w141ug001 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w141ug001 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w141ug001 : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w141ug001 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w141ug001 : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w141ug001 := by decide +kernel
private theorem rl_w141ug001 : buildRInf 29 660 200 1 = rIL_w141ug001 := by decide +kernel
private theorem w141ug001_0 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 245 0 0 = (226275, 7203510) := by decide +kernel
private theorem w141ug001_1 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 219 226275 7203510 = (1505747, 51442919) := by decide +kernel
private theorem w141ug001_2 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 193 1505747 51442919 = (3166410, 134448106) := by decide +kernel
private theorem w141ug001_3 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 167 3166410 134448106 = (4380870, 226623306) := by decide +kernel
private theorem w141ug001_4 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 141 4380870 226623306 = (5149170, 304764746) := by decide +kernel
private theorem w141ug001_5 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 115 5149170 304764746 = (5473711, 345981593) := by decide +kernel
private theorem w141ug001_6 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 89 5473711 345981593 = (5498415, 349696653) := by decide +kernel
private theorem w141ug001_7 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 63 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w141ug001_8 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 37 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w141ug001_9 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 26 11 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w141ug001_10 : pluckerChunk 171 50 50 21 221 29 25 cML_w141ug001 rIL_w141ug001 660 11 0 5498415 349696653 = (5498415, 349696653) := by decide +kernel
theorem w141ug001 : pluckerUGFast 171 50 50 21 221 29 = (5498415, 349696653) := by
  apply pluckerUGFast_of_chunk cMF_w141ug001 root_w141ug001 cm_w141ug001 rl_w141ug001
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w141ug001_9]
  exact w141ug001_10

private def cML_w141ug002 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w141ug002 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639]
private theorem cMF_w141ug002 : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w141ug002 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w141ug002 : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w141ug002 := by decide +kernel
private theorem rl_w141ug002 : buildRInf 21 660 200 1 = rIL_w141ug002 := by decide +kernel
private theorem w141ug002_0 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 245 0 0 = (240107, 5722702) := by decide +kernel
private theorem w141ug002_1 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 219 240107 5722702 = (1607079, 42033755) := by decide +kernel
private theorem w141ug002_2 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 193 1607079 42033755 = (3407683, 117362958) := by decide +kernel
private theorem w141ug002_3 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 167 3407683 117362958 = (4762153, 209136848) := by decide +kernel
private theorem w141ug002_4 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 141 4762153 209136848 = (5670463, 294157498) := by decide +kernel
private theorem w141ug002_5 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 115 5670463 294157498 = (6132694, 349233359) := by decide +kernel
private theorem w141ug002_6 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 89 6132694 349233359 = (6213628, 360791378) := by decide +kernel
private theorem w141ug002_7 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 63 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w141ug002_8 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 37 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w141ug002_9 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 26 11 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w141ug002_10 : pluckerChunk 171 50 50 21 221 21 25 cML_w141ug002 rIL_w141ug002 660 11 0 6213628 360791378 = (6213628, 360791378) := by decide +kernel
theorem w141ug002 : pluckerUGFast 171 50 50 21 221 21 = (6213628, 360791378) := by
  apply pluckerUGFast_of_chunk cMF_w141ug002 root_w141ug002 cm_w141ug002 rl_w141ug002
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w141ug002_9]
  exact w141ug002_10

theorem w141stats002 : triStatsFast 125 37 37 14 = (38700, 2764740, 902680) := by decide +kernel

private theorem w141rank002_0 : triRankChunk 91 37 37 14 70 56 0 = 283975 := by decide +kernel
private theorem w141rank002_1 : triRankChunk 91 37 37 14 56 0 283975 = 1028336 := by decide +kernel
theorem w141rank002 : triRankFastB 91 125 37 37 14 = 1028336 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w141rank002_0]
  exact w141rank002_1

private def cML_w141ug003 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w141ug003 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357]
private theorem cMF_w141ug003 : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w141ug003 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w141ug003 : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w141ug003 := by decide +kernel
private theorem rl_w141ug003 : buildRInf 6 360 200 1 = rIL_w141ug003 := by decide +kernel
private theorem w141ug003_0 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 173 0 0 = (186508, 1648688) := by decide +kernel
private theorem w141ug003_1 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 147 186508 1648688 = (972976, 12995020) := by decide +kernel
private theorem w141ug003_2 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 121 972976 12995020 = (1640622, 36692980) := by decide +kernel
private theorem w141ug003_3 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 95 1640622 36692980 = (2064994, 62618646) := by decide +kernel
private theorem w141ug003_4 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 69 2064994 62618646 = (2246906, 78210993) := by decide +kernel
private theorem w141ug003_5 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 43 2246906 78210993 = (2262341, 79864174) := by decide +kernel
private theorem w141ug003_6 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 26 17 2262341 79864174 = (2262341, 79864174) := by decide +kernel
private theorem w141ug003_7 : pluckerChunk 125 37 37 14 162 6 18 cML_w141ug003 rIL_w141ug003 360 17 0 2262341 79864174 = (2262341, 79864174) := by decide +kernel
theorem w141ug003 : pluckerUGFast 125 37 37 14 162 6 = (2262341, 79864174) := by
  apply pluckerUGFast_of_chunk cMF_w141ug003 root_w141ug003 cm_w141ug003 rl_w141ug003
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug003_6]
  exact w141ug003_7

private def cML_w141ug004 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w141ug004 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_w141ug004 : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w141ug004 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w141ug004 : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w141ug004 := by decide +kernel
private theorem rl_w141ug004 : buildRInf 14 360 200 1 = rIL_w141ug004 := by decide +kernel
private theorem w141ug004_0 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 173 0 0 = (172676, 2908184) := by decide +kernel
private theorem w141ug004_1 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 147 172676 2908184 = (884494, 19467366) := by decide +kernel
private theorem w141ug004_2 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 121 884494 19467366 = (1453764, 45688366) := by decide +kernel
private theorem w141ug004_3 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 95 1453764 45688366 = (1779674, 69022846) := by decide +kernel
private theorem w141ug004_4 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 69 1779674 69022846 = (1870354, 77658105) := by decide +kernel
private theorem w141ug004_5 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 43 1870354 77658105 = (1870604, 77687971) := by decide +kernel
private theorem w141ug004_6 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 26 17 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem w141ug004_7 : pluckerChunk 125 37 37 14 162 14 18 cML_w141ug004 rIL_w141ug004 360 17 0 1870604 77687971 = (1870604, 77687971) := by decide +kernel
theorem w141ug004 : pluckerUGFast 125 37 37 14 162 14 = (1870604, 77687971) := by
  apply pluckerUGFast_of_chunk cMF_w141ug004 root_w141ug004 cm_w141ug004 rl_w141ug004
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug004_6]
  exact w141ug004_7

theorem w141stats003 : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := by decide +kernel

private theorem w141rank003_0 : triRankChunk 72 29 29 10 70 29 0 = 230336 := by decide +kernel
private theorem w141rank003_1 : triRankChunk 72 29 29 10 29 0 230336 = 396986 := by decide +kernel
theorem w141rank003 : triRankFastB 72 98 29 29 10 = 396986 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w141rank003_0]
  exact w141rank003_1

private def cML_w141ug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w141ug005 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem cMF_w141ug005 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w141ug005 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w141ug005 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w141ug005 := by decide +kernel
private theorem rl_w141ug005 : buildRInf 1 220 200 1 = rIL_w141ug005 := by decide +kernel
private theorem w141ug005_0 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 130 0 0 = (147340, 570950) := by decide +kernel
private theorem w141ug005_1 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 104 147340 570950 = (558470, 5330135) := by decide +kernel
private theorem w141ug005_2 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 78 558470 5330135 = (839685, 14937599) := by decide +kernel
private theorem w141ug005_3 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 52 839685 14937599 = (972296, 22743176) := by decide +kernel
private theorem w141ug005_4 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 26 972296 22743176 = (988566, 24038839) := by decide +kernel
private theorem w141ug005_5 : pluckerChunk 98 29 29 10 127 1 14 cML_w141ug005 rIL_w141ug005 220 26 0 988566 24038839 = (988566, 24038839) := by decide +kernel
theorem w141ug005 : pluckerUGFast 98 29 29 10 127 1 = (988566, 24038839) := by
  apply pluckerUGFast_of_chunk cMF_w141ug005 root_w141ug005 cm_w141ug005 rl_w141ug005
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w141ug005_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w141ug005_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w141ug005_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w141ug005_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w141ug005_4]
  exact w141ug005_5

private def cML_w141ug006 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w141ug006 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_w141ug006 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w141ug006 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w141ug006 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w141ug006 := by decide +kernel
private theorem rl_w141ug006 : buildRInf 10 220 200 1 = rIL_w141ug006 := by decide +kernel
private theorem w141ug006_0 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 130 0 0 = (131871, 1700300) := by decide +kernel
private theorem w141ug006_1 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 104 131871 1700300 = (473562, 9734663) := by decide +kernel
private theorem w141ug006_2 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 78 473562 9734663 = (671942, 19365063) := by decide +kernel
private theorem w141ug006_3 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 52 671942 19365063 = (725663, 23211771) := by decide +kernel
private theorem w141ug006_4 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 26 725663 23211771 = (725697, 23215012) := by decide +kernel
private theorem w141ug006_5 : pluckerChunk 98 29 29 10 127 10 14 cML_w141ug006 rIL_w141ug006 220 26 0 725697 23215012 = (725697, 23215012) := by decide +kernel
theorem w141ug006 : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := by
  apply pluckerUGFast_of_chunk cMF_w141ug006 root_w141ug006 cm_w141ug006 rl_w141ug006
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w141ug006_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w141ug006_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w141ug006_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w141ug006_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w141ug006_4]
  exact w141ug006_5

theorem w141stats004 : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141rank004_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w141rank004_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
theorem w141rank004 : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w141rank004_0]
  exact w141rank004_1

private def cML_w141ug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_w141ug007 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w141ug007 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug007 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w141ug007 := by decide +kernel
private theorem rl_w141ug007 : buildRInf 6 266 200 1 = rIL_w141ug007 := by decide +kernel
private theorem w141ug007_0 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 136 0 0 = (143283, 1267713) := by decide +kernel
private theorem w141ug007_1 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 110 143283 1267713 = (600732, 9074894) := by decide +kernel
private theorem w141ug007_2 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 84 600732 9074894 = (900642, 21363625) := by decide +kernel
private theorem w141ug007_3 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 58 900642 21363625 = (1021356, 29246410) := by decide +kernel
private theorem w141ug007_4 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 32 1021356 29246410 = (1027782, 29799156) := by decide +kernel
private theorem w141ug007_5 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 26 6 1027782 29799156 = (1027782, 29799156) := by decide +kernel
private theorem w141ug007_6 : pluckerChunk 100 31 31 13 131 6 16 cML_w141ug007 rIL_w141ug007 266 6 0 1027782 29799156 = (1027782, 29799156) := by decide +kernel
theorem w141ug007 : pluckerUGFast 100 31 31 13 131 6 = (1027782, 29799156) := by
  apply pluckerUGFast_of_chunk cMF_w141ug007 root_w141ug007 cm_w141ug007 rl_w141ug007
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w141ug007_5]
  exact w141ug007_6

private def cML_w141ug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug008 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w141ug008 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w141ug008 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug008 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w141ug008 := by decide +kernel
private theorem rl_w141ug008 : buildRInf 1 266 200 1 = rIL_w141ug008 := by decide +kernel
private theorem w141ug008_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w141ug008_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w141ug008_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w141ug008_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w141ug008_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w141ug008_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w141ug008_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w141ug008 rIL_w141ug008 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
theorem w141ug008 : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w141ug008 root_w141ug008 cm_w141ug008 rl_w141ug008
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w141ug008_5]
  exact w141ug008_6

theorem w141stats005 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel

private theorem w141rank005_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
theorem w141rank005 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact w141rank005_0

private def cML_w141ug009 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w141ug009 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w141ug009 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w141ug009 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w141ug009 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w141ug009 := by decide +kernel
private theorem rl_w141ug009 : buildRInf 1 108 200 1 = rIL_w141ug009 := by decide +kernel
private theorem w141ug009_0 : pluckerChunk 64 19 19 8 83 1 10 cML_w141ug009 rIL_w141ug009 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem w141ug009_1 : pluckerChunk 64 19 19 8 83 1 10 cML_w141ug009 rIL_w141ug009 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem w141ug009_2 : pluckerChunk 64 19 19 8 83 1 10 cML_w141ug009 rIL_w141ug009 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem w141ug009_3 : pluckerChunk 64 19 19 8 83 1 10 cML_w141ug009 rIL_w141ug009 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
theorem w141ug009 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_w141ug009 root_w141ug009 cm_w141ug009 rl_w141ug009
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug009_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug009_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug009_2]
  exact w141ug009_3

theorem w141stats006 : triStatsFast 174 51 51 22 = (103155, 10248685, 3380517) := by decide +kernel

private theorem w141rank006_0 : triRankChunk 127 51 51 22 70 105 0 = 364204 := by decide +kernel
private theorem w141rank006_1 : triRankChunk 127 51 51 22 70 35 364204 = 3081347 := by decide +kernel
private theorem w141rank006_2 : triRankChunk 127 51 51 22 35 0 3081347 = 3831859 := by decide +kernel
theorem w141rank006 : triRankFastB 127 174 51 51 22 = 3831859 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, w141rank006_0]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w141rank006_1]
  exact w141rank006_2

private def cML_w141ug010 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_w141ug010 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_w141ug010 : cFastB 51 51 22 225 51 51 = 690 := by decide +kernel
private theorem root_w141ug010 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem cm_w141ug010 : buildCMid 51 51 22 225 (nmin (174 + 1) 51) 0 = cML_w141ug010 := by decide +kernel
private theorem rl_w141ug010 : buildRInf 29 690 200 1 = rIL_w141ug010 := by decide +kernel
private theorem w141ug010_0 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 250 0 0 = (231462, 7368528) := by decide +kernel
private theorem w141ug010_1 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 224 231462 7368528 = (1551081, 52879663) := by decide +kernel
private theorem w141ug010_2 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 198 1551081 52879663 = (3349102, 141070638) := by decide +kernel
private theorem w141ug010_3 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 172 3349102 141070638 = (4680562, 240902383) := by decide +kernel
private theorem w141ug010_4 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 146 4680562 240902383 = (5545582, 328109828) := by decide +kernel
private theorem w141ug010_5 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 120 5545582 328109828 = (5945077, 378553129) := by decide +kernel
private theorem w141ug010_6 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 94 5945077 378553129 = (5991082, 385440370) := by decide +kernel
private theorem w141ug010_7 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 68 5991082 385440370 = (5991082, 385440370) := by decide +kernel
private theorem w141ug010_8 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 42 5991082 385440370 = (5991082, 385440370) := by decide +kernel
private theorem w141ug010_9 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 26 16 5991082 385440370 = (5991082, 385440370) := by decide +kernel
private theorem w141ug010_10 : pluckerChunk 174 51 51 22 225 29 26 cML_w141ug010 rIL_w141ug010 690 16 0 5991082 385440370 = (5991082, 385440370) := by decide +kernel
theorem w141ug010 : pluckerUGFast 174 51 51 22 225 29 = (5991082, 385440370) := by
  apply pluckerUGFast_of_chunk cMF_w141ug010 root_w141ug010 cm_w141ug010 rl_w141ug010
  rw [show 51 + 225 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w141ug010_9]
  exact w141ug010_10

private def cML_w141ug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_w141ug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem cMF_w141ug011 : cFastB 51 51 22 225 51 51 = 690 := by decide +kernel
private theorem root_w141ug011 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem cm_w141ug011 : buildCMid 51 51 22 225 (nmin (174 + 1) 51) 0 = cML_w141ug011 := by decide +kernel
private theorem rl_w141ug011 : buildRInf 22 690 200 1 = rIL_w141ug011 := by decide +kernel
private theorem w141ug011_0 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 250 0 0 = (243565, 6048615) := by decide +kernel
private theorem w141ug011_1 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 224 243565 6048615 = (1640114, 44426099) := by decide +kernel
private theorem w141ug011_2 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 198 1640114 44426099 = (3565954, 125176837) := by decide +kernel
private theorem w141ug011_3 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 172 3565954 125176837 = (5025308, 224213216) := by decide +kernel
private theorem w141ug011_4 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 146 5025308 224213216 = (6018222, 317275783) := by decide +kernel
private theorem w141ug011_5 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 120 6018222 317275783 = (6544712, 380110994) := by decide +kernel
private theorem w141ug011_6 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 94 6544712 380110994 = (6655229, 395955266) := by decide +kernel
private theorem w141ug011_7 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 68 6655229 395955266 = (6655234, 395956131) := by decide +kernel
private theorem w141ug011_8 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 42 6655234 395956131 = (6655234, 395956131) := by decide +kernel
private theorem w141ug011_9 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 26 16 6655234 395956131 = (6655234, 395956131) := by decide +kernel
private theorem w141ug011_10 : pluckerChunk 174 51 51 22 225 22 26 cML_w141ug011 rIL_w141ug011 690 16 0 6655234 395956131 = (6655234, 395956131) := by decide +kernel
theorem w141ug011 : pluckerUGFast 174 51 51 22 225 22 = (6655234, 395956131) := by
  apply pluckerUGFast_of_chunk cMF_w141ug011 root_w141ug011 cm_w141ug011 rl_w141ug011
  rw [show 51 + 225 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w141ug011_9]
  exact w141ug011_10

theorem w141stats007 : triStatsFast 153 49 49 22 = (83398, 7366394, 2628164) := by decide +kernel

private theorem w141rank007_0 : triRankChunk 113 49 49 22 70 84 0 = 451165 := by decide +kernel
private theorem w141rank007_1 : triRankChunk 113 49 49 22 70 14 451165 = 2701791 := by decide +kernel
private theorem w141rank007_2 : triRankChunk 113 49 49 22 14 0 2701791 = 2759611 := by decide +kernel
theorem w141rank007 : triRankFastB 113 153 49 49 22 = 2759611 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w141rank007_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w141rank007_1]
  exact w141rank007_2

private def cML_w141ug012 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_w141ug012 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w141ug012 : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem root_w141ug012 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem cm_w141ug012 : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_w141ug012 := by decide +kernel
private theorem rl_w141ug012 : buildRInf 30 644 200 1 = rIL_w141ug012 := by decide +kernel
private theorem w141ug012_0 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 225 0 0 = (193424, 6351820) := by decide +kernel
private theorem w141ug012_1 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 199 193424 6351820 = (1264131, 44531327) := by decide +kernel
private theorem w141ug012_2 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 173 1264131 44531327 = (2562338, 111564713) := by decide +kernel
private theorem w141ug012_3 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 147 2562338 111564713 = (3425174, 178409049) := by decide +kernel
private theorem w141ug012_4 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 121 3425174 178409049 = (3852816, 222439412) := by decide +kernel
private theorem w141ug012_5 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 95 3852816 222439412 = (3918563, 230745720) := by decide +kernel
private theorem w141ug012_6 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 69 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w141ug012_7 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 43 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w141ug012_8 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 26 17 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w141ug012_9 : pluckerChunk 153 49 49 22 202 30 25 cML_w141ug012 rIL_w141ug012 644 17 0 3918563 230745720 = (3918563, 230745720) := by decide +kernel
theorem w141ug012 : pluckerUGFast 153 49 49 22 202 30 = (3918563, 230745720) := by
  apply pluckerUGFast_of_chunk cMF_w141ug012 root_w141ug012 cm_w141ug012 rl_w141ug012
  rw [show 49 + 202 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug012_8]
  exact w141ug012_9


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_w141ug013 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem cMF_w141ug013 : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem root_w141ug013 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem cm_w141ug013 : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_w141ug013 := by decide +kernel
private theorem rl_w141ug013 : buildRInf 0 644 200 1 = rIL_w141ug013 := by decide +kernel
private theorem w141ug013_0 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 225 0 0 = (245294, 695050) := by decide +kernel
private theorem w141ug013_1 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 199 245294 695050 = (1645154, 8376366) := by decide +kernel
private theorem w141ug013_2 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 173 1645154 8376366 = (3578423, 35403687) := by decide +kernel
private theorem w141ug013_3 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 147 3578423 35403687 = (5162514, 89566024) := by decide +kernel
private theorem w141ug013_4 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 121 5162514 89566024 = (6315276, 158259558) := by decide +kernel
private theorem w141ug013_5 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 95 6315276 158259558 = (7032698, 219201124) := by decide +kernel
private theorem w141ug013_6 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 69 7032698 219201124 = (7331568, 251820039) := by decide +kernel
private theorem w141ug013_7 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 43 7331568 251820039 = (7365508, 256261020) := by decide +kernel
private theorem w141ug013_8 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 26 17 7365508 256261020 = (7365508, 256261020) := by decide +kernel
private theorem w141ug013_9 : pluckerChunk 153 49 49 22 202 0 25 cML_w141ug013 rIL_w141ug013 644 17 0 7365508 256261020 = (7365508, 256261020) := by decide +kernel
theorem w141ug013 : pluckerUGFast 153 49 49 22 202 0 = (7365508, 256261020) := by
  apply pluckerUGFast_of_chunk cMF_w141ug013 root_w141ug013 cm_w141ug013 rl_w141ug013
  rw [show 49 + 202 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug013_8]
  exact w141ug013_9

theorem w141stats008 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel

private theorem w141rank008_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem w141rank008_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
theorem w141rank008 : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w141rank008_0]
  exact w141rank008_1

private def cML_w141ug014 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w141ug014 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w141ug014 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w141ug014 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w141ug014 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w141ug014 := by decide +kernel
private theorem rl_w141ug014 : buildRInf 9 234 200 1 = rIL_w141ug014 := by decide +kernel
private theorem w141ug014_0 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 26 126 0 0 = (127722, 1513728) := by decide +kernel
private theorem w141ug014_1 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 26 100 127722 1513728 = (475810, 9150388) := by decide +kernel
private theorem w141ug014_2 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 26 74 475810 9150388 = (672188, 18335317) := by decide +kernel
private theorem w141ug014_3 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 26 48 672188 18335317 = (718197, 21521113) := by decide +kernel
private theorem w141ug014_4 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 26 22 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w141ug014_5 : pluckerChunk 94 29 29 12 123 9 15 cML_w141ug014 rIL_w141ug014 234 22 0 718197 21521113 = (718197, 21521113) := by decide +kernel
theorem w141ug014 : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := by
  apply pluckerUGFast_of_chunk cMF_w141ug014 root_w141ug014 cm_w141ug014 rl_w141ug014
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w141ug014_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug014_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug014_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug014_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug014_4]
  exact w141ug014_5

private def cML_w141ug015 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w141ug015 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_w141ug015 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w141ug015 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w141ug015 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w141ug015 := by decide +kernel
private theorem rl_w141ug015 : buildRInf 0 234 200 1 = rIL_w141ug015 := by decide +kernel
private theorem w141ug015_0 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem w141ug015_1 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem w141ug015_2 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem w141ug015_3 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem w141ug015_4 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem w141ug015_5 : pluckerChunk 94 29 29 12 123 0 15 cML_w141ug015 rIL_w141ug015 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
theorem w141ug015 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_w141ug015 root_w141ug015 cm_w141ug015 rl_w141ug015
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w141ug015_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug015_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug015_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug015_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug015_4]
  exact w141ug015_5

theorem w141stats009 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel

private theorem w141rank009_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
theorem w141rank009 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w141rank009_0

private def cML_w141ug016 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w141ug016 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w141ug016 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w141ug016 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w141ug016 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w141ug016 := by decide +kernel
private theorem rl_w141ug016 : buildRInf 1 117 200 1 = rIL_w141ug016 := by decide +kernel
private theorem w141ug016_0 : pluckerChunk 67 20 20 8 87 1 10 cML_w141ug016 rIL_w141ug016 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem w141ug016_1 : pluckerChunk 67 20 20 8 87 1 10 cML_w141ug016 rIL_w141ug016 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem w141ug016_2 : pluckerChunk 67 20 20 8 87 1 10 cML_w141ug016 rIL_w141ug016 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem w141ug016_3 : pluckerChunk 67 20 20 8 87 1 10 cML_w141ug016 rIL_w141ug016 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem w141ug016_4 : pluckerChunk 67 20 20 8 87 1 10 cML_w141ug016 rIL_w141ug016 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
theorem w141ug016 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_w141ug016 root_w141ug016 cm_w141ug016 rl_w141ug016
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug016_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug016_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug016_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug016_3]
  exact w141ug016_4

private def cML_w141ug017 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w141ug017 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w141ug017 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w141ug017 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w141ug017 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w141ug017 := by decide +kernel
private theorem rl_w141ug017 : buildRInf 0 117 200 1 = rIL_w141ug017 := by decide +kernel
private theorem w141ug017_0 : pluckerChunk 67 20 20 8 87 0 10 cML_w141ug017 rIL_w141ug017 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem w141ug017_1 : pluckerChunk 67 20 20 8 87 0 10 cML_w141ug017 rIL_w141ug017 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem w141ug017_2 : pluckerChunk 67 20 20 8 87 0 10 cML_w141ug017 rIL_w141ug017 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem w141ug017_3 : pluckerChunk 67 20 20 8 87 0 10 cML_w141ug017 rIL_w141ug017 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem w141ug017_4 : pluckerChunk 67 20 20 8 87 0 10 cML_w141ug017 rIL_w141ug017 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
theorem w141ug017 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_w141ug017 root_w141ug017 cm_w141ug017 rl_w141ug017
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug017_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug017_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug017_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug017_3]
  exact w141ug017_4

theorem w141stats010 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel

private theorem w141rank010_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
theorem w141rank010 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w141rank010_0

private def cML_w141ug018 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w141ug018 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w141ug018 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w141ug018 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w141ug018 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w141ug018 := by decide +kernel
private theorem rl_w141ug018 : buildRInf 1 88 200 1 = rIL_w141ug018 := by decide +kernel
private theorem w141ug018_0 : pluckerChunk 56 17 17 7 73 1 9 cML_w141ug018 rIL_w141ug018 88 26 64 0 0 = (58596, 286682) := by decide +kernel
private theorem w141ug018_1 : pluckerChunk 56 17 17 7 73 1 9 cML_w141ug018 rIL_w141ug018 88 26 38 58596 286682 = (118256, 1494686) := by decide +kernel
private theorem w141ug018_2 : pluckerChunk 56 17 17 7 73 1 9 cML_w141ug018 rIL_w141ug018 88 26 12 118256 1494686 = (126536, 1829400) := by decide +kernel
private theorem w141ug018_3 : pluckerChunk 56 17 17 7 73 1 9 cML_w141ug018 rIL_w141ug018 88 12 0 126536 1829400 = (126536, 1829400) := by decide +kernel
theorem w141ug018 : pluckerUGFast 56 17 17 7 73 1 = (126536, 1829400) := by
  apply pluckerUGFast_of_chunk cMF_w141ug018 root_w141ug018 cm_w141ug018 rl_w141ug018
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w141ug018_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w141ug018_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w141ug018_2]
  exact w141ug018_3

private def cML_w141ug019 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w141ug019 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w141ug019 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w141ug019 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w141ug019 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w141ug019 := by decide +kernel
private theorem rl_w141ug019 : buildRInf 0 88 200 1 = rIL_w141ug019 := by decide +kernel
private theorem w141ug019_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w141ug019 rIL_w141ug019 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w141ug019_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w141ug019 rIL_w141ug019 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w141ug019_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w141ug019 rIL_w141ug019 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w141ug019_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w141ug019 rIL_w141ug019 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
theorem w141ug019 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w141ug019 root_w141ug019 cm_w141ug019 rl_w141ug019
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w141ug019_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w141ug019_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w141ug019_2]
  exact w141ug019_3


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w141stats011 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel

private theorem w141rank011_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
theorem w141rank011 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w141rank011_0

private def cML_w141ug020 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w141ug020 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w141ug020 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w141ug020 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w141ug020 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w141ug020 := by decide +kernel
private theorem rl_w141ug020 : buildRInf 0 70 200 1 = rIL_w141ug020 := by decide +kernel
private theorem w141ug020_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w141ug020 rIL_w141ug020 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w141ug020_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w141ug020 rIL_w141ug020 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w141ug020_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w141ug020 rIL_w141ug020 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w141ug020_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w141ug020 rIL_w141ug020 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
theorem w141ug020 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w141ug020 root_w141ug020 cm_w141ug020 rl_w141ug020
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w141ug020_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w141ug020_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w141ug020_2]
  exact w141ug020_3

theorem w141stats012 : triStatsFast 166 48 48 20 = (87087, 8240785, 2675778) := by decide +kernel

private theorem w141rank012_0 : triRankChunk 121 48 48 20 70 97 0 = 335295 := by decide +kernel
private theorem w141rank012_1 : triRankChunk 121 48 48 20 70 27 335295 = 2719972 := by decide +kernel
private theorem w141rank012_2 : triRankChunk 121 48 48 20 27 0 2719972 = 3085463 := by decide +kernel
theorem w141rank012 : triRankFastB 121 166 48 48 20 = 3085463 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, w141rank012_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w141rank012_1]
  exact w141rank012_2

private def cML_w141ug021 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w141ug021 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem cMF_w141ug021 : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w141ug021 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w141ug021 : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w141ug021 := by decide +kernel
private theorem rl_w141ug021 : buildRInf 28 609 200 1 = rIL_w141ug021 := by decide +kernel
private theorem w141ug021_0 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 236 0 0 = (219359, 6764127) := by decide +kernel
private theorem w141ug021_1 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 210 219359 6764127 = (1436289, 47947243) := by decide +kernel
private theorem w141ug021_2 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 184 1436289 47947243 = (2892930, 121836943) := by decide +kernel
private theorem w141ug021_3 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 158 2892930 121836943 = (3937883, 201897469) := by decide +kernel
private theorem w141ug021_4 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 132 3937883 201897469 = (4571152, 266720955) := by decide +kernel
private theorem w141ug021_5 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 106 4571152 266720955 = (4799298, 295760919) := by decide +kernel
private theorem w141ug021_6 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 80 4799298 295760919 = (4806758, 296887564) := by decide +kernel
private theorem w141ug021_7 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 54 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w141ug021_8 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 28 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w141ug021_9 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 26 2 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w141ug021_10 : pluckerChunk 166 48 48 20 214 28 24 cML_w141ug021 rIL_w141ug021 609 2 0 4806758 296887564 = (4806758, 296887564) := by decide +kernel
theorem w141ug021 : pluckerUGFast 166 48 48 20 214 28 = (4806758, 296887564) := by
  apply pluckerUGFast_of_chunk cMF_w141ug021 root_w141ug021 cm_w141ug021 rl_w141ug021
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug021_9]
  exact w141ug021_10

private def cML_w141ug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w141ug022 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_w141ug022 : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w141ug022 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w141ug022 : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w141ug022 := by decide +kernel
private theorem rl_w141ug022 : buildRInf 20 609 200 1 = rIL_w141ug022 := by decide +kernel
private theorem w141ug022_0 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 236 0 0 = (233191, 5324815) := by decide +kernel
private theorem w141ug022_1 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 210 233191 5324815 = (1536491, 38971082) := by decide +kernel
private theorem w141ug022_2 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 184 1536491 38971082 = (3122340, 106491063) := by decide +kernel
private theorem w141ug022_3 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 158 3122340 106491063 = (4296513, 186900301) := by decide +kernel
private theorem w141ug022_4 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 132 4296513 186900301 = (5059002, 258791939) := by decide +kernel
private theorem w141ug022_5 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 106 5059002 258791939 = (5410432, 300833518) := by decide +kernel
private theorem w141ug022_6 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 80 5410432 300833518 = (5449812, 306454901) := by decide +kernel
private theorem w141ug022_7 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 54 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w141ug022_8 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 28 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w141ug022_9 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 26 2 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w141ug022_10 : pluckerChunk 166 48 48 20 214 20 24 cML_w141ug022 rIL_w141ug022 609 2 0 5449812 306454901 = (5449812, 306454901) := by decide +kernel
theorem w141ug022 : pluckerUGFast 166 48 48 20 214 20 = (5449812, 306454901) := by
  apply pluckerUGFast_of_chunk cMF_w141ug022 root_w141ug022 cm_w141ug022 rl_w141ug022
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug022_9]
  exact w141ug022_10

theorem w141stats013 : triStatsFast 151 43 43 18 = (64467, 5538975, 1774866) := by decide +kernel

private theorem w141rank013_0 : triRankChunk 110 43 43 18 70 82 0 = 303583 := by decide +kernel
private theorem w141rank013_1 : triRankChunk 110 43 43 18 70 12 303583 = 2044716 := by decide +kernel
private theorem w141rank013_2 : triRankChunk 110 43 43 18 12 0 2044716 = 2081753 := by decide +kernel
theorem w141rank013 : triRankFastB 110 151 43 43 18 = 2081753 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, w141rank013_0]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, w141rank013_1]
  exact w141rank013_2

private def cML_w141ug023 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491, 493]
private def rIL_w141ug023 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_w141ug023 : cFastB 43 43 18 194 43 43 = 494 := by decide +kernel
private theorem root_w141ug023 : Nat.sqrt 494 = 22 := by decide +kernel
private theorem cm_w141ug023 : buildCMid 43 43 18 194 (nmin (151 + 1) 43) 0 = cML_w141ug023 := by decide +kernel
private theorem rl_w141ug023 : buildRInf 25 494 200 1 = rIL_w141ug023 := by decide +kernel
private theorem w141ug023_0 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 211 0 0 = (198611, 5528970) := by decide +kernel
private theorem w141ug023_1 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 185 198611 5528970 = (1208409, 37870994) := by decide +kernel
private theorem w141ug023_2 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 159 1208409 37870994 = (2211593, 90027267) := by decide +kernel
private theorem w141ug023_3 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 133 2211593 90027267 = (2880833, 142086872) := by decide +kernel
private theorem w141ug023_4 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 107 2880833 142086872 = (3216145, 176686043) := by decide +kernel
private theorem w141ug023_5 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 81 3216145 176686043 = (3267570, 183166113) := by decide +kernel
private theorem w141ug023_6 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 55 3267570 183166113 = (3267570, 183166113) := by decide +kernel
private theorem w141ug023_7 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 29 3267570 183166113 = (3267570, 183166113) := by decide +kernel
private theorem w141ug023_8 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 26 3 3267570 183166113 = (3267570, 183166113) := by decide +kernel
private theorem w141ug023_9 : pluckerChunk 151 43 43 18 194 25 22 cML_w141ug023 rIL_w141ug023 494 3 0 3267570 183166113 = (3267570, 183166113) := by decide +kernel
theorem w141ug023 : pluckerUGFast 151 43 43 18 194 25 = (3267570, 183166113) := by
  apply pluckerUGFast_of_chunk cMF_w141ug023 root_w141ug023 cm_w141ug023 rl_w141ug023
  rw [show 43 + 194 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_0]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_1]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_2]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_3]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_4]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_5]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_6]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_7]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug023_8]
  exact w141ug023_9

private def cML_w141ug024 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491, 493]
private def rIL_w141ug024 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479]
private theorem cMF_w141ug024 : cFastB 43 43 18 194 43 43 = 494 := by decide +kernel
private theorem root_w141ug024 : Nat.sqrt 494 = 22 := by decide +kernel
private theorem cm_w141ug024 : buildCMid 43 43 18 194 (nmin (151 + 1) 43) 0 = cML_w141ug024 := by decide +kernel
private theorem rl_w141ug024 : buildRInf 18 494 200 1 = rIL_w141ug024 := by decide +kernel
private theorem w141ug024_0 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 211 0 0 = (210714, 4390602) := by decide +kernel
private theorem w141ug024_1 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 185 210714 4390602 = (1291230, 31379198) := by decide +kernel
private theorem w141ug024_2 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 159 1291230 31379198 = (2386168, 80507355) := by decide +kernel
private theorem w141ug024_3 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 133 2386168 80507355 = (3147162, 134310052) := by decide +kernel
private theorem w141ug024_4 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 107 3147162 134310052 = (3574212, 175422201) := by decide +kernel
private theorem w141ug024_5 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 81 3574212 175422201 = (3684793, 188700888) := by decide +kernel
private theorem w141ug024_6 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 55 3684793 188700888 = (3685007, 188732067) := by decide +kernel
private theorem w141ug024_7 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 29 3685007 188732067 = (3685007, 188732067) := by decide +kernel
private theorem w141ug024_8 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 26 3 3685007 188732067 = (3685007, 188732067) := by decide +kernel
private theorem w141ug024_9 : pluckerChunk 151 43 43 18 194 18 22 cML_w141ug024 rIL_w141ug024 494 3 0 3685007 188732067 = (3685007, 188732067) := by decide +kernel
theorem w141ug024 : pluckerUGFast 151 43 43 18 194 18 = (3685007, 188732067) := by
  apply pluckerUGFast_of_chunk cMF_w141ug024 root_w141ug024 cm_w141ug024 rl_w141ug024
  rw [show 43 + 194 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_0]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_1]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_2]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_3]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_4]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_5]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_6]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_7]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug024_8]
  exact w141ug024_9

theorem w141stats014 : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel

private theorem w141rank014_0 : triRankChunk 115 47 47 17 70 88 0 = 348615 := by decide +kernel
private theorem w141rank014_1 : triRankChunk 115 47 47 17 70 18 348615 = 2415267 := by decide +kernel
private theorem w141rank014_2 : triRankChunk 115 47 47 17 18 0 2415267 = 2531832 := by decide +kernel
theorem w141rank014 : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, w141rank014_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w141rank014_1]
  exact w141rank014_2


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug025 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w141ug025 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532]
private theorem cMF_w141ug025 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_w141ug025 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w141ug025 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_w141ug025 := by decide +kernel
private theorem rl_w141ug025 : buildRInf 21 558 200 1 = rIL_w141ug025 := by decide +kernel
private theorem w141ug025_0 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 225 0 0 = (215901, 5146266) := by decide +kernel
private theorem w141ug025_1 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 199 215901 5146266 = (1367795, 36527288) := by decide +kernel
private theorem w141ug025_2 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 173 1367795 36527288 = (2662517, 94773983) := by decide +kernel
private theorem w141ug025_3 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 147 2662517 94773983 = (3580031, 159804338) := by decide +kernel
private theorem w141ug025_4 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 121 3580031 159804338 = (4120337, 212003537) := by decide +kernel
private theorem w141ug025_5 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 95 4120337 212003537 = (4293435, 233006355) := by decide +kernel
private theorem w141ug025_6 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 69 4293435 233006355 = (4296077, 233391507) := by decide +kernel
private theorem w141ug025_7 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 43 4296077 233391507 = (4296077, 233391507) := by decide +kernel
private theorem w141ug025_8 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 26 17 4296077 233391507 = (4296077, 233391507) := by decide +kernel
private theorem w141ug025_9 : pluckerChunk 157 47 47 17 204 21 23 cML_w141ug025 rIL_w141ug025 558 17 0 4296077 233391507 = (4296077, 233391507) := by decide +kernel
theorem w141ug025 : pluckerUGFast 157 47 47 17 204 21 = (4296077, 233391507) := by
  apply pluckerUGFast_of_chunk cMF_w141ug025 root_w141ug025 cm_w141ug025 rl_w141ug025
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug025_8]
  exact w141ug025_9

private def cML_w141ug026 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w141ug026 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w141ug026 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_w141ug026 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w141ug026 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_w141ug026 := by decide +kernel
private theorem rl_w141ug026 : buildRInf 17 558 200 1 = rIL_w141ug026 := by decide +kernel
private theorem w141ug026_0 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 225 0 0 = (222817, 4419694) := by decide +kernel
private theorem w141ug026_1 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 199 222817 4419694 = (1416603, 32129302) := by decide +kernel
private theorem w141ug026_2 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 173 1416603 32129302 = (2773321, 87358163) := by decide +kernel
private theorem w141ug026_3 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 147 2773321 87358163 = (3752897, 152592332) := by decide +kernel
private theorem w141ug026_4 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 121 3752897 152592332 = (4355265, 208222569) := by decide +kernel
private theorem w141ug026_5 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 95 4355265 208222569 = (4584521, 235129091) := by decide +kernel
private theorem w141ug026_6 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 69 4584521 235129091 = (4595042, 236609472) := by decide +kernel
private theorem w141ug026_7 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 43 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem w141ug026_8 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 26 17 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem w141ug026_9 : pluckerChunk 157 47 47 17 204 17 23 cML_w141ug026 rIL_w141ug026 558 17 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
theorem w141ug026 : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk cMF_w141ug026 root_w141ug026 cm_w141ug026 rl_w141ug026
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug026_8]
  exact w141ug026_9

theorem w141stats015 : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel

private theorem w141rank015_0 : triRankChunk 106 43 43 16 70 76 0 = 321613 := by decide +kernel
private theorem w141rank015_1 : triRankChunk 106 43 43 16 70 6 321613 = 1835874 := by decide +kernel
private theorem w141rank015_2 : triRankChunk 106 43 43 16 6 0 1835874 = 1841600 := by decide +kernel
theorem w141rank015 : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, w141rank015_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w141rank015_1]
  exact w141rank015_2

private def cML_w141ug027 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w141ug027 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469]
private theorem cMF_w141ug027 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w141ug027 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w141ug027 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w141ug027 := by decide +kernel
private theorem rl_w141ug027 : buildRInf 14 476 200 1 = rIL_w141ug027 := by decide +kernel
private theorem w141ug027_0 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 205 0 0 = (207256, 3489604) := by decide +kernel
private theorem w141ug027_1 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 179 207256 3489604 = (1242391, 25305537) := by decide +kernel
private theorem w141ug027_2 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 153 1242391 25305537 = (2273770, 67353952) := by decide +kernel
private theorem w141ug027_3 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 127 2273770 67353952 = (2983388, 114606430) := by decide +kernel
private theorem w141ug027_4 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 101 2983388 114606430 = (3371230, 150331750) := by decide +kernel
private theorem w141ug027_5 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 75 3371230 150331750 = (3461215, 160743546) := by decide +kernel
private theorem w141ug027_6 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 49 3461215 160743546 = (3461264, 160750495) := by decide +kernel
private theorem w141ug027_7 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 26 23 3461264 160750495 = (3461264, 160750495) := by decide +kernel
private theorem w141ug027_8 : pluckerChunk 145 43 43 16 188 14 21 cML_w141ug027 rIL_w141ug027 476 23 0 3461264 160750495 = (3461264, 160750495) := by decide +kernel
theorem w141ug027 : pluckerUGFast 145 43 43 16 188 14 = (3461264, 160750495) := by
  apply pluckerUGFast_of_chunk cMF_w141ug027 root_w141ug027 cm_w141ug027 rl_w141ug027
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug027_7]
  exact w141ug027_8

private def cML_w141ug028 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w141ug028 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem cMF_w141ug028 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w141ug028 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w141ug028 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w141ug028 := by decide +kernel
private theorem rl_w141ug028 : buildRInf 16 476 200 1 = rIL_w141ug028 := by decide +kernel
private theorem w141ug028_0 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 205 0 0 = (203798, 3839058) := by decide +kernel
private theorem w141ug028_1 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 179 203798 3839058 = (1218751, 27318284) := by decide +kernel
private theorem w141ug028_2 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 153 1218751 27318284 = (2222065, 70506598) := by decide +kernel
private theorem w141ug028_3 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 127 2222065 70506598 = (2903603, 117439952) := by decide +kernel
private theorem w141ug028_4 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 101 2903603 117439952 = (3263365, 151385936) := by decide +kernel
private theorem w141ug028_5 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 75 3263365 151385936 = (3334071, 159702663) := by decide +kernel
private theorem w141ug028_6 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 49 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w141ug028_7 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 26 23 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w141ug028_8 : pluckerChunk 145 43 43 16 188 16 21 cML_w141ug028 rIL_w141ug028 476 23 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
theorem w141ug028 : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk cMF_w141ug028 root_w141ug028 cm_w141ug028 rl_w141ug028
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug028_7]
  exact w141ug028_8

theorem w141stats016 : triStatsFast 209 62 62 23 = (171840, 20533840, 6717580) := by decide +kernel

private theorem w141rank016_0 : triRankChunk 153 62 62 23 70 140 0 = 414557 := by decide +kernel
private theorem w141rank016_1 : triRankChunk 153 62 62 23 70 70 414557 = 3758761 := by decide +kernel
private theorem w141rank016_2 : triRankChunk 153 62 62 23 70 0 3758761 = 7702041 := by decide +kernel
theorem w141rank016 : triRankFastB 153 209 62 62 23 = 7702041 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 70 + 140 by decide, triRankChunk_add, Nat.zero_add, w141rank016_0]
  rw [show 140 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, w141rank016_1]
  exact w141rank016_2

private def cML_w141ug029 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_w141ug029 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w141ug029 : cFastB 62 62 23 271 62 62 = 960 := by decide +kernel
private theorem root_w141ug029 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_w141ug029 : buildCMid 62 62 23 271 (nmin (209 + 1) 62) 0 = cML_w141ug029 := by decide +kernel
private theorem rl_w141ug029 : buildRInf 42 960 200 1 = rIL_w141ug029 := by decide +kernel
private theorem w141ug029_0 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 307 0 0 = (269500, 12082160) := by decide +kernel
private theorem w141ug029_1 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 281 269500 12082160 = (1834048, 86308707) := by decide +kernel
private theorem w141ug029_2 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 255 1834048 86308707 = (4784217, 249269262) := by decide +kernel
private theorem w141ug029_3 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 229 4784217 249269262 = (7276395, 446497852) := by decide +kernel
private theorem w141ug029_4 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 203 7276395 446497852 = (9119613, 640282898) := by decide +kernel
private theorem w141ug029_5 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 177 9119613 640282898 = (10313871, 796878480) := by decide +kernel
private theorem w141ug029_6 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 151 10313871 796878480 = (10862333, 883018231) := by decide +kernel
private theorem w141ug029_7 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 125 10862333 883018231 = (10930818, 895472571) := by decide +kernel
private theorem w141ug029_8 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 99 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem w141ug029_9 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 73 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem w141ug029_10 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 47 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem w141ug029_11 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 26 21 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem w141ug029_12 : pluckerChunk 209 62 62 23 271 42 30 cML_w141ug029 rIL_w141ug029 960 21 0 10930818 895472571 = (10930818, 895472571) := by decide +kernel
theorem w141ug029 : pluckerUGFast 209 62 62 23 271 42 = (10930818, 895472571) := by
  apply pluckerUGFast_of_chunk cMF_w141ug029 root_w141ug029 cm_w141ug029 rl_w141ug029
  rw [show 62 + 271 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug029_11]
  exact w141ug029_12

private def cML_w141ug030 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_w141ug030 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_w141ug030 : cFastB 62 62 23 271 62 62 = 960 := by decide +kernel
private theorem root_w141ug030 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_w141ug030 : buildCMid 62 62 23 271 (nmin (209 + 1) 62) 0 = cML_w141ug030 := by decide +kernel
private theorem rl_w141ug030 : buildRInf 23 960 200 1 = rIL_w141ug030 := by decide +kernel
private theorem w141ug030_0 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 307 0 0 = (302351, 7809668) := by decide +kernel
private theorem w141ug030_1 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 281 302351 7809668 = (2076108, 58235143) := by decide +kernel
private theorem w141ug030_2 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 255 2076108 58235143 = (5479986, 180882340) := by decide +kernel
private theorem w141ug030_3 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 229 5479986 180882340 = (8456180, 358617872) := by decide +kernel
private theorem w141ug030_4 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 203 8456180 358617872 = (10783414, 558078692) := by decide +kernel
private theorem w141ug030_5 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 177 10783414 558078692 = (12461688, 745518880) := by decide +kernel
private theorem w141ug030_6 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 151 12461688 745518880 = (13491002, 887192510) := by decide +kernel
private theorem w141ug030_7 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 125 13491002 887192510 = (13885997, 951732189) := by decide +kernel
private theorem w141ug030_8 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 99 13885997 951732189 = (13911361, 956505056) := by decide +kernel
private theorem w141ug030_9 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 73 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem w141ug030_10 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 47 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem w141ug030_11 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 26 21 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem w141ug030_12 : pluckerChunk 209 62 62 23 271 23 30 cML_w141ug030 rIL_w141ug030 960 21 0 13911361 956505056 = (13911361, 956505056) := by decide +kernel
theorem w141ug030 : pluckerUGFast 209 62 62 23 271 23 = (13911361, 956505056) := by
  apply pluckerUGFast_of_chunk cMF_w141ug030 root_w141ug030 cm_w141ug030 rl_w141ug030
  rw [show 62 + 271 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug030_11]
  exact w141ug030_12

theorem w141stats017 : triStatsFast 153 46 46 17 = (70740, 6197625, 2046381) := by decide +kernel

private theorem w141rank017_0 : triRankChunk 112 46 46 17 70 84 0 = 347574 := by decide +kernel
private theorem w141rank017_1 : triRankChunk 112 46 46 17 70 14 347574 = 2263243 := by decide +kernel
private theorem w141rank017_2 : triRankChunk 112 46 46 17 14 0 2263243 = 2320503 := by decide +kernel
theorem w141rank017 : triRankFastB 112 153 46 46 17 = 2320503 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w141rank017_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w141rank017_1]
  exact w141rank017_2

private def cML_w141ug031 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w141ug031 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem cMF_w141ug031 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w141ug031 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w141ug031 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w141ug031 := by decide +kernel
private theorem rl_w141ug031 : buildRInf 12 540 200 1 = rIL_w141ug031 := by decide +kernel
private theorem w141ug031_0 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 219 0 0 = (224546, 3331222) := by decide +kernel
private theorem w141ug031_1 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 193 224546 3331222 = (1418992, 25180331) := by decide +kernel
private theorem w141ug031_2 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 167 1418992 25180331 = (2754145, 72673211) := by decide +kernel
private theorem w141ug031_3 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 141 2754145 72673211 = (3725089, 132252575) := by decide +kernel
private theorem w141ug031_4 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 115 3725089 132252575 = (4330993, 185009747) := by decide +kernel
private theorem w141ug031_5 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 89 4330993 185009747 = (4575020, 212337388) := by decide +kernel
private theorem w141ug031_6 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 63 4575020 212337388 = (4591516, 214559210) := by decide +kernel
private theorem w141ug031_7 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 37 4591516 214559210 = (4591516, 214559210) := by decide +kernel
private theorem w141ug031_8 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 26 11 4591516 214559210 = (4591516, 214559210) := by decide +kernel
private theorem w141ug031_9 : pluckerChunk 153 46 46 17 199 12 23 cML_w141ug031 rIL_w141ug031 540 11 0 4591516 214559210 = (4591516, 214559210) := by decide +kernel
theorem w141ug031 : pluckerUGFast 153 46 46 17 199 12 = (4591516, 214559210) := by
  apply pluckerUGFast_of_chunk cMF_w141ug031 root_w141ug031 cm_w141ug031 rl_w141ug031
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w141ug031_8]
  exact w141ug031_9


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug032 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w141ug032 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w141ug032 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w141ug032 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w141ug032 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w141ug032 := by decide +kernel
private theorem rl_w141ug032 : buildRInf 17 540 200 1 = rIL_w141ug032 := by decide +kernel
private theorem w141ug032_0 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 219 0 0 = (215901, 4282662) := by decide +kernel
private theorem w141ug032_1 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 193 215901 4282662 = (1357930, 30979326) := by decide +kernel
private theorem w141ug032_2 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 167 1357930 30979326 = (2610085, 82951309) := by decide +kernel
private theorem w141ug032_3 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 141 2610085 82951309 = (3497231, 142723203) := by decide +kernel
private theorem w141ug032_4 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 115 3497231 142723203 = (4019337, 191315409) := by decide +kernel
private theorem w141ug032_5 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 89 4019337 191315409 = (4186402, 210971566) := by decide +kernel
private theorem w141ug032_6 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 63 4186402 210971566 = (4189212, 211369626) := by decide +kernel
private theorem w141ug032_7 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 37 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w141ug032_8 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 26 11 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w141ug032_9 : pluckerChunk 153 46 46 17 199 17 23 cML_w141ug032 rIL_w141ug032 540 11 0 4189212 211369626 = (4189212, 211369626) := by decide +kernel
theorem w141ug032 : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := by
  apply pluckerUGFast_of_chunk cMF_w141ug032 root_w141ug032 cm_w141ug032 rl_w141ug032
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w141ug032_8]
  exact w141ug032_9

theorem w141stats018 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := by decide +kernel

private theorem w141rank018_0 : triRankChunk 96 39 39 14 70 62 0 = 300814 := by decide +kernel
private theorem w141rank018_1 : triRankChunk 96 39 39 14 62 0 300814 = 1239500 := by decide +kernel
theorem w141rank018 : triRankFastB 96 131 39 39 14 = 1239500 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, w141rank018_0]
  exact w141rank018_1

private def cML_w141ug033 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_w141ug033 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378]
private theorem cMF_w141ug033 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_w141ug033 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_w141ug033 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_w141ug033 := by decide +kernel
private theorem rl_w141ug033 : buildRInf 7 390 200 1 = rIL_w141ug033 := by decide +kernel
private theorem w141ug033_0 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 183 0 0 = (195153, 1920036) := by decide +kernel
private theorem w141ug033_1 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 157 195153 1920036 = (1062397, 14907014) := by decide +kernel
private theorem w141ug033_2 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 131 1062397 14907014 = (1838991, 42348573) := by decide +kernel
private theorem w141ug033_3 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 105 1838991 42348573 = (2352127, 73655238) := by decide +kernel
private theorem w141ug033_4 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 79 2352127 73655238 = (2601704, 95138554) := by decide +kernel
private theorem w141ug033_5 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 53 2601704 95138554 = (2637916, 99058745) := by decide +kernel
private theorem w141ug033_6 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 27 2637916 99058745 = (2637916, 99058745) := by decide +kernel
private theorem w141ug033_7 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 26 1 2637916 99058745 = (2637916, 99058745) := by decide +kernel
private theorem w141ug033_8 : pluckerChunk 131 39 39 14 170 7 19 cML_w141ug033 rIL_w141ug033 390 1 0 2637916 99058745 = (2637916, 99058745) := by decide +kernel
theorem w141ug033 : pluckerUGFast 131 39 39 14 170 7 = (2637916, 99058745) := by
  apply pluckerUGFast_of_chunk cMF_w141ug033 root_w141ug033 cm_w141ug033 rl_w141ug033
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w141ug033_7]
  exact w141ug033_8

private def cML_w141ug034 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_w141ug034 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_w141ug034 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_w141ug034 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_w141ug034 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_w141ug034 := by decide +kernel
private theorem rl_w141ug034 : buildRInf 14 390 200 1 = rIL_w141ug034 := by decide +kernel
private theorem w141ug034_0 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 183 0 0 = (183050, 3082610) := by decide +kernel
private theorem w141ug034_1 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 157 183050 3082610 = (983419, 21126682) := by decide +kernel
private theorem w141ug034_2 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 131 983419 21126682 = (1667791, 51572019) := by decide +kernel
private theorem w141ug034_3 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 105 1667791 51572019 = (2088523, 81090560) := by decide +kernel
private theorem w141ug034_4 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 79 2088523 81090560 = (2247400, 96152734) := by decide +kernel
private theorem w141ug034_5 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 53 2247400 96152734 = (2253118, 96823426) := by decide +kernel
private theorem w141ug034_6 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 27 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem w141ug034_7 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 26 1 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem w141ug034_8 : pluckerChunk 131 39 39 14 170 14 19 cML_w141ug034 rIL_w141ug034 390 1 0 2253118 96823426 = (2253118, 96823426) := by decide +kernel
theorem w141ug034 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := by
  apply pluckerUGFast_of_chunk cMF_w141ug034 root_w141ug034 cm_w141ug034 rl_w141ug034
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w141ug034_7]
  exact w141ug034_8

theorem w141stats019 : triStatsFast 113 33 33 12 = (27885, 1797796, 576407) := by decide +kernel

private theorem w141rank019_0 : triRankChunk 83 33 33 12 70 44 0 = 259749 := by decide +kernel
private theorem w141rank019_1 : triRankChunk 83 33 33 12 44 0 259749 = 686318 := by decide +kernel
theorem w141rank019 : triRankFastB 83 113 33 33 12 = 686318 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w141rank019_0]
  exact w141rank019_1

private def cML_w141ug035 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w141ug035 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279]
private theorem cMF_w141ug035 : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w141ug035 : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w141ug035 : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w141ug035 := by decide +kernel
private theorem rl_w141ug035 : buildRInf 5 286 200 1 = rIL_w141ug035 := by decide +kernel
private theorem w141ug035_0 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 153 0 0 = (167489, 1313570) := by decide +kernel
private theorem w141ug035_1 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 127 167489 1313570 = (751756, 10118653) := by decide +kernel
private theorem w141ug035_2 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 101 751756 10118653 = (1187880, 26689428) := by decide +kernel
private theorem w141ug035_3 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 75 1187880 26689428 = (1430668, 42061655) := by decide +kernel
private theorem w141ug035_4 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 49 1430668 42061655 = (1491701, 47321421) := by decide +kernel
private theorem w141ug035_5 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 26 23 1491701 47321421 = (1491814, 47333724) := by decide +kernel
private theorem w141ug035_6 : pluckerChunk 113 33 33 12 146 5 16 cML_w141ug035 rIL_w141ug035 286 23 0 1491814 47333724 = (1491814, 47333724) := by decide +kernel
theorem w141ug035 : pluckerUGFast 113 33 33 12 146 5 = (1491814, 47333724) := by
  apply pluckerUGFast_of_chunk cMF_w141ug035 root_w141ug035 cm_w141ug035 rl_w141ug035
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug035_5]
  exact w141ug035_6

private def cML_w141ug036 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w141ug036 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w141ug036 : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w141ug036 : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w141ug036 : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w141ug036 := by decide +kernel
private theorem rl_w141ug036 : buildRInf 12 286 200 1 = rIL_w141ug036 := by decide +kernel
private theorem w141ug036_0 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 153 0 0 = (155386, 2306702) := by decide +kernel
private theorem w141ug036_1 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 127 155386 2306702 = (681409, 14500720) := by decide +kernel
private theorem w141ug036_2 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 101 681409 14500720 = (1047697, 31864937) := by decide +kernel
private theorem w141ug036_3 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 75 1047697 31864937 = (1220654, 44399443) := by decide +kernel
private theorem w141ug036_4 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 49 1220654 44399443 = (1239074, 46131740) := by decide +kernel
private theorem w141ug036_5 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 26 23 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w141ug036_6 : pluckerChunk 113 33 33 12 146 12 16 cML_w141ug036 rIL_w141ug036 286 23 0 1239074 46131740 = (1239074, 46131740) := by decide +kernel
theorem w141ug036 : pluckerUGFast 113 33 33 12 146 12 = (1239074, 46131740) := by
  apply pluckerUGFast_of_chunk cMF_w141ug036 root_w141ug036 cm_w141ug036 rl_w141ug036
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug036_5]
  exact w141ug036_6

theorem w141stats020 : triStatsFast 100 30 30 11 = (20640, 1181380, 387684) := by decide +kernel

private theorem w141rank020_0 : triRankChunk 73 30 30 11 70 31 0 = 242400 := by decide +kernel
private theorem w141rank020_1 : triRankChunk 73 30 30 11 31 0 242400 = 441740 := by decide +kernel
theorem w141rank020 : triRankFastB 73 100 30 30 11 = 441740 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w141rank020_0]
  exact w141rank020_1

private def cML_w141ug037 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_w141ug037 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238]
private theorem cMF_w141ug037 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem root_w141ug037 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem cm_w141ug037 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_w141ug037 := by decide +kernel
private theorem rl_w141ug037 : buildRInf 3 240 200 1 = rIL_w141ug037 := by decide +kernel
private theorem w141ug037_0 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 134 0 0 = (148204, 867957) := by decide +kernel
private theorem w141ug037_1 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 108 148204 867957 = (587978, 6994578) := by decide +kernel
private theorem w141ug037_2 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 82 587978 6994578 = (885002, 18060308) := by decide +kernel
private theorem w141ug037_3 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 56 885002 18060308 = (1019931, 26411445) := by decide +kernel
private theorem w141ug037_4 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 30 1019931 26411445 = (1033617, 27542255) := by decide +kernel
private theorem w141ug037_5 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 26 4 1033617 27542255 = (1033617, 27542255) := by decide +kernel
private theorem w141ug037_6 : pluckerChunk 100 30 30 11 130 3 15 cML_w141ug037 rIL_w141ug037 240 4 0 1033617 27542255 = (1033617, 27542255) := by decide +kernel
theorem w141ug037 : pluckerUGFast 100 30 30 11 130 3 = (1033617, 27542255) := by
  apply pluckerUGFast_of_chunk cMF_w141ug037 root_w141ug037 cm_w141ug037 rl_w141ug037
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w141ug037_5]
  exact w141ug037_6

private def cML_w141ug038 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_w141ug038 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem cMF_w141ug038 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem root_w141ug038 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem cm_w141ug038 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_w141ug038 := by decide +kernel
private theorem rl_w141ug038 : buildRInf 11 240 200 1 = rIL_w141ug038 := by decide +kernel
private theorem w141ug038_0 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 134 0 0 = (134395, 1862775) := by decide +kernel
private theorem w141ug038_1 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 108 134395 1862775 = (512412, 10856101) := by decide +kernel
private theorem w141ug038_2 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 82 512412 10856101 = (737884, 21826671) := by decide +kernel
private theorem w141ug038_3 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 56 737884 21826671 = (804275, 26610637) := by decide +kernel
private theorem w141ug038_4 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 30 804275 26610637 = (804463, 26628508) := by decide +kernel
private theorem w141ug038_5 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 26 4 804463 26628508 = (804463, 26628508) := by decide +kernel
private theorem w141ug038_6 : pluckerChunk 100 30 30 11 130 11 15 cML_w141ug038 rIL_w141ug038 240 4 0 804463 26628508 = (804463, 26628508) := by decide +kernel
theorem w141ug038 : pluckerUGFast 100 30 30 11 130 11 = (804463, 26628508) := by
  apply pluckerUGFast_of_chunk cMF_w141ug038 root_w141ug038 cm_w141ug038 rl_w141ug038
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w141ug038_5]
  exact w141ug038_6


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w141stats021 : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := by decide +kernel

private theorem w141rank021_0 : triRankChunk 69 28 28 10 70 25 0 = 226161 := by decide +kernel
private theorem w141rank021_1 : triRankChunk 69 28 28 10 25 0 226161 = 345726 := by decide +kernel
theorem w141rank021 : triRankFastB 69 94 28 28 10 = 345726 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w141rank021_0]
  exact w141rank021_1

private def cML_w141ug039 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w141ug039 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_w141ug039 : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w141ug039 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w141ug039 : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w141ug039 := by decide +kernel
private theorem rl_w141ug039 : buildRInf 2 209 200 1 = rIL_w141ug039 := by decide +kernel
private theorem w141ug039_0 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 26 124 0 0 = (138747, 677740) := by decide +kernel
private theorem w141ug039_1 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 26 98 138747 677740 = (500078, 5622310) := by decide +kernel
private theorem w141ug039_2 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 26 72 500078 5622310 = (730347, 14211540) := by decide +kernel
private theorem w141ug039_3 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 26 46 730347 14211540 = (820298, 19730660) := by decide +kernel
private theorem w141ug039_4 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 26 20 820298 19730660 = (824631, 20083842) := by decide +kernel
private theorem w141ug039_5 : pluckerChunk 94 28 28 10 122 2 14 cML_w141ug039 rIL_w141ug039 209 20 0 824631 20083842 = (824631, 20083842) := by decide +kernel
theorem w141ug039 : pluckerUGFast 94 28 28 10 122 2 = (824631, 20083842) := by
  apply pluckerUGFast_of_chunk cMF_w141ug039 root_w141ug039 cm_w141ug039 rl_w141ug039
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w141ug039_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w141ug039_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w141ug039_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w141ug039_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w141ug039_4]
  exact w141ug039_5

private def cML_w141ug040 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w141ug040 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem cMF_w141ug040 : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w141ug040 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w141ug040 : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w141ug040 := by decide +kernel
private theorem rl_w141ug040 : buildRInf 10 209 200 1 = rIL_w141ug040 := by decide +kernel
private theorem w141ug040_0 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 26 124 0 0 = (125007, 1612048) := by decide +kernel
private theorem w141ug040_1 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 26 98 125007 1612048 = (428619, 8923815) := by decide +kernel
private theorem w141ug040_2 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 26 72 428619 8923815 = (593550, 17032071) := by decide +kernel
private theorem w141ug040_3 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 26 46 593550 17032071 = (626829, 19401732) := by decide +kernel
private theorem w141ug040_4 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 26 20 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w141ug040_5 : pluckerChunk 94 28 28 10 122 10 14 cML_w141ug040 rIL_w141ug040 209 20 0 626829 19401732 = (626829, 19401732) := by decide +kernel
theorem w141ug040 : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := by
  apply pluckerUGFast_of_chunk cMF_w141ug040 root_w141ug040 cm_w141ug040 rl_w141ug040
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w141ug040_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w141ug040_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w141ug040_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w141ug040_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w141ug040_4]
  exact w141ug040_5

theorem w141stats022 : triStatsFast 90 27 27 10 = (15345, 790449, 259523) := by decide +kernel

private theorem w141rank022_0 : triRankChunk 66 27 27 10 70 21 0 = 219845 := by decide +kernel
private theorem w141rank022_1 : triRankChunk 66 27 27 10 21 0 219845 = 299086 := by decide +kernel
theorem w141rank022 : triRankFastB 66 90 27 27 10 = 299086 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w141rank022_0]
  exact w141rank022_1

private def cML_w141ug041 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w141ug041 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_w141ug041 : cFastB 27 27 10 117 27 27 = 198 := by decide +kernel
private theorem root_w141ug041 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w141ug041 : buildCMid 27 27 10 117 (nmin (90 + 1) 27) 0 = cML_w141ug041 := by decide +kernel
private theorem rl_w141ug041 : buildRInf 2 198 200 1 = rIL_w141ug041 := by decide +kernel
private theorem w141ug041_0 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 26 118 0 0 = (131883, 644448) := by decide +kernel
private theorem w141ug041_1 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 26 92 131883 644448 = (454082, 5229558) := by decide +kernel
private theorem w141ug041_2 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 26 66 454082 5229558 = (649108, 12665285) := by decide +kernel
private theorem w141ug041_3 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 26 40 649108 12665285 = (713017, 16596198) := by decide +kernel
private theorem w141ug041_4 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 26 14 713017 16596198 = (714063, 16681716) := by decide +kernel
private theorem w141ug041_5 : pluckerChunk 90 27 27 10 117 2 14 cML_w141ug041 rIL_w141ug041 198 14 0 714063 16681716 = (714063, 16681716) := by decide +kernel
theorem w141ug041 : pluckerUGFast 90 27 27 10 117 2 = (714063, 16681716) := by
  apply pluckerUGFast_of_chunk cMF_w141ug041 root_w141ug041 cm_w141ug041 rl_w141ug041
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w141ug041_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w141ug041_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w141ug041_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w141ug041_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w141ug041_4]
  exact w141ug041_5

private def cML_w141ug042 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w141ug042 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem cMF_w141ug042 : cFastB 27 27 10 117 27 27 = 198 := by decide +kernel
private theorem root_w141ug042 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w141ug042 : buildCMid 27 27 10 117 (nmin (90 + 1) 27) 0 = cML_w141ug042 := by decide +kernel
private theorem rl_w141ug042 : buildRInf 10 198 200 1 = rIL_w141ug042 := by decide +kernel
private theorem w141ug042_0 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 26 118 0 0 = (118143, 1523796) := by decide +kernel
private theorem w141ug042_1 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 26 92 118143 1523796 = (385030, 8116202) := by decide +kernel
private theorem w141ug042_2 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 26 66 385030 8116202 = (518930, 14773931) := by decide +kernel
private theorem w141ug042_3 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 26 40 518930 14773931 = (537285, 16075441) := by decide +kernel
private theorem w141ug042_4 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 26 14 537285 16075441 = (537285, 16075441) := by decide +kernel
private theorem w141ug042_5 : pluckerChunk 90 27 27 10 117 10 14 cML_w141ug042 rIL_w141ug042 198 14 0 537285 16075441 = (537285, 16075441) := by decide +kernel
theorem w141ug042 : pluckerUGFast 90 27 27 10 117 10 = (537285, 16075441) := by
  apply pluckerUGFast_of_chunk cMF_w141ug042 root_w141ug042 cm_w141ug042 rl_w141ug042
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w141ug042_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w141ug042_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w141ug042_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w141ug042_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w141ug042_4]
  exact w141ug042_5

theorem w141stats023 : triStatsFast 163 47 47 20 = (82614, 7673792, 2491272) := by decide +kernel

private theorem w141rank023_0 : triRankChunk 119 47 47 20 70 94 0 = 333714 := by decide +kernel
private theorem w141rank023_1 : triRankChunk 119 47 47 20 70 24 333714 = 2622609 := by decide +kernel
private theorem w141rank023_2 : triRankChunk 119 47 47 20 24 0 2622609 = 2886194 := by decide +kernel
theorem w141rank023 : triRankFastB 119 163 47 47 20 = 2886194 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 70 + 94 by decide, triRankChunk_add, Nat.zero_add, w141rank023_0]
  rw [show 94 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w141rank023_1]
  exact w141rank023_2

private def cML_w141ug043 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_w141ug043 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_w141ug043 : cFastB 47 47 20 210 47 47 = 588 := by decide +kernel
private theorem root_w141ug043 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_w141ug043 : buildCMid 47 47 20 210 (nmin (163 + 1) 47) 0 = cML_w141ug043 := by decide +kernel
private theorem rl_w141ug043 : buildRInf 27 588 200 1 = rIL_w141ug043 := by decide +kernel
private theorem w141ug043_0 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 231 0 0 = (215901, 6441672) := by decide +kernel
private theorem w141ug043_1 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 205 215901 6441672 = (1401618, 45571130) := by decide +kernel
private theorem w141ug043_2 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 179 1401618 45571130 = (2772264, 114845682) := by decide +kernel
private theorem w141ug043_3 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 153 2772264 114845682 = (3745418, 189212156) := by decide +kernel
private theorem w141ug043_4 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 127 3745418 189212156 = (4321084, 248000886) := by decide +kernel
private theorem w141ug043_5 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 101 4321084 248000886 = (4509262, 271858311) := by decide +kernel
private theorem w141ug043_6 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 75 4509262 271858311 = (4512534, 272352440) := by decide +kernel
private theorem w141ug043_7 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 49 4512534 272352440 = (4512534, 272352440) := by decide +kernel
private theorem w141ug043_8 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 26 23 4512534 272352440 = (4512534, 272352440) := by decide +kernel
private theorem w141ug043_9 : pluckerChunk 163 47 47 20 210 27 24 cML_w141ug043 rIL_w141ug043 588 23 0 4512534 272352440 = (4512534, 272352440) := by decide +kernel
theorem w141ug043 : pluckerUGFast 163 47 47 20 210 27 = (4512534, 272352440) := by
  apply pluckerUGFast_of_chunk cMF_w141ug043 root_w141ug043 cm_w141ug043 rl_w141ug043
  rw [show 47 + 210 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_0]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_1]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_2]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_3]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_4]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_5]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_6]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_7]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug043_8]
  exact w141ug043_9

private def cML_w141ug044 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_w141ug044 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560]
private theorem cMF_w141ug044 : cFastB 47 47 20 210 47 47 = 588 := by decide +kernel
private theorem root_w141ug044 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_w141ug044 : buildCMid 47 47 20 210 (nmin (163 + 1) 47) 0 = cML_w141ug044 := by decide +kernel
private theorem rl_w141ug044 : buildRInf 20 588 200 1 = rIL_w141ug044 := by decide +kernel
private theorem w141ug044_0 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 231 0 0 = (228004, 5206480) := by decide +kernel
private theorem w141ug044_1 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 205 228004 5206480 = (1488782, 37951182) := by decide +kernel
private theorem w141ug044_2 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 179 1488782 37951182 = (2968623, 102191626) := by decide +kernel
private theorem w141ug044_3 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 153 2968623 102191626 = (4050977, 177202016) := by decide +kernel
private theorem w141ug044_4 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 127 4050977 177202016 = (4735843, 242313062) := by decide +kernel
private theorem w141ug044_5 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 101 4735843 242313062 = (5025006, 277075656) := by decide +kernel
private theorem w141ug044_6 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 75 5025006 277075656 = (5046496, 280153373) := by decide +kernel
private theorem w141ug044_7 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 49 5046496 280153373 = (5046496, 280153373) := by decide +kernel
private theorem w141ug044_8 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 26 23 5046496 280153373 = (5046496, 280153373) := by decide +kernel
private theorem w141ug044_9 : pluckerChunk 163 47 47 20 210 20 24 cML_w141ug044 rIL_w141ug044 588 23 0 5046496 280153373 = (5046496, 280153373) := by decide +kernel
theorem w141ug044 : pluckerUGFast 163 47 47 20 210 20 = (5046496, 280153373) := by
  apply pluckerUGFast_of_chunk cMF_w141ug044 root_w141ug044 cm_w141ug044 rl_w141ug044
  rw [show 47 + 210 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_0]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_1]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_2]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_3]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_4]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_5]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_6]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_7]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug044_8]
  exact w141ug044_9

theorem w141stats024 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141rank024_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w141rank024_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
theorem w141rank024 : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w141rank024_0]
  exact w141rank024_1

private def cML_w141ug045 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w141ug045 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_w141ug045 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w141ug045 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w141ug045 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w141ug045 := by decide +kernel
private theorem rl_w141ug045 : buildRInf 6 312 200 1 = rIL_w141ug045 := by decide +kernel
private theorem w141ug045_0 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 166 0 0 = (181321, 1602971) := by decide +kernel
private theorem w141ug045_1 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 140 181321 1602971 = (862478, 12181279) := by decide +kernel
private theorem w141ug045_2 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 114 862478 12181279 = (1404863, 32761173) := by decide +kernel
private theorem w141ug045_3 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 88 1404863 32761173 = (1736337, 53810149) := by decide +kernel
private theorem w141ug045_4 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 62 1736337 53810149 = (1859174, 64585823) := by decide +kernel
private theorem w141ug045_5 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 36 1859174 64585823 = (1863983, 65110368) := by decide +kernel
private theorem w141ug045_6 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 26 10 1863983 65110368 = (1863983, 65110368) := by decide +kernel
private theorem w141ug045_7 : pluckerChunk 122 35 35 12 157 6 17 cML_w141ug045 rIL_w141ug045 312 10 0 1863983 65110368 = (1863983, 65110368) := by decide +kernel
theorem w141ug045 : pluckerUGFast 122 35 35 12 157 6 = (1863983, 65110368) := by
  apply pluckerUGFast_of_chunk cMF_w141ug045 root_w141ug045 cm_w141ug045 rl_w141ug045
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug045_6]
  exact w141ug045_7

private def cML_w141ug046 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w141ug046 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w141ug046 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w141ug046 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w141ug046 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w141ug046 := by decide +kernel
private theorem rl_w141ug046 : buildRInf 12 312 200 1 = rIL_w141ug046 := by decide +kernel
private theorem w141ug046_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w141ug046_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w141ug046_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w141ug046_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w141ug046_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w141ug046_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w141ug046_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w141ug046_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w141ug046 rIL_w141ug046 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
theorem w141ug046 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w141ug046 root_w141ug046 cm_w141ug046 rl_w141ug046
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug046_6]
  exact w141ug046_7

theorem w141stats025 : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel

private theorem w141rank025_0 : triRankChunk 92 37 37 13 70 57 0 = 276460 := by decide +kernel
private theorem w141rank025_1 : triRankChunk 92 37 37 13 57 0 276460 = 1026161 := by decide +kernel
theorem w141rank025 : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w141rank025_0]
  exact w141rank025_1

private def cML_w141ug047 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w141ug047 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348]
private theorem cMF_w141ug047 : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w141ug047 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w141ug047 : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w141ug047 := by decide +kernel
private theorem rl_w141ug047 : buildRInf 16 350 200 1 = rIL_w141ug047 := by decide +kernel
private theorem w141ug047_0 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 174 0 0 = (170947, 3221007) := by decide +kernel
private theorem w141ug047_1 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 148 170947 3221007 = (856206, 20692737) := by decide +kernel
private theorem w141ug047_2 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 122 856206 20692737 = (1397292, 46902908) := by decide +kernel
private theorem w141ug047_3 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 96 1397292 46902908 = (1701778, 69426851) := by decide +kernel
private theorem w141ug047_4 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 70 1701778 69426851 = (1779659, 77013993) := by decide +kernel
private theorem w141ug047_5 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 44 1779659 77013993 = (1779692, 77018059) := by decide +kernel
private theorem w141ug047_6 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 26 18 1779692 77018059 = (1779692, 77018059) := by decide +kernel
private theorem w141ug047_7 : pluckerChunk 126 37 37 13 163 16 18 cML_w141ug047 rIL_w141ug047 350 18 0 1779692 77018059 = (1779692, 77018059) := by decide +kernel
theorem w141ug047 : pluckerUGFast 126 37 37 13 163 16 = (1779692, 77018059) := by
  apply pluckerUGFast_of_chunk cMF_w141ug047 root_w141ug047 cm_w141ug047 rl_w141ug047
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug047_6]
  exact w141ug047_7

private def cML_w141ug048 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w141ug048 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w141ug048 : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w141ug048 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w141ug048 : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w141ug048 := by decide +kernel
private theorem rl_w141ug048 : buildRInf 13 350 200 1 = rIL_w141ug048 := by decide +kernel
private theorem w141ug048_0 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 174 0 0 = (176134, 2790192) := by decide +kernel
private theorem w141ug048_1 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 148 176134 2790192 = (886936, 18701168) := by decide +kernel
private theorem w141ug048_2 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 122 886936 18701168 = (1457532, 44496483) := by decide +kernel
private theorem w141ug048_3 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 96 1457532 44496483 = (1791528, 68140090) := by decide +kernel
private theorem w141ug048_4 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 70 1791528 68140090 = (1894139, 77862825) := by decide +kernel
private theorem w141ug048_5 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 44 1894139 77862825 = (1894960, 77959797) := by decide +kernel
private theorem w141ug048_6 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 26 18 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w141ug048_7 : pluckerChunk 126 37 37 13 163 13 18 cML_w141ug048 rIL_w141ug048 350 18 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
theorem w141ug048 : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk cMF_w141ug048 root_w141ug048 cm_w141ug048 rl_w141ug048
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug048_6]
  exact w141ug048_7

theorem w141stats026 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel

private theorem w141rank026_0 : triRankChunk 69 30 30 13 70 25 0 = 274715 := by decide +kernel
private theorem w141rank026_1 : triRankChunk 69 30 30 13 25 0 274715 = 406399 := by decide +kernel
theorem w141rank026 : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w141rank026_0]
  exact w141rank026_1

private def cML_w141ug049 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w141ug049 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242]
private theorem cMF_w141ug049 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_w141ug049 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w141ug049 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_w141ug049 := by decide +kernel
private theorem rl_w141ug049 : buildRInf 4 252 200 1 = rIL_w141ug049 := by decide +kernel
private theorem w141ug049_0 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 26 128 0 0 = (136367, 934023) := by decide +kernel
private theorem w141ug049_1 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 26 102 136367 934023 = (551568, 7133065) := by decide +kernel
private theorem w141ug049_2 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 26 76 551568 7133065 = (814844, 17258557) := by decide +kernel
private theorem w141ug049_3 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 26 50 814844 17258557 = (909839, 23174510) := by decide +kernel
private theorem w141ug049_4 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 26 24 909839 23174510 = (912899, 23427511) := by decide +kernel
private theorem w141ug049_5 : pluckerChunk 94 30 30 13 124 4 15 cML_w141ug049 rIL_w141ug049 252 24 0 912899 23427511 = (912899, 23427511) := by decide +kernel
theorem w141ug049 : pluckerUGFast 94 30 30 13 124 4 = (912899, 23427511) := by
  apply pluckerUGFast_of_chunk cMF_w141ug049 root_w141ug049 cm_w141ug049 rl_w141ug049
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w141ug049_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w141ug049_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug049_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug049_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug049_4]
  exact w141ug049_5

private def cML_w141ug050 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w141ug050 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_w141ug050 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_w141ug050 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w141ug050 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_w141ug050 := by decide +kernel
private theorem rl_w141ug050 : buildRInf 2 252 200 1 = rIL_w141ug050 := by decide +kernel
private theorem w141ug050_0 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 26 128 0 0 = (139825, 677935) := by decide +kernel
private theorem w141ug050_1 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 26 102 139825 677935 = (574409, 5903535) := by decide +kernel
private theorem w141ug050_2 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 26 76 574409 5903535 = (863862, 15884991) := by decide +kernel
private theorem w141ug050_3 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 26 50 863862 15884991 = (983934, 22931882) := by decide +kernel
private theorem w141ug050_4 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 26 24 983934 22931882 = (992458, 23604354) := by decide +kernel
private theorem w141ug050_5 : pluckerChunk 94 30 30 13 124 2 15 cML_w141ug050 rIL_w141ug050 252 24 0 992458 23604354 = (992458, 23604354) := by decide +kernel
theorem w141ug050 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := by
  apply pluckerUGFast_of_chunk cMF_w141ug050 root_w141ug050 cm_w141ug050 rl_w141ug050
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w141ug050_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w141ug050_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug050_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug050_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug050_4]
  exact w141ug050_5

theorem w141stats027 : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel

private theorem w141rank027_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w141rank027_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
theorem w141rank027 : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w141rank027_0]
  exact w141rank027_1


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug051 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w141ug051 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_w141ug051 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w141ug051 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w141ug051 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w141ug051 := by decide +kernel
private theorem rl_w141ug051 : buildRInf 1 176 200 1 = rIL_w141ug051 := by decide +kernel
private theorem w141ug051_0 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 26 106 0 0 = (119884, 465446) := by decide +kernel
private theorem w141ug051_1 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 26 80 119884 465446 = (376515, 3984735) := by decide +kernel
private theorem w141ug051_2 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 26 54 376515 3984735 = (518917, 9323497) := by decide +kernel
private theorem w141ug051_3 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 26 28 518917 9323497 = (550978, 11226592) := by decide +kernel
private theorem w141ug051_4 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 26 2 550978 11226592 = (550978, 11226592) := by decide +kernel
private theorem w141ug051_5 : pluckerChunk 82 25 25 10 107 1 13 cML_w141ug051 rIL_w141ug051 176 2 0 550978 11226592 = (550978, 11226592) := by decide +kernel
theorem w141ug051 : pluckerUGFast 82 25 25 10 107 1 = (550978, 11226592) := by
  apply pluckerUGFast_of_chunk cMF_w141ug051 root_w141ug051 cm_w141ug051 rl_w141ug051
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug051_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug051_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug051_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug051_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug051_4]
  exact w141ug051_5

private def cML_w141ug052 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w141ug052 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w141ug052 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w141ug052 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w141ug052 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w141ug052 := by decide +kernel
private theorem rl_w141ug052 : buildRInf 2 176 200 1 = rIL_w141ug052 := by decide +kernel
private theorem w141ug052_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w141ug052_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w141ug052_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w141ug052_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w141ug052_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w141ug052_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w141ug052 rIL_w141ug052 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
theorem w141ug052 : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w141ug052 root_w141ug052 cm_w141ug052 rl_w141ug052
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug052_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug052_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug052_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug052_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug052_4]
  exact w141ug052_5

theorem w141stats028 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel

private theorem w141rank028_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w141rank028_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
theorem w141rank028 : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w141rank028_0]
  exact w141rank028_1

private def cML_w141ug053 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug053 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w141ug053 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w141ug053 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug053 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w141ug053 := by decide +kernel
private theorem rl_w141ug053 : buildRInf 1 140 200 1 = rIL_w141ug053 := by decide +kernel
private theorem w141ug053_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w141ug053 rIL_w141ug053 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w141ug053_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w141ug053 rIL_w141ug053 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w141ug053_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w141ug053 rIL_w141ug053 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w141ug053_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w141ug053 rIL_w141ug053 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w141ug053_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w141ug053 rIL_w141ug053 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
theorem w141ug053 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w141ug053 root_w141ug053 cm_w141ug053 rl_w141ug053
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w141ug053_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w141ug053_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w141ug053_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w141ug053_3]
  exact w141ug053_4

private def cML_w141ug054 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w141ug054 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238]
private theorem cMF_w141ug054 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_w141ug054 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w141ug054 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_w141ug054 := by decide +kernel
private theorem rl_w141ug054 : buildRInf 3 252 200 1 = rIL_w141ug054 := by decide +kernel
private theorem w141ug054_0 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 26 128 0 0 = (138096, 807708) := by decide +kernel
private theorem w141ug054_1 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 26 102 138096 807708 = (562749, 6545120) := by decide +kernel
private theorem w141ug054_2 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 26 76 562749 6545120 = (838401, 16628076) := by decide +kernel
private theorem w141ug054_3 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 26 50 838401 16628076 = (945156, 23096656) := by decide +kernel
private theorem w141ug054_4 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 26 24 945156 23096656 = (950404, 23520786) := by decide +kernel
private theorem w141ug054_5 : pluckerChunk 94 30 30 13 124 3 15 cML_w141ug054 rIL_w141ug054 252 24 0 950404 23520786 = (950404, 23520786) := by decide +kernel
theorem w141ug054 : pluckerUGFast 94 30 30 13 124 3 = (950404, 23520786) := by
  apply pluckerUGFast_of_chunk cMF_w141ug054 root_w141ug054 cm_w141ug054 rl_w141ug054
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w141ug054_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w141ug054_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug054_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug054_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug054_4]
  exact w141ug054_5

theorem w141stats029 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel

private theorem w141rank029_0 : triRankChunk 73 31 31 13 70 30 0 = 281637 := by decide +kernel
private theorem w141rank029_1 : triRankChunk 73 31 31 13 30 0 281637 = 483574 := by decide +kernel
theorem w141rank029 : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w141rank029_0]
  exact w141rank029_1

private def cML_w141ug055 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug055 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w141ug055 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w141ug055 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug055 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w141ug055 := by decide +kernel
private theorem rl_w141ug055 : buildRInf 14 266 200 1 = rIL_w141ug055 := by decide +kernel
private theorem w141ug055_0 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 135 0 0 = (127722, 2152338) := by decide +kernel
private theorem w141ug055_1 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 109 127722 2152338 = (517318, 12292831) := by decide +kernel
private theorem w141ug055_2 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 83 517318 12292831 = (742790, 23693896) := by decide +kernel
private theorem w141ug055_3 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 57 742790 23693896 = (796576, 27634034) := by decide +kernel
private theorem w141ug055_4 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 31 796576 27634034 = (796576, 27634034) := by decide +kernel
private theorem w141ug055_5 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 26 5 796576 27634034 = (796576, 27634034) := by decide +kernel
private theorem w141ug055_6 : pluckerChunk 99 31 31 13 130 14 16 cML_w141ug055 rIL_w141ug055 266 5 0 796576 27634034 = (796576, 27634034) := by decide +kernel
theorem w141ug055 : pluckerUGFast 99 31 31 13 130 14 = (796576, 27634034) := by
  apply pluckerUGFast_of_chunk cMF_w141ug055 root_w141ug055 cm_w141ug055 rl_w141ug055
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w141ug055_5]
  exact w141ug055_6

private def cML_w141ug056 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug056 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w141ug056 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w141ug056 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug056 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w141ug056 := by decide +kernel
private theorem rl_w141ug056 : buildRInf 2 266 200 1 = rIL_w141ug056 := by decide +kernel
private theorem w141ug056_0 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 135 0 0 = (148470, 719550) := by decide +kernel
private theorem w141ug056_1 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 109 148470 719550 = (637119, 6383042) := by decide +kernel
private theorem w141ug056_2 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 83 637119 6383042 = (981048, 17933812) := by decide +kernel
private theorem w141ug056_3 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 57 981048 17933812 = (1145321, 27509263) := by decide +kernel
private theorem w141ug056_4 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 31 1145321 27509263 = (1167354, 29254706) := by decide +kernel
private theorem w141ug056_5 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 26 5 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem w141ug056_6 : pluckerChunk 99 31 31 13 130 2 16 cML_w141ug056 rIL_w141ug056 266 5 0 1167354 29254706 = (1167354, 29254706) := by decide +kernel
theorem w141ug056 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := by
  apply pluckerUGFast_of_chunk cMF_w141ug056 root_w141ug056 cm_w141ug056 rl_w141ug056
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w141ug056_5]
  exact w141ug056_6

theorem w141stats030 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := by decide +kernel

private theorem w141rank030_0 : triRankChunk 75 32 32 14 70 33 0 = 291514 := by decide +kernel
private theorem w141rank030_1 : triRankChunk 75 32 32 14 33 0 291514 = 545544 := by decide +kernel
theorem w141rank030 : triRankFastB 75 102 32 32 14 = 545544 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w141rank030_0]
  exact w141rank030_1

private def cML_w141ug057 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w141ug057 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_w141ug057 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w141ug057 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w141ug057 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w141ug057 := by decide +kernel
private theorem rl_w141ug057 : buildRInf 11 285 200 1 = rIL_w141ug057 := by decide +kernel
private theorem w141ug057_0 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 140 0 0 = (138096, 1912476) := by decide +kernel
private theorem w141ug057_1 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 114 138096 1912476 = (596222, 12113621) := by decide +kernel
private theorem w141ug057_2 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 88 596222 12113621 = (887877, 25679121) := by decide +kernel
private theorem w141ug057_3 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 62 887877 25679121 = (988657, 32783608) := by decide +kernel
private theorem w141ug057_4 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 36 988657 32783608 = (990397, 32944149) := by decide +kernel
private theorem w141ug057_5 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 26 10 990397 32944149 = (990397, 32944149) := by decide +kernel
private theorem w141ug057_6 : pluckerChunk 102 32 32 14 134 11 16 cML_w141ug057 rIL_w141ug057 285 10 0 990397 32944149 = (990397, 32944149) := by decide +kernel
theorem w141ug057 : pluckerUGFast 102 32 32 14 134 11 = (990397, 32944149) := by
  apply pluckerUGFast_of_chunk cMF_w141ug057 root_w141ug057 cm_w141ug057 rl_w141ug057
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug057_5]
  exact w141ug057_6


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug058 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w141ug058 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w141ug058 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w141ug058 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w141ug058 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w141ug058 := by decide +kernel
private theorem rl_w141ug058 : buildRInf 2 285 200 1 = rIL_w141ug058 := by decide +kernel
private theorem w141ug058_0 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 140 0 0 = (153657, 744519) := by decide +kernel
private theorem w141ug058_1 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 114 153657 744519 = (693254, 6712067) := by decide +kernel
private theorem w141ug058_2 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 88 693254 6712067 = (1089365, 19558351) := by decide +kernel
private theorem w141ug058_3 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 62 1089365 19558351 = (1292922, 31233049) := by decide +kernel
private theorem w141ug058_4 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 36 1292922 31233049 = (1330661, 34213394) := by decide +kernel
private theorem w141ug058_5 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 26 10 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem w141ug058_6 : pluckerChunk 102 32 32 14 134 2 16 cML_w141ug058 rIL_w141ug058 285 10 0 1330661 34213394 = (1330661, 34213394) := by decide +kernel
theorem w141ug058 : pluckerUGFast 102 32 32 14 134 2 = (1330661, 34213394) := by
  apply pluckerUGFast_of_chunk cMF_w141ug058 root_w141ug058 cm_w141ug058 rl_w141ug058
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug058_5]
  exact w141ug058_6

theorem w141stats031 : triStatsFast 105 32 32 13 = (25200, 1517670, 512190) := by decide +kernel

private theorem w141rank031_0 : triRankChunk 77 32 32 13 70 36 0 = 274705 := by decide +kernel
private theorem w141rank031_1 : triRankChunk 77 32 32 13 36 0 274705 = 570035 := by decide +kernel
theorem w141rank031 : triRankFastB 77 105 32 32 13 = 570035 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w141rank031_0]
  exact w141rank031_1

private def cML_w141ug059 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug059 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_w141ug059 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem root_w141ug059 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug059 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_w141ug059 := by decide +kernel
private theorem rl_w141ug059 : buildRInf 10 280 200 1 = rIL_w141ug059 := by decide +kernel
private theorem w141ug059_0 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 143 0 0 = (145012, 1863000) := by decide +kernel
private theorem w141ug059_1 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 117 145012 1863000 = (624101, 12064218) := by decide +kernel
private theorem w141ug059_2 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 91 624101 12064218 = (940105, 26463902) := by decide +kernel
private theorem w141ug059_3 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 65 940105 26463902 = (1067239, 35371571) := by decide +kernel
private theorem w141ug059_4 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 39 1067239 35371571 = (1073137, 35909982) := by decide +kernel
private theorem w141ug059_5 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 26 13 1073137 35909982 = (1073137, 35909982) := by decide +kernel
private theorem w141ug059_6 : pluckerChunk 105 32 32 13 137 10 16 cML_w141ug059 rIL_w141ug059 280 13 0 1073137 35909982 = (1073137, 35909982) := by decide +kernel
theorem w141ug059 : pluckerUGFast 105 32 32 13 137 10 = (1073137, 35909982) := by
  apply pluckerUGFast_of_chunk cMF_w141ug059 root_w141ug059 cm_w141ug059 rl_w141ug059
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w141ug059_5]
  exact w141ug059_6

private def cML_w141ug060 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug060 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w141ug060 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem root_w141ug060 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug060 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_w141ug060 := by decide +kernel
private theorem rl_w141ug060 : buildRInf 2 280 200 1 = rIL_w141ug060 := by decide +kernel
private theorem w141ug060_0 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 143 0 0 = (158844, 769488) := by decide +kernel
private theorem w141ug060_1 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 117 158844 769488 = (710151, 6944836) := by decide +kernel
private theorem w141ug060_2 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 91 710151 6944836 = (1119741, 20336664) := by decide +kernel
private theorem w141ug060_3 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 65 1119741 20336664 = (1340117, 33070528) := by decide +kernel
private theorem w141ug060_4 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 39 1340117 33070528 = (1389478, 37019036) := by decide +kernel
private theorem w141ug060_5 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 26 13 1389478 37019036 = (1389495, 37020785) := by decide +kernel
private theorem w141ug060_6 : pluckerChunk 105 32 32 13 137 2 16 cML_w141ug060 rIL_w141ug060 280 13 0 1389495 37020785 = (1389495, 37020785) := by decide +kernel
theorem w141ug060 : pluckerUGFast 105 32 32 13 137 2 = (1389495, 37020785) := by
  apply pluckerUGFast_of_chunk cMF_w141ug060 root_w141ug060 cm_w141ug060 rl_w141ug060
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w141ug060_5]
  exact w141ug060_6

theorem w141stats032 : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel

private theorem w141rank032_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w141rank032_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
theorem w141rank032 : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w141rank032_0]
  exact w141rank032_1

private def cML_w141ug061 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug061 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_w141ug061 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w141ug061 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug061 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w141ug061 := by decide +kernel
private theorem rl_w141ug061 : buildRInf 2 150 200 1 = rIL_w141ug061 := by decide +kernel
private theorem w141ug061_0 : pluckerChunk 75 23 23 9 98 2 12 cML_w141ug061 rIL_w141ug061 150 26 95 0 0 = (103110, 518550) := by decide +kernel
private theorem w141ug061_1 : pluckerChunk 75 23 23 9 98 2 12 cML_w141ug061 rIL_w141ug061 150 26 69 103110 518550 = (283526, 3618501) := by decide +kernel
private theorem w141ug061_2 : pluckerChunk 75 23 23 9 98 2 12 cML_w141ug061 rIL_w141ug061 150 26 43 283526 3618501 = (363878, 6926871) := by decide +kernel
private theorem w141ug061_3 : pluckerChunk 75 23 23 9 98 2 12 cML_w141ug061 rIL_w141ug061 150 26 17 363878 6926871 = (370174, 7311187) := by decide +kernel
private theorem w141ug061_4 : pluckerChunk 75 23 23 9 98 2 12 cML_w141ug061 rIL_w141ug061 150 17 0 370174 7311187 = (370174, 7311187) := by decide +kernel
theorem w141ug061 : pluckerUGFast 75 23 23 9 98 2 = (370174, 7311187) := by
  apply pluckerUGFast_of_chunk cMF_w141ug061 root_w141ug061 cm_w141ug061 rl_w141ug061
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug061_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug061_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug061_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug061_3]
  exact w141ug061_4

private def cML_w141ug062 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug062 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w141ug062 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w141ug062 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug062 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w141ug062 := by decide +kernel
private theorem rl_w141ug062 : buildRInf 1 150 200 1 = rIL_w141ug062 := by decide +kernel
private theorem w141ug062_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w141ug062 rIL_w141ug062 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w141ug062_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w141ug062 rIL_w141ug062 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w141ug062_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w141ug062 rIL_w141ug062 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w141ug062_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w141ug062 rIL_w141ug062 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w141ug062_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w141ug062 rIL_w141ug062 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
theorem w141ug062 : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w141ug062 root_w141ug062 cm_w141ug062 rl_w141ug062
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug062_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug062_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug062_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug062_3]
  exact w141ug062_4

theorem w141stats033 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := by decide +kernel

private theorem w141rank033_0 : triRankChunk 46 19 19 7 64 0 0 = 76935 := by decide +kernel
theorem w141rank033 : triRankFastB 46 63 19 19 7 = 76935 := by
  apply triRankFastB_of_chunk
  exact w141rank033_0

private def cML_w141ug063 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w141ug063 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_w141ug063 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w141ug063 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w141ug063 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w141ug063 := by decide +kernel
private theorem rl_w141ug063 : buildRInf 1 104 200 1 = rIL_w141ug063 := by decide +kernel
private theorem w141ug063_0 : pluckerChunk 63 19 19 7 82 1 10 cML_w141ug063 rIL_w141ug063 104 26 75 0 0 = (73691, 335166) := by decide +kernel
private theorem w141ug063_1 : pluckerChunk 63 19 19 7 82 1 10 cML_w141ug063 rIL_w141ug063 104 26 49 73691 335166 = (165790, 2069410) := by decide +kernel
private theorem w141ug063_2 : pluckerChunk 63 19 19 7 82 1 10 cML_w141ug063 rIL_w141ug063 104 26 23 165790 2069410 = (190088, 3064403) := by decide +kernel
private theorem w141ug063_3 : pluckerChunk 63 19 19 7 82 1 10 cML_w141ug063 rIL_w141ug063 104 23 0 190088 3064403 = (190095, 3064835) := by decide +kernel
theorem w141ug063 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := by
  apply pluckerUGFast_of_chunk cMF_w141ug063 root_w141ug063 cm_w141ug063 rl_w141ug063
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug063_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug063_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug063_2]
  exact w141ug063_3

theorem w141stats034 : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141rank034_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem w141rank034_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
theorem w141rank034 : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w141rank034_0]
  exact w141rank034_1

private def cML_w141ug064 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug064 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w141ug064 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w141ug064 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug064 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w141ug064 := by decide +kernel
private theorem rl_w141ug064 : buildRInf 22 280 200 1 = rIL_w141ug064 := by decide +kernel
private theorem w141ug064_0 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem w141ug064_1 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem w141ug064_2 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem w141ug064_3 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem w141ug064_4 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem w141ug064_5 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w141ug064_6 : pluckerChunk 111 32 32 13 143 22 16 cML_w141ug064 rIL_w141ug064 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
theorem w141ug064 : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_w141ug064 root_w141ug064 cm_w141ug064 rl_w141ug064
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w141ug064_5]
  exact w141ug064_6

private def cML_w141ug065 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug065 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w141ug065 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w141ug065 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug065 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w141ug065 := by decide +kernel
private theorem rl_w141ug065 : buildRInf 2 280 200 1 = rIL_w141ug065 := by decide +kernel
private theorem w141ug065_0 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 149 0 0 = (169218, 819426) := by decide +kernel
private theorem w141ug065_1 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 123 169218 819426 = (762441, 7473190) := by decide +kernel
private theorem w141ug065_2 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 97 762441 7473190 = (1215711, 22338678) := by decide +kernel
private theorem w141ug065_3 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 71 1215711 22338678 = (1479767, 37681486) := by decide +kernel
private theorem w141ug065_4 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 45 1479767 37681486 = (1561853, 44360080) := by decide +kernel
private theorem w141ug065_5 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 26 19 1561853 44360080 = (1563201, 44497651) := by decide +kernel
private theorem w141ug065_6 : pluckerChunk 111 32 32 13 143 2 16 cML_w141ug065 rIL_w141ug065 280 19 0 1563201 44497651 = (1563201, 44497651) := by decide +kernel
theorem w141ug065 : pluckerUGFast 111 32 32 13 143 2 = (1563201, 44497651) := by
  apply pluckerUGFast_of_chunk cMF_w141ug065 root_w141ug065 cm_w141ug065 rl_w141ug065
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w141ug065_5]
  exact w141ug065_6

theorem w141stats035 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel

private theorem w141rank035_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w141rank035_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
theorem w141rank035 : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w141rank035_0]
  exact w141rank035_1

private def cML_w141ug066 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w141ug066 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w141ug066 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w141ug066 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w141ug066 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w141ug066 := by decide +kernel
private theorem rl_w141ug066 : buildRInf 2 130 200 1 = rIL_w141ug066 := by decide +kernel
private theorem w141ug066_0 : pluckerChunk 71 21 21 9 92 2 11 cML_w141ug066 rIL_w141ug066 130 26 87 0 0 = (92665, 483840) := by decide +kernel
private theorem w141ug066_1 : pluckerChunk 71 21 21 9 92 2 11 cML_w141ug066 rIL_w141ug066 130 26 61 92665 483840 = (232634, 3115351) := by decide +kernel
private theorem w141ug066_2 : pluckerChunk 71 21 21 9 92 2 11 cML_w141ug066 rIL_w141ug066 130 26 35 232634 3115351 = (285520, 5357962) := by decide +kernel
private theorem w141ug066_3 : pluckerChunk 71 21 21 9 92 2 11 cML_w141ug066 rIL_w141ug066 130 26 9 285520 5357962 = (287075, 5454020) := by decide +kernel
private theorem w141ug066_4 : pluckerChunk 71 21 21 9 92 2 11 cML_w141ug066 rIL_w141ug066 130 9 0 287075 5454020 = (287075, 5454020) := by decide +kernel
theorem w141ug066 : pluckerUGFast 71 21 21 9 92 2 = (287075, 5454020) := by
  apply pluckerUGFast_of_chunk cMF_w141ug066 root_w141ug066 cm_w141ug066 rl_w141ug066
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug066_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug066_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug066_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug066_3]
  exact w141ug066_4

private def cML_w141ug067 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w141ug067 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w141ug067 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w141ug067 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w141ug067 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w141ug067 := by decide +kernel
private theorem rl_w141ug067 : buildRInf 1 130 200 1 = rIL_w141ug067 := by decide +kernel
private theorem w141ug067_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w141ug067 rIL_w141ug067 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w141ug067_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w141ug067 rIL_w141ug067 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w141ug067_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w141ug067 rIL_w141ug067 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w141ug067_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w141ug067 rIL_w141ug067 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w141ug067_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w141ug067 rIL_w141ug067 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
theorem w141ug067 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w141ug067 root_w141ug067 cm_w141ug067 rl_w141ug067
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug067_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug067_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug067_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug067_3]
  exact w141ug067_4

private def cML_w141ug068 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w141ug068 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem cMF_w141ug068 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_w141ug068 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w141ug068 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_w141ug068 := by decide +kernel
private theorem rl_w141ug068 : buildRInf 10 252 200 1 = rIL_w141ug068 := by decide +kernel
private theorem w141ug068_0 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 26 128 0 0 = (125993, 1619295) := by decide +kernel
private theorem w141ug068_1 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 26 102 125993 1619295 = (492577, 9801226) := by decide +kernel
private theorem w141ug068_2 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 26 76 492577 9801226 = (699719, 19522730) := by decide +kernel
private theorem w141ug068_3 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 26 50 699719 19522730 = (746179, 22743710) := by decide +kernel
private theorem w141ug068_4 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 26 24 746179 22743710 = (746179, 22743710) := by decide +kernel
private theorem w141ug068_5 : pluckerChunk 94 30 30 13 124 10 15 cML_w141ug068 rIL_w141ug068 252 24 0 746179 22743710 = (746179, 22743710) := by decide +kernel
theorem w141ug068 : pluckerUGFast 94 30 30 13 124 10 = (746179, 22743710) := by
  apply pluckerUGFast_of_chunk cMF_w141ug068 root_w141ug068 cm_w141ug068 rl_w141ug068
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w141ug068_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w141ug068_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug068_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug068_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug068_4]
  exact w141ug068_5

theorem w141stats036 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel

private theorem w141rank036_0 : triRankChunk 76 32 32 13 70 35 0 = 274705 := by decide +kernel
private theorem w141rank036_1 : triRankChunk 76 32 32 13 35 0 274705 = 552955 := by decide +kernel
theorem w141rank036 : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w141rank036_0]
  exact w141rank036_1

private def cML_w141ug069 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug069 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_w141ug069 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w141ug069 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug069 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w141ug069 := by decide +kernel
private theorem rl_w141ug069 : buildRInf 10 280 200 1 = rIL_w141ug069 := by decide +kernel
private theorem w141ug069_0 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 142 0 0 = (143283, 1840845) := by decide +kernel
private theorem w141ug069_1 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 116 143283 1840845 = (615386, 11890109) := by decide +kernel
private theorem w141ug069_2 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 90 615386 11890109 = (924110, 25950597) := by decide +kernel
private theorem w141ug069_3 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 64 924110 25950597 = (1044179, 34346915) := by decide +kernel
private theorem w141ug069_4 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 38 1044179 34346915 = (1048768, 34765507) := by decide +kernel
private theorem w141ug069_5 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 26 12 1048768 34765507 = (1048768, 34765507) := by decide +kernel
private theorem w141ug069_6 : pluckerChunk 104 32 32 13 136 10 16 cML_w141ug069 rIL_w141ug069 280 12 0 1048768 34765507 = (1048768, 34765507) := by decide +kernel
theorem w141ug069 : pluckerUGFast 104 32 32 13 136 10 = (1048768, 34765507) := by
  apply pluckerUGFast_of_chunk cMF_w141ug069 root_w141ug069 cm_w141ug069 rl_w141ug069
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w141ug069_5]
  exact w141ug069_6

private def cML_w141ug070 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug070 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w141ug070 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w141ug070 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug070 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w141ug070 := by decide +kernel
private theorem rl_w141ug070 : buildRInf 1 280 200 1 = rIL_w141ug070 := by decide +kernel
private theorem w141ug070_0 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 142 0 0 = (158844, 610644) := by decide +kernel
private theorem w141ug070_1 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 116 158844 610644 = (713742, 6013934) := by decide +kernel
private theorem w141ug070_2 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 90 713742 6013934 = (1133275, 18737389) := by decide +kernel
private theorem w141ug070_3 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 64 1133275 18737389 = (1363765, 31508199) := by decide +kernel
private theorem w141ug070_4 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 38 1363765 31508199 = (1420640, 35936113) := by decide +kernel
private theorem w141ug070_5 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 26 12 1420640 35936113 = (1420770, 35949075) := by decide +kernel
private theorem w141ug070_6 : pluckerChunk 104 32 32 13 136 1 16 cML_w141ug070 rIL_w141ug070 280 12 0 1420770 35949075 = (1420770, 35949075) := by decide +kernel
theorem w141ug070 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := by
  apply pluckerUGFast_of_chunk cMF_w141ug070 root_w141ug070 cm_w141ug070 rl_w141ug070
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w141ug070_5]
  exact w141ug070_6

theorem w141stats037 : triStatsFast 82 25 25 11 = (12690, 596850, 202752) := by decide +kernel


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141rank037_0 : triRankChunk 60 25 25 11 70 13 0 = 200513 := by decide +kernel
private theorem w141rank037_1 : triRankChunk 60 25 25 11 13 0 200513 = 223670 := by decide +kernel
theorem w141rank037 : triRankFastB 60 82 25 25 11 = 223670 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w141rank037_0]
  exact w141rank037_1

private def cML_w141ug071 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w141ug071 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w141ug071 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem root_w141ug071 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w141ug071 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_w141ug071 := by decide +kernel
private theorem rl_w141ug071 : buildRInf 4 180 200 1 = rIL_w141ug071 := by decide +kernel
private theorem w141ug071_0 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 26 106 0 0 = (115409, 792441) := by decide +kernel
private theorem w141ug071_1 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 26 80 115409 792441 = (354264, 5217752) := by decide +kernel
private theorem w141ug071_2 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 26 54 354264 5217752 = (472694, 10317782) := by decide +kernel
private theorem w141ug071_3 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 26 28 472694 10317782 = (488614, 11333428) := by decide +kernel
private theorem w141ug071_4 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 26 2 488614 11333428 = (488614, 11333428) := by decide +kernel
private theorem w141ug071_5 : pluckerChunk 82 25 25 11 107 4 13 cML_w141ug071 rIL_w141ug071 180 2 0 488614 11333428 = (488614, 11333428) := by decide +kernel
theorem w141ug071 : pluckerUGFast 82 25 25 11 107 4 = (488614, 11333428) := by
  apply pluckerUGFast_of_chunk cMF_w141ug071 root_w141ug071 cm_w141ug071 rl_w141ug071
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug071_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug071_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug071_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug071_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug071_4]
  exact w141ug071_5

private def cML_w141ug072 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w141ug072 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem cMF_w141ug072 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem root_w141ug072 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w141ug072 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_w141ug072 := by decide +kernel
private theorem rl_w141ug072 : buildRInf 1 180 200 1 = rIL_w141ug072 := by decide +kernel
private theorem w141ug072_0 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 26 106 0 0 = (120594, 465546) := by decide +kernel
private theorem w141ug072_1 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 26 80 120594 465546 = (383888, 4027552) := by decide +kernel
private theorem w141ug072_2 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 26 54 383888 4027552 = (530424, 9491166) := by decide +kernel
private theorem w141ug072_3 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 26 28 530424 9491166 = (563915, 11472889) := by decide +kernel
private theorem w141ug072_4 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 26 2 563915 11472889 = (563916, 11472971) := by decide +kernel
private theorem w141ug072_5 : pluckerChunk 82 25 25 11 107 1 13 cML_w141ug072 rIL_w141ug072 180 2 0 563916 11472971 = (563916, 11472971) := by decide +kernel
theorem w141ug072 : pluckerUGFast 82 25 25 11 107 1 = (563916, 11472971) := by
  apply pluckerUGFast_of_chunk cMF_w141ug072 root_w141ug072 cm_w141ug072 rl_w141ug072
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug072_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug072_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug072_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug072_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug072_4]
  exact w141ug072_5

theorem w141stats038 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel

private theorem w141rank038_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w141rank038_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
theorem w141rank038 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w141rank038_0]
  exact w141rank038_1

private def cML_w141ug073 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w141ug073 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w141ug073 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w141ug073 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w141ug073 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w141ug073 := by decide +kernel
private theorem rl_w141ug073 : buildRInf 2 126 200 1 = rIL_w141ug073 := by decide +kernel
private theorem w141ug073_0 : pluckerChunk 71 21 21 8 92 2 11 cML_w141ug073 rIL_w141ug073 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem w141ug073_1 : pluckerChunk 71 21 21 8 92 2 11 cML_w141ug073 rIL_w141ug073 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem w141ug073_2 : pluckerChunk 71 21 21 8 92 2 11 cML_w141ug073 rIL_w141ug073 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem w141ug073_3 : pluckerChunk 71 21 21 8 92 2 11 cML_w141ug073 rIL_w141ug073 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem w141ug073_4 : pluckerChunk 71 21 21 8 92 2 11 cML_w141ug073 rIL_w141ug073 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
theorem w141ug073 : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_w141ug073 root_w141ug073 cm_w141ug073 rl_w141ug073
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug073_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug073_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug073_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug073_3]
  exact w141ug073_4

private def cML_w141ug074 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w141ug074 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w141ug074 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w141ug074 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w141ug074 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w141ug074 := by decide +kernel
private theorem rl_w141ug074 : buildRInf 0 126 200 1 = rIL_w141ug074 := by decide +kernel
private theorem w141ug074_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w141ug074 rIL_w141ug074 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w141ug074_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w141ug074 rIL_w141ug074 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w141ug074_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w141ug074 rIL_w141ug074 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w141ug074_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w141ug074 rIL_w141ug074 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w141ug074_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w141ug074 rIL_w141ug074 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
theorem w141ug074 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w141ug074 root_w141ug074 cm_w141ug074 rl_w141ug074
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug074_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug074_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug074_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug074_3]
  exact w141ug074_4

theorem w141stats039 : triStatsFast 59 18 18 7 = (4896, 165640, 55268) := by decide +kernel

private theorem w141rank039_0 : triRankChunk 43 18 18 7 60 0 0 = 61911 := by decide +kernel
theorem w141rank039 : triRankFastB 43 59 18 18 7 = 61911 := by
  apply triRankFastB_of_chunk
  exact w141rank039_0

private def cML_w141ug075 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w141ug075 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w141ug075 : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem root_w141ug075 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w141ug075 : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_w141ug075 := by decide +kernel
private theorem rl_w141ug075 : buildRInf 0 96 200 1 = rIL_w141ug075 := by decide +kernel
private theorem w141ug075_0 : pluckerChunk 59 18 18 7 77 0 9 cML_w141ug075 rIL_w141ug075 96 26 69 0 0 = (67166, 234527) := by decide +kernel
private theorem w141ug075_1 : pluckerChunk 59 18 18 7 77 0 9 cML_w141ug075 rIL_w141ug075 96 26 43 67166 234527 = (146983, 1614169) := by decide +kernel
private theorem w141ug075_2 : pluckerChunk 59 18 18 7 77 0 9 cML_w141ug075 rIL_w141ug075 96 26 17 146983 1614169 = (165493, 2331571) := by decide +kernel
private theorem w141ug075_3 : pluckerChunk 59 18 18 7 77 0 9 cML_w141ug075 rIL_w141ug075 96 17 0 165493 2331571 = (165493, 2331571) := by decide +kernel
theorem w141ug075 : pluckerUGFast 59 18 18 7 77 0 = (165493, 2331571) := by
  apply pluckerUGFast_of_chunk cMF_w141ug075 root_w141ug075 cm_w141ug075 rl_w141ug075
  rw [show 18 + 77 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug075_0]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug075_1]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug075_2]
  exact w141ug075_3

theorem w141stats040 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel

private theorem w141rank040_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w141rank040_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
theorem w141rank040 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w141rank040_0]
  exact w141rank040_1

private def cML_w141ug076 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug076 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w141ug076 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w141ug076 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug076 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w141ug076 := by decide +kernel
private theorem rl_w141ug076 : buildRInf 22 280 200 1 = rIL_w141ug076 := by decide +kernel
private theorem w141ug076_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w141ug076_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w141ug076_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w141ug076_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w141ug076_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w141ug076_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w141ug076_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w141ug076 rIL_w141ug076 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
theorem w141ug076 : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w141ug076 root_w141ug076 cm_w141ug076 rl_w141ug076
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w141ug076_5]
  exact w141ug076_6


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug077 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w141ug077 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w141ug077 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w141ug077 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w141ug077 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w141ug077 := by decide +kernel
private theorem rl_w141ug077 : buildRInf 1 280 200 1 = rIL_w141ug077 := by decide +kernel
private theorem w141ug077_0 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 146 0 0 = (165760, 637020) := by decide +kernel
private theorem w141ug077_1 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 120 165760 637020 = (748602, 6316946) := by decide +kernel
private theorem w141ug077_2 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 94 748602 6316946 = (1197255, 19953949) := by decide +kernel
private theorem w141ug077_3 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 68 1197255 19953949 = (1456865, 34394479) := by decide +kernel
private theorem w141ug077_4 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 42 1456865 34394479 = (1535830, 40613091) := by decide +kernel
private theorem w141ug077_5 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 26 16 1535830 40613091 = (1537010, 40730395) := by decide +kernel
private theorem w141ug077_6 : pluckerChunk 108 32 32 13 140 1 16 cML_w141ug077 rIL_w141ug077 280 16 0 1537010 40730395 = (1537010, 40730395) := by decide +kernel
theorem w141ug077 : pluckerUGFast 108 32 32 13 140 1 = (1537010, 40730395) := by
  apply pluckerUGFast_of_chunk cMF_w141ug077 root_w141ug077 cm_w141ug077 rl_w141ug077
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w141ug077_5]
  exact w141ug077_6

private def cML_w141ug078 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w141ug078 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_w141ug078 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w141ug078 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w141ug078 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w141ug078 := by decide +kernel
private theorem rl_w141ug078 : buildRInf 1 126 200 1 = rIL_w141ug078 := by decide +kernel
private theorem w141ug078_0 : pluckerChunk 71 21 21 8 92 1 11 cML_w141ug078 rIL_w141ug078 126 26 87 0 0 = (92790, 390879) := by decide +kernel
private theorem w141ug078_1 : pluckerChunk 71 21 21 8 92 1 11 cML_w141ug078 rIL_w141ug078 126 26 61 92790 390879 = (234355, 2810594) := by decide +kernel
private theorem w141ug078_2 : pluckerChunk 71 21 21 8 92 1 11 cML_w141ug078 rIL_w141ug078 126 26 35 234355 2810594 = (291767, 5152165) := by decide +kernel
private theorem w141ug078_3 : pluckerChunk 71 21 21 8 92 1 11 cML_w141ug078 rIL_w141ug078 126 26 9 291767 5152165 = (294420, 5311785) := by decide +kernel
private theorem w141ug078_4 : pluckerChunk 71 21 21 8 92 1 11 cML_w141ug078 rIL_w141ug078 126 9 0 294420 5311785 = (294420, 5311785) := by decide +kernel
theorem w141ug078 : pluckerUGFast 71 21 21 8 92 1 = (294420, 5311785) := by
  apply pluckerUGFast_of_chunk cMF_w141ug078 root_w141ug078 cm_w141ug078 rl_w141ug078
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug078_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug078_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug078_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug078_3]
  exact w141ug078_4

theorem w141stats041 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel

private theorem w141rank041_0 : triRankChunk 68 27 27 10 70 24 0 = 212953 := by decide +kernel
private theorem w141rank041_1 : triRankChunk 68 27 27 10 24 0 212953 = 320473 := by decide +kernel
theorem w141rank041 : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w141rank041_0]
  exact w141rank041_1

private def cML_w141ug079 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w141ug079 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w141ug079 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w141ug079 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w141ug079 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w141ug079 := by decide +kernel
private theorem rl_w141ug079 : buildRInf 13 198 200 1 = rIL_w141ug079 := by decide +kernel
private theorem w141ug079_0 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 26 121 0 0 = (118143, 1878225) := by decide +kernel
private theorem w141ug079_1 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 26 95 118143 1878225 = (384281, 9289134) := by decide +kernel
private theorem w141ug079_2 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 26 69 384281 9289134 = (517323, 16327191) := by decide +kernel
private theorem w141ug079_3 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 26 43 517323 16327191 = (535116, 17645046) := by decide +kernel
private theorem w141ug079_4 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 26 17 535116 17645046 = (535116, 17645046) := by decide +kernel
private theorem w141ug079_5 : pluckerChunk 93 27 27 10 120 13 14 cML_w141ug079 rIL_w141ug079 198 17 0 535116 17645046 = (535116, 17645046) := by decide +kernel
theorem w141ug079 : pluckerUGFast 93 27 27 10 120 13 = (535116, 17645046) := by
  apply pluckerUGFast_of_chunk cMF_w141ug079 root_w141ug079 cm_w141ug079 rl_w141ug079
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug079_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug079_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug079_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug079_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug079_4]
  exact w141ug079_5

private def cML_w141ug080 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w141ug080 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_w141ug080 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w141ug080 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w141ug080 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w141ug080 := by decide +kernel
private theorem rl_w141ug080 : buildRInf 1 198 200 1 = rIL_w141ug080 := by decide +kernel
private theorem w141ug080_0 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 26 121 0 0 = (138760, 537980) := by decide +kernel
private theorem w141ug080_1 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 26 95 138760 537980 = (485548, 4889701) := by decide +kernel
private theorem w141ug080_2 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 26 69 485548 4889701 = (707796, 12885026) := by decide +kernel
private theorem w141ug080_3 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 26 43 707796 12885026 = (796997, 18242519) := by decide +kernel
private theorem w141ug080_4 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 26 17 796997 18242519 = (801967, 18640133) := by decide +kernel
private theorem w141ug080_5 : pluckerChunk 93 27 27 10 120 1 14 cML_w141ug080 rIL_w141ug080 198 17 0 801967 18640133 = (801967, 18640133) := by decide +kernel
theorem w141ug080 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk cMF_w141ug080 root_w141ug080 cm_w141ug080 rl_w141ug080
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w141ug080_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug080_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug080_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug080_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug080_4]
  exact w141ug080_5

theorem w141stats042 : triStatsFast 75 22 22 9 = (9100, 389585, 126895) := by decide +kernel

private theorem w141rank042_0 : triRankChunk 55 22 22 9 70 6 0 = 145789 := by decide +kernel
private theorem w141rank042_1 : triRankChunk 55 22 22 9 6 0 145789 = 148659 := by decide +kernel
theorem w141rank042 : triRankFastB 55 75 22 22 9 = 148659 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w141rank042_0]
  exact w141rank042_1

private def cML_w141ug081 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug081 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w141ug081 : cFastB 22 22 9 97 22 22 = 140 := by decide +kernel
private theorem root_w141ug081 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug081 : buildCMid 22 22 9 97 (nmin (75 + 1) 22) 0 = cML_w141ug081 := by decide +kernel
private theorem rl_w141ug081 : buildRInf 7 140 200 1 = rIL_w141ug081 := by decide +kernel
private theorem w141ug081_0 : pluckerChunk 75 22 22 9 97 7 11 cML_w141ug081 rIL_w141ug081 140 26 93 0 0 = (92932, 954039) := by decide +kernel
private theorem w141ug081_1 : pluckerChunk 75 22 22 9 97 7 11 cML_w141ug081 rIL_w141ug081 140 26 67 92932 954039 = (232885, 4486497) := by decide +kernel
private theorem w141ug081_2 : pluckerChunk 75 22 22 9 97 7 11 cML_w141ug081 rIL_w141ug081 140 26 41 232885 4486497 = (278827, 6722498) := by decide +kernel
private theorem w141ug081_3 : pluckerChunk 75 22 22 9 97 7 11 cML_w141ug081 rIL_w141ug081 140 26 15 278827 6722498 = (279106, 6741886) := by decide +kernel
private theorem w141ug081_4 : pluckerChunk 75 22 22 9 97 7 11 cML_w141ug081 rIL_w141ug081 140 15 0 279106 6741886 = (279106, 6741886) := by decide +kernel
theorem w141ug081 : pluckerUGFast 75 22 22 9 97 7 = (279106, 6741886) := by
  apply pluckerUGFast_of_chunk cMF_w141ug081 root_w141ug081 cm_w141ug081 rl_w141ug081
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w141ug081_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w141ug081_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w141ug081_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w141ug081_3]
  exact w141ug081_4

private def cML_w141ug082 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug082 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w141ug082 : cFastB 22 22 9 97 22 22 = 140 := by decide +kernel
private theorem root_w141ug082 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug082 : buildCMid 22 22 9 97 (nmin (75 + 1) 22) 0 = cML_w141ug082 := by decide +kernel
private theorem rl_w141ug082 : buildRInf 1 140 200 1 = rIL_w141ug082 := by decide +kernel
private theorem w141ug082_0 : pluckerChunk 75 22 22 9 97 1 11 cML_w141ug082 rIL_w141ug082 140 26 93 0 0 = (103111, 418316) := by decide +kernel
private theorem w141ug082_1 : pluckerChunk 75 22 22 9 97 1 11 cML_w141ug082 rIL_w141ug082 140 26 67 103111 418316 = (277308, 3224258) := by decide +kernel
private theorem w141ug082_2 : pluckerChunk 75 22 22 9 97 1 11 cML_w141ug082 rIL_w141ug082 140 26 41 277308 3224258 = (358313, 6475357) := by decide +kernel
private theorem w141ug082_3 : pluckerChunk 75 22 22 9 97 1 11 cML_w141ug082 rIL_w141ug082 140 26 15 358313 6475357 = (366253, 6952122) := by decide +kernel
private theorem w141ug082_4 : pluckerChunk 75 22 22 9 97 1 11 cML_w141ug082 rIL_w141ug082 140 15 0 366253 6952122 = (366253, 6952122) := by decide +kernel
theorem w141ug082 : pluckerUGFast 75 22 22 9 97 1 = (366253, 6952122) := by
  apply pluckerUGFast_of_chunk cMF_w141ug082 root_w141ug082 cm_w141ug082 rl_w141ug082
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w141ug082_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w141ug082_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w141ug082_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w141ug082_3]
  exact w141ug082_4

theorem w141stats043 : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel

private theorem w141rank043_0 : triRankChunk 106 46 46 20 70 75 0 = 415908 := by decide +kernel
private theorem w141rank043_1 : triRankChunk 106 46 46 20 70 5 415908 = 2136232 := by decide +kernel
private theorem w141rank043_2 : triRankChunk 106 46 46 20 5 0 2136232 = 2139837 := by decide +kernel
theorem w141rank043 : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w141rank043_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w141rank043_1]
  exact w141rank043_2

private def cML_w141ug083 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w141ug083 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_w141ug083 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w141ug083 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w141ug083 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w141ug083 := by decide +kernel
private theorem rl_w141ug083 : buildRInf 30 567 200 1 = rIL_w141ug083 := by decide +kernel
private theorem w141ug083_0 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 210 0 0 = (177863, 5841205) := by decide +kernel
private theorem w141ug083_1 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 184 177863 5841205 = (1118654, 39912344) := by decide +kernel
private theorem w141ug083_2 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 158 1118654 39912344 = (2111191, 93753313) := by decide +kernel
private theorem w141ug083_3 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 132 2111191 93753313 = (2720436, 142478990) := by decide +kernel
private theorem w141ug083_4 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 106 2720436 142478990 = (2950485, 166605871) := by decide +kernel
private theorem w141ug083_5 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 80 2950485 166605871 = (2959815, 167801326) := by decide +kernel
private theorem w141ug083_6 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 54 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w141ug083_7 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 28 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w141ug083_8 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 26 2 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w141ug083_9 : pluckerChunk 144 46 46 20 190 30 23 cML_w141ug083 rIL_w141ug083 567 2 0 2959815 167801326 = (2959815, 167801326) := by decide +kernel
theorem w141ug083 : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := by
  apply pluckerUGFast_of_chunk cMF_w141ug083 root_w141ug083 cm_w141ug083 rl_w141ug083
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug083_8]
  exact w141ug083_9


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug084 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w141ug084 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem cMF_w141ug084 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w141ug084 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w141ug084 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w141ug084 := by decide +kernel
private theorem rl_w141ug084 : buildRInf 0 567 200 1 = rIL_w141ug084 := by decide +kernel
private theorem w141ug084_0 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 210 0 0 = (229733, 651265) := by decide +kernel
private theorem w141ug084_1 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 184 229733 651265 = (1493996, 7798183) := by decide +kernel
private theorem w141ug084_2 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 158 1493996 7798183 = (3057969, 32411781) := by decide +kernel
private theorem w141ug084_3 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 132 3057969 32411781 = (4291738, 78667900) := by decide +kernel
private theorem w141ug084_4 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 106 4291738 78667900 = (5143251, 132326531) := by decide +kernel
private theorem w141ug084_5 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 80 5143251 132326531 = (5612053, 173596444) := by decide +kernel
private theorem w141ug084_6 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 54 5612053 173596444 = (5744471, 188329537) := by decide +kernel
private theorem w141ug084_7 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 28 5744471 188329537 = (5746897, 188652840) := by decide +kernel
private theorem w141ug084_8 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 26 2 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem w141ug084_9 : pluckerChunk 144 46 46 20 190 0 23 cML_w141ug084 rIL_w141ug084 567 2 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
theorem w141ug084 : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk cMF_w141ug084 root_w141ug084 cm_w141ug084 rl_w141ug084
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug084_8]
  exact w141ug084_9

private def cML_w141ug085 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug085 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w141ug085 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w141ug085 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug085 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w141ug085 := by decide +kernel
private theorem rl_w141ug085 : buildRInf 3 150 200 1 = rIL_w141ug085 := by decide +kernel
private theorem w141ug085_0 : pluckerChunk 75 23 23 9 98 3 12 cML_w141ug085 rIL_w141ug085 150 26 95 0 0 = (101398, 614068) := by decide +kernel
private theorem w141ug085_1 : pluckerChunk 75 23 23 9 98 3 12 cML_w141ug085 rIL_w141ug085 150 26 69 101398 614068 = (274908, 3890276) := by decide +kernel
private theorem w141ug085_2 : pluckerChunk 75 23 23 9 98 3 12 cML_w141ug085 rIL_w141ug085 150 26 43 274908 3890276 = (347814, 7019225) := by decide +kernel
private theorem w141ug085_3 : pluckerChunk 75 23 23 9 98 3 12 cML_w141ug085 rIL_w141ug085 150 26 17 347814 7019225 = (351887, 7274663) := by decide +kernel
private theorem w141ug085_4 : pluckerChunk 75 23 23 9 98 3 12 cML_w141ug085 rIL_w141ug085 150 17 0 351887 7274663 = (351887, 7274663) := by decide +kernel
theorem w141ug085 : pluckerUGFast 75 23 23 9 98 3 = (351887, 7274663) := by
  apply pluckerUGFast_of_chunk cMF_w141ug085 root_w141ug085 cm_w141ug085 rl_w141ug085
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug085_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug085_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug085_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug085_3]
  exact w141ug085_4

private def cML_w141ug086 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug086 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w141ug086 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w141ug086 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug086 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w141ug086 := by decide +kernel
private theorem rl_w141ug086 : buildRInf 0 150 200 1 = rIL_w141ug086 := by decide +kernel
private theorem w141ug086_0 : pluckerChunk 75 23 23 9 98 0 12 cML_w141ug086 rIL_w141ug086 150 26 95 0 0 = (106565, 315159) := by decide +kernel
private theorem w141ug086_1 : pluckerChunk 75 23 23 9 98 0 12 cML_w141ug086 rIL_w141ug086 150 26 69 106565 315159 = (303192, 2921390) := by decide +kernel
private theorem w141ug086_2 : pluckerChunk 75 23 23 9 98 0 12 cML_w141ug086 rIL_w141ug086 150 26 43 303192 2921390 = (402074, 6560077) := by decide +kernel
private theorem w141ug086_3 : pluckerChunk 75 23 23 9 98 0 12 cML_w141ug086 rIL_w141ug086 150 26 17 402074 6560077 = (415994, 7357614) := by decide +kernel
private theorem w141ug086_4 : pluckerChunk 75 23 23 9 98 0 12 cML_w141ug086 rIL_w141ug086 150 17 0 415994 7357614 = (415994, 7357614) := by decide +kernel
theorem w141ug086 : pluckerUGFast 75 23 23 9 98 0 = (415994, 7357614) := by
  apply pluckerUGFast_of_chunk cMF_w141ug086 root_w141ug086 cm_w141ug086 rl_w141ug086
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug086_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug086_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug086_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug086_3]
  exact w141ug086_4

theorem w141stats044 : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel

private theorem w141rank044_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
theorem w141rank044 : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w141rank044_0

private def cML_w141ug087 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w141ug087 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w141ug087 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w141ug087 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w141ug087 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w141ug087 := by decide +kernel
private theorem rl_w141ug087 : buildRInf 1 96 200 1 = rIL_w141ug087 := by decide +kernel
private theorem w141ug087_0 : pluckerChunk 63 18 18 7 81 1 9 cML_w141ug087 rIL_w141ug087 96 26 73 0 0 = (70975, 334081) := by decide +kernel
private theorem w141ug087_1 : pluckerChunk 63 18 18 7 81 1 9 cML_w141ug087 rIL_w141ug087 96 26 47 70975 334081 = (154804, 1989365) := by decide +kernel
private theorem w141ug087_2 : pluckerChunk 63 18 18 7 81 1 9 cML_w141ug087 rIL_w141ug087 96 26 21 154804 1989365 = (176112, 2878938) := by decide +kernel
private theorem w141ug087_3 : pluckerChunk 63 18 18 7 81 1 9 cML_w141ug087 rIL_w141ug087 96 21 0 176112 2878938 = (176112, 2878938) := by decide +kernel
theorem w141ug087 : pluckerUGFast 63 18 18 7 81 1 = (176112, 2878938) := by
  apply pluckerUGFast_of_chunk cMF_w141ug087 root_w141ug087 cm_w141ug087 rl_w141ug087
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug087_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug087_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug087_2]
  exact w141ug087_3

private def cML_w141ug088 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w141ug088 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w141ug088 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w141ug088 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w141ug088 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w141ug088 := by decide +kernel
private theorem rl_w141ug088 : buildRInf 0 96 200 1 = rIL_w141ug088 := by decide +kernel
private theorem w141ug088_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w141ug088 rIL_w141ug088 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w141ug088_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w141ug088 rIL_w141ug088 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w141ug088_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w141ug088 rIL_w141ug088 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w141ug088_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w141ug088 rIL_w141ug088 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
theorem w141ug088 : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w141ug088 root_w141ug088 cm_w141ug088 rl_w141ug088
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug088_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug088_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug088_2]
  exact w141ug088_3

theorem w141stats045 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel

private theorem w141rank045_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
theorem w141rank045 : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact w141rank045_0

private def cML_w141ug089 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w141ug089 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w141ug089 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w141ug089 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w141ug089 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w141ug089 := by decide +kernel
private theorem rl_w141ug089 : buildRInf 0 77 200 1 = rIL_w141ug089 := by decide +kernel
private theorem w141ug089_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w141ug089 rIL_w141ug089 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w141ug089_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w141ug089 rIL_w141ug089 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w141ug089_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w141ug089 rIL_w141ug089 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w141ug089_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w141ug089 rIL_w141ug089 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
theorem w141ug089 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w141ug089 root_w141ug089 cm_w141ug089 rl_w141ug089
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug089_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug089_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug089_2]
  exact w141ug089_3

theorem w141stats046 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := by decide +kernel

private theorem w141rank046_0 : triRankChunk 50 21 21 9 69 0 0 = 112531 := by decide +kernel
theorem w141rank046 : triRankFastB 50 68 21 21 9 = 112531 := by
  apply triRankFastB_of_chunk
  exact w141rank046_0

private def cML_w141ug090 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w141ug090 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w141ug090 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem root_w141ug090 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w141ug090 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_w141ug090 := by decide +kernel
private theorem rl_w141ug090 : buildRInf 2 130 200 1 = rIL_w141ug090 := by decide +kernel
private theorem w141ug090_0 : pluckerChunk 68 21 21 9 89 2 11 cML_w141ug090 rIL_w141ug090 130 26 84 0 0 = (87880, 458880) := by decide +kernel
private theorem w141ug090_1 : pluckerChunk 68 21 21 9 89 2 11 cML_w141ug090 rIL_w141ug090 130 26 58 87880 458880 = (217709, 2886688) := by decide +kernel
private theorem w141ug090_2 : pluckerChunk 68 21 21 9 89 2 11 cML_w141ug090 rIL_w141ug090 130 26 32 217709 2886688 = (261081, 4698721) := by decide +kernel
private theorem w141ug090_3 : pluckerChunk 68 21 21 9 89 2 11 cML_w141ug090 rIL_w141ug090 130 26 6 261081 4698721 = (261602, 4730698) := by decide +kernel
private theorem w141ug090_4 : pluckerChunk 68 21 21 9 89 2 11 cML_w141ug090 rIL_w141ug090 130 6 0 261602 4730698 = (261602, 4730698) := by decide +kernel
theorem w141ug090 : pluckerUGFast 68 21 21 9 89 2 = (261602, 4730698) := by
  apply pluckerUGFast_of_chunk cMF_w141ug090 root_w141ug090 cm_w141ug090 rl_w141ug090
  rw [show 21 + 89 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w141ug090_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w141ug090_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w141ug090_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w141ug090_3]
  exact w141ug090_4


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug091 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w141ug091 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w141ug091 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem root_w141ug091 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w141ug091 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_w141ug091 := by decide +kernel
private theorem rl_w141ug091 : buildRInf 0 130 200 1 = rIL_w141ug091 := by decide +kernel
private theorem w141ug091_0 : pluckerChunk 68 21 21 9 89 0 11 cML_w141ug091 rIL_w141ug091 130 26 84 0 0 = (91335, 280549) := by decide +kernel
private theorem w141ug091_1 : pluckerChunk 68 21 21 9 89 0 11 cML_w141ug091 rIL_w141ug091 130 26 58 91335 280549 = (235765, 2392145) := by decide +kernel
private theorem w141ug091_2 : pluckerChunk 68 21 21 9 89 0 11 cML_w141ug091 rIL_w141ug091 130 26 32 235765 2392145 = (294274, 4609382) := by decide +kernel
private theorem w141ug091_3 : pluckerChunk 68 21 21 9 89 0 11 cML_w141ug091 rIL_w141ug091 130 26 6 294274 4609382 = (296993, 4764680) := by decide +kernel
private theorem w141ug091_4 : pluckerChunk 68 21 21 9 89 0 11 cML_w141ug091 rIL_w141ug091 130 6 0 296993 4764680 = (296993, 4764680) := by decide +kernel
theorem w141ug091 : pluckerUGFast 68 21 21 9 89 0 = (296993, 4764680) := by
  apply pluckerUGFast_of_chunk cMF_w141ug091 root_w141ug091 cm_w141ug091 rl_w141ug091
  rw [show 21 + 89 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w141ug091_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w141ug091_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w141ug091_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w141ug091_3]
  exact w141ug091_4

theorem w141stats047 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel

private theorem w141rank047_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem w141rank047_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
theorem w141rank047 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w141rank047_0]
  exact w141rank047_1

private def cML_w141ug092 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w141ug092 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_w141ug092 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w141ug092 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w141ug092 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w141ug092 := by decide +kernel
private theorem rl_w141ug092 : buildRInf 11 160 200 1 = rIL_w141ug092 := by decide +kernel
private theorem w141ug092_0 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 26 107 0 0 = (105836, 1484597) := by decide +kernel
private theorem w141ug092_1 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 26 81 105836 1484597 = (292022, 6730877) := by decide +kernel
private theorem w141ug092_2 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 26 55 292022 6730877 = (370064, 10843787) := by decide +kernel
private theorem w141ug092_3 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 26 29 370064 10843787 = (373658, 11106368) := by decide +kernel
private theorem w141ug092_4 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 26 3 373658 11106368 = (373658, 11106368) := by decide +kernel
private theorem w141ug092_5 : pluckerChunk 85 24 24 9 109 11 12 cML_w141ug092 rIL_w141ug092 160 3 0 373658 11106368 = (373658, 11106368) := by decide +kernel
theorem w141ug092 : pluckerUGFast 85 24 24 9 109 11 = (373658, 11106368) := by
  apply pluckerUGFast_of_chunk cMF_w141ug092 root_w141ug092 cm_w141ug092 rl_w141ug092
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w141ug092_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug092_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug092_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug092_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug092_4]
  exact w141ug092_5

private def cML_w141ug093 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w141ug093 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w141ug093 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w141ug093 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w141ug093 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w141ug093 := by decide +kernel
private theorem rl_w141ug093 : buildRInf 0 160 200 1 = rIL_w141ug093 := by decide +kernel
private theorem w141ug093_0 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 26 107 0 0 = (124545, 363969) := by decide +kernel
private theorem w141ug093_1 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 26 81 124545 363969 = (376946, 3571014) := by decide +kernel
private theorem w141ug093_2 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 26 55 376946 3571014 = (526238, 9013906) := by decide +kernel
private theorem w141ug093_3 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 26 29 526238 9013906 = (570670, 11649570) := by decide +kernel
private theorem w141ug093_4 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 26 3 570670 11649570 = (570966, 11673088) := by decide +kernel
private theorem w141ug093_5 : pluckerChunk 85 24 24 9 109 0 12 cML_w141ug093 rIL_w141ug093 160 3 0 570966 11673088 = (570966, 11673088) := by decide +kernel
theorem w141ug093 : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := by
  apply pluckerUGFast_of_chunk cMF_w141ug093 root_w141ug093 cm_w141ug093 rl_w141ug093
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w141ug093_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w141ug093_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w141ug093_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w141ug093_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w141ug093_4]
  exact w141ug093_5

private def cML_w141ug094 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug094 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_w141ug094 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w141ug094 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug094 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w141ug094 := by decide +kernel
private theorem rl_w141ug094 : buildRInf 8 150 200 1 = rIL_w141ug094 := by decide +kernel
private theorem w141ug094_0 : pluckerChunk 75 23 23 9 98 8 12 cML_w141ug094 rIL_w141ug094 150 26 95 0 0 = (92944, 1034419) := by decide +kernel
private theorem w141ug094_1 : pluckerChunk 75 23 23 9 98 8 12 cML_w141ug094 rIL_w141ug094 150 26 69 92944 1034419 = (239808, 4784260) := by decide +kernel
private theorem w141ug094_2 : pluckerChunk 75 23 23 9 98 8 12 cML_w141ug094 rIL_w141ug094 150 26 43 239808 4784260 = (286196, 7050265) := by decide +kernel
private theorem w141ug094_3 : pluckerChunk 75 23 23 9 98 8 12 cML_w141ug094 rIL_w141ug094 150 26 17 286196 7050265 = (286372, 7062628) := by decide +kernel
private theorem w141ug094_4 : pluckerChunk 75 23 23 9 98 8 12 cML_w141ug094 rIL_w141ug094 150 17 0 286372 7062628 = (286372, 7062628) := by decide +kernel
theorem w141ug094 : pluckerUGFast 75 23 23 9 98 8 = (286372, 7062628) := by
  apply pluckerUGFast_of_chunk cMF_w141ug094 root_w141ug094 cm_w141ug094 rl_w141ug094
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w141ug094_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w141ug094_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w141ug094_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w141ug094_3]
  exact w141ug094_4

private def cML_w141ug095 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w141ug095 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_w141ug095 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w141ug095 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w141ug095 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w141ug095 := by decide +kernel
private theorem rl_w141ug095 : buildRInf 32 567 200 1 = rIL_w141ug095 := by decide +kernel
private theorem w141ug095_0 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 210 0 0 = (174405, 6076545) := by decide +kernel
private theorem w141ug095_1 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 184 174405 6076545 = (1094028, 41222960) := by decide +kernel
private theorem w141ug095_2 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 158 1094028 41222960 = (2057081, 95378061) := by decide +kernel
private theorem w141ug095_3 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 132 2057081 95378061 = (2636842, 142884702) := by decide +kernel
private theorem w141ug095_4 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 106 2636842 142884702 = (2839872, 164543761) := by decide +kernel
private theorem w141ug095_5 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 80 2839872 164543761 = (2845232, 165242321) := by decide +kernel
private theorem w141ug095_6 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 54 2845232 165242321 = (2845232, 165242321) := by decide +kernel
private theorem w141ug095_7 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 28 2845232 165242321 = (2845232, 165242321) := by decide +kernel
private theorem w141ug095_8 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 26 2 2845232 165242321 = (2845232, 165242321) := by decide +kernel
private theorem w141ug095_9 : pluckerChunk 144 46 46 20 190 32 23 cML_w141ug095 rIL_w141ug095 567 2 0 2845232 165242321 = (2845232, 165242321) := by decide +kernel
theorem w141ug095 : pluckerUGFast 144 46 46 20 190 32 = (2845232, 165242321) := by
  apply pluckerUGFast_of_chunk cMF_w141ug095 root_w141ug095 cm_w141ug095 rl_w141ug095
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w141ug095_8]
  exact w141ug095_9

theorem w141stats048 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel

private theorem w141rank048_0 : triRankChunk 74 31 31 13 70 32 0 = 270253 := by decide +kernel
private theorem w141rank048_1 : triRankChunk 74 31 31 13 32 0 270253 = 499146 := by decide +kernel
theorem w141rank048 : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w141rank048_0]
  exact w141rank048_1

private def cML_w141ug096 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug096 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250]
private theorem cMF_w141ug096 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w141ug096 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug096 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w141ug096 := by decide +kernel
private theorem rl_w141ug096 : buildRInf 12 266 200 1 = rIL_w141ug096 := by decide +kernel
private theorem w141ug096_0 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 137 0 0 = (134638, 1999346) := by decide +kernel
private theorem w141ug096_1 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 111 134638 1999346 = (551723, 11997743) := by decide +kernel
private theorem w141ug096_2 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 85 551723 11997743 = (805795, 24336238) := by decide +kernel
private theorem w141ug096_3 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 59 805795 24336238 = (883214, 29917565) := by decide +kernel
private theorem w141ug096_4 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 33 883214 29917565 = (883590, 29953216) := by decide +kernel
private theorem w141ug096_5 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 26 7 883590 29953216 = (883590, 29953216) := by decide +kernel
private theorem w141ug096_6 : pluckerChunk 101 31 31 13 132 12 16 cML_w141ug096 rIL_w141ug096 266 7 0 883590 29953216 = (883590, 29953216) := by decide +kernel
theorem w141ug096 : pluckerUGFast 101 31 31 13 132 12 = (883590, 29953216) := by
  apply pluckerUGFast_of_chunk cMF_w141ug096 root_w141ug096 cm_w141ug096 rl_w141ug096
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w141ug096_5]
  exact w141ug096_6

private def cML_w141ug097 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w141ug097 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256]
private theorem cMF_w141ug097 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w141ug097 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w141ug097 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w141ug097 := by decide +kernel
private theorem rl_w141ug097 : buildRInf 0 266 200 1 = rIL_w141ug097 := by decide +kernel
private theorem w141ug097_0 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 137 0 0 = (155386, 442070) := by decide +kernel
private theorem w141ug097_1 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 111 155386 442070 = (678713, 4918883) := by decide +kernel
private theorem w141ug097_2 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 85 678713 4918883 = (1070992, 16175440) := by decide +kernel
private theorem w141ug097_3 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 59 1070992 16175440 = (1283754, 27600207) := by decide +kernel
private theorem w141ug097_4 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 33 1283754 27600207 = (1333492, 31374117) := by decide +kernel
private theorem w141ug097_5 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 26 7 1333492 31374117 = (1333538, 31378628) := by decide +kernel
private theorem w141ug097_6 : pluckerChunk 101 31 31 13 132 0 16 cML_w141ug097 rIL_w141ug097 266 7 0 1333538 31378628 = (1333538, 31378628) := by decide +kernel
theorem w141ug097 : pluckerUGFast 101 31 31 13 132 0 = (1333538, 31378628) := by
  apply pluckerUGFast_of_chunk cMF_w141ug097 root_w141ug097 cm_w141ug097 rl_w141ug097
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w141ug097_5]
  exact w141ug097_6

theorem w141stats049 : triStatsFast 93 29 29 12 = (18603, 995124, 342849) := by decide +kernel

private theorem w141rank049_0 : triRankChunk 68 29 29 12 70 24 0 = 253480 := by decide +kernel
private theorem w141rank049_1 : triRankChunk 68 29 29 12 24 0 253480 = 369255 := by decide +kernel
theorem w141rank049 : triRankFastB 68 93 29 29 12 = 369255 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w141rank049_0]
  exact w141rank049_1


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug098 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w141ug098 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w141ug098 : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem root_w141ug098 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w141ug098 : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_w141ug098 := by decide +kernel
private theorem rl_w141ug098 : buildRInf 9 234 200 1 = rIL_w141ug098 := by decide +kernel
private theorem w141ug098_0 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 26 125 0 0 = (125993, 1493302) := by decide +kernel
private theorem w141ug098_1 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 26 99 125993 1493302 = (468075, 8993956) := by decide +kernel
private theorem w141ug098_2 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 26 73 468075 8993956 = (658369, 17885501) := by decide +kernel
private theorem w141ug098_3 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 26 47 658369 17885501 = (699984, 20756268) := by decide +kernel
private theorem w141ug098_4 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 26 21 699984 20756268 = (699984, 20756268) := by decide +kernel
private theorem w141ug098_5 : pluckerChunk 93 29 29 12 122 9 15 cML_w141ug098 rIL_w141ug098 234 21 0 699984 20756268 = (699984, 20756268) := by decide +kernel
theorem w141ug098 : pluckerUGFast 93 29 29 12 122 9 = (699984, 20756268) := by
  apply pluckerUGFast_of_chunk cMF_w141ug098 root_w141ug098 cm_w141ug098 rl_w141ug098
  rw [show 29 + 122 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w141ug098_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w141ug098_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug098_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug098_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug098_4]
  exact w141ug098_5

private def cML_w141ug099 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w141ug099 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_w141ug099 : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem root_w141ug099 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w141ug099 : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_w141ug099 := by decide +kernel
private theorem rl_w141ug099 : buildRInf 0 234 200 1 = rIL_w141ug099 := by decide +kernel
private theorem w141ug099_0 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 26 125 0 0 = (141554, 403150) := by decide +kernel
private theorem w141ug099_1 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 26 99 141554 403150 = (561544, 4356594) := by decide +kernel
private theorem w141ug099_2 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 26 73 561544 4356594 = (849968, 13237905) := by decide +kernel
private theorem w141ug099_3 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 26 47 849968 13237905 = (980674, 20458770) := by decide +kernel
private theorem w141ug099_4 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 26 21 980674 20458770 = (994588, 21510846) := by decide +kernel
private theorem w141ug099_5 : pluckerChunk 93 29 29 12 122 0 15 cML_w141ug099 rIL_w141ug099 234 21 0 994588 21510846 = (994588, 21510846) := by decide +kernel
theorem w141ug099 : pluckerUGFast 93 29 29 12 122 0 = (994588, 21510846) := by
  apply pluckerUGFast_of_chunk cMF_w141ug099 root_w141ug099 cm_w141ug099 rl_w141ug099
  rw [show 29 + 122 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w141ug099_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w141ug099_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug099_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug099_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug099_4]
  exact w141ug099_5

theorem w141stats050 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel

private theorem w141rank050_0 : triRankChunk 61 26 26 11 70 14 0 = 216055 := by decide +kernel
private theorem w141rank050_1 : triRankChunk 61 26 26 11 14 0 216055 = 244562 := by decide +kernel
theorem w141rank050 : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w141rank050_0]
  exact w141rank050_1

private def cML_w141ug100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w141ug100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188]
private theorem cMF_w141ug100 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w141ug100 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w141ug100 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w141ug100 := by decide +kernel
private theorem rl_w141ug100 : buildRInf 7 192 200 1 = rIL_w141ug100 := by decide +kernel
private theorem w141ug100_0 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 26 109 0 0 = (111957, 1104754) := by decide +kernel
private theorem w141ug100_1 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 26 83 111957 1104754 = (353114, 6339971) := by decide +kernel
private theorem w141ug100_2 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 26 57 353114 6339971 = (464915, 11526232) := by decide +kernel
private theorem w141ug100_3 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 26 31 464915 11526232 = (475268, 12219269) := by decide +kernel
private theorem w141ug100_4 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 26 5 475268 12219269 = (475268, 12219269) := by decide +kernel
private theorem w141ug100_5 : pluckerChunk 83 26 26 11 109 7 13 cML_w141ug100 rIL_w141ug100 192 5 0 475268 12219269 = (475268, 12219269) := by decide +kernel
theorem w141ug100 : pluckerUGFast 83 26 26 11 109 7 = (475268, 12219269) := by
  apply pluckerUGFast_of_chunk cMF_w141ug100 root_w141ug100 cm_w141ug100 rl_w141ug100
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w141ug100_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w141ug100_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w141ug100_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w141ug100_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w141ug100_4]
  exact w141ug100_5

private def cML_w141ug101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w141ug101 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem cMF_w141ug101 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w141ug101 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w141ug101 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w141ug101 := by decide +kernel
private theorem rl_w141ug101 : buildRInf 0 192 200 1 = rIL_w141ug101 := by decide +kernel
private theorem w141ug101_0 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 26 109 0 0 = (124049, 354482) := by decide +kernel
private theorem w141ug101_1 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 26 83 124049 354482 = (421111, 3618646) := by decide +kernel
private theorem w141ug101_2 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 26 57 421111 3618646 = (598301, 9605432) := by decide +kernel
private theorem w141ug101_3 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 26 31 598301 9605432 = (650539, 12562847) := by decide +kernel
private theorem w141ug101_4 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 26 5 650539 12562847 = (650945, 12594044) := by decide +kernel
private theorem w141ug101_5 : pluckerChunk 83 26 26 11 109 0 13 cML_w141ug101 rIL_w141ug101 192 5 0 650945 12594044 = (650945, 12594044) := by decide +kernel
theorem w141ug101 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk cMF_w141ug101 root_w141ug101 cm_w141ug101 rl_w141ug101
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w141ug101_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w141ug101_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w141ug101_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w141ug101_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w141ug101_4]
  exact w141ug101_5

theorem w141stats051 : triStatsFast 78 24 24 10 = (11055, 495110, 168465) := by decide +kernel

private theorem w141rank051_0 : triRankChunk 57 24 24 10 70 9 0 = 176271 := by decide +kernel
private theorem w141rank051_1 : triRankChunk 57 24 24 10 9 0 176271 = 184686 := by decide +kernel
theorem w141rank051 : triRankFastB 57 78 24 24 10 = 184686 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w141rank051_0]
  exact w141rank051_1

private def cML_w141ug102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w141ug102 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w141ug102 : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem root_w141ug102 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w141ug102 : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_w141ug102 := by decide +kernel
private theorem rl_w141ug102 : buildRInf 5 165 200 1 = rIL_w141ug102 := by decide +kernel
private theorem w141ug102_0 : pluckerChunk 78 24 24 10 102 5 12 cML_w141ug102 rIL_w141ug102 165 26 100 0 0 = (105482, 838252) := by decide +kernel
private theorem w141ug102_1 : pluckerChunk 78 24 24 10 102 5 12 cML_w141ug102 rIL_w141ug102 165 26 74 105482 838252 = (298597, 4870258) := by decide +kernel
private theorem w141ug102_2 : pluckerChunk 78 24 24 10 102 5 12 cML_w141ug102 rIL_w141ug102 165 26 48 298597 4870258 = (380601, 8574651) := by decide +kernel
private theorem w141ug102_3 : pluckerChunk 78 24 24 10 102 5 12 cML_w141ug102 rIL_w141ug102 165 26 22 380601 8574651 = (385277, 8879639) := by decide +kernel
private theorem w141ug102_4 : pluckerChunk 78 24 24 10 102 5 12 cML_w141ug102 rIL_w141ug102 165 22 0 385277 8879639 = (385277, 8879639) := by decide +kernel
theorem w141ug102 : pluckerUGFast 78 24 24 10 102 5 = (385277, 8879639) := by
  apply pluckerUGFast_of_chunk cMF_w141ug102 root_w141ug102 cm_w141ug102 rl_w141ug102
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug102_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug102_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug102_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug102_3]
  exact w141ug102_4

private def cML_w141ug103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w141ug103 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w141ug103 : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem root_w141ug103 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w141ug103 : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_w141ug103 := by decide +kernel
private theorem rl_w141ug103 : buildRInf 0 165 200 1 = rIL_w141ug103 := by decide +kernel
private theorem w141ug103_0 : pluckerChunk 78 24 24 10 102 0 12 cML_w141ug103 rIL_w141ug103 165 26 100 0 0 = (114100, 330031) := by decide +kernel
private theorem w141ug103_1 : pluckerChunk 78 24 24 10 102 0 12 cML_w141ug103 rIL_w141ug103 165 26 74 114100 330031 = (345354, 3194510) := by decide +kernel
private theorem w141ug103_2 : pluckerChunk 78 24 24 10 102 0 12 cML_w141ug103 rIL_w141ug103 165 26 48 345354 3194510 = (470401, 7668876) := by decide +kernel
private theorem w141ug103_3 : pluckerChunk 78 24 24 10 102 0 12 cML_w141ug103 rIL_w141ug103 165 26 22 470401 7668876 = (494915, 9068902) := by decide +kernel
private theorem w141ug103_4 : pluckerChunk 78 24 24 10 102 0 12 cML_w141ug103 rIL_w141ug103 165 22 0 494915 9068902 = (494915, 9068902) := by decide +kernel
theorem w141ug103 : pluckerUGFast 78 24 24 10 102 0 = (494915, 9068902) := by
  apply pluckerUGFast_of_chunk cMF_w141ug103 root_w141ug103 cm_w141ug103 rl_w141ug103
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug103_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug103_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug103_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug103_3]
  exact w141ug103_4

theorem w141stats052 : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel

private theorem w141rank052_0 : triRankChunk 54 22 22 9 70 5 0 = 140714 := by decide +kernel
private theorem w141rank052_1 : triRankChunk 54 22 22 9 5 0 140714 = 142499 := by decide +kernel
theorem w141rank052 : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w141rank052_0]
  exact w141rank052_1

private def cML_w141ug104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug104 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_w141ug104 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_w141ug104 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug104 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_w141ug104 := by decide +kernel
private theorem rl_w141ug104 : buildRInf 4 140 200 1 = rIL_w141ug104 := by decide +kernel
private theorem w141ug104_0 : pluckerChunk 74 22 22 9 96 4 11 cML_w141ug104 rIL_w141ug104 140 26 92 0 0 = (96341, 692464) := by decide +kernel
private theorem w141ug104_1 : pluckerChunk 74 22 22 9 96 4 11 cML_w141ug104 rIL_w141ug104 140 26 66 96341 692464 = (247290, 3904388) := by decide +kernel
private theorem w141ug104_2 : pluckerChunk 74 22 22 9 96 4 11 cML_w141ug104 rIL_w141ug104 140 26 40 247290 3904388 = (304039, 6464164) := by decide +kernel
private theorem w141ug104_3 : pluckerChunk 74 22 22 9 96 4 11 cML_w141ug104 rIL_w141ug104 140 26 14 304039 6464164 = (305514, 6559879) := by decide +kernel
private theorem w141ug104_4 : pluckerChunk 74 22 22 9 96 4 11 cML_w141ug104 rIL_w141ug104 140 14 0 305514 6559879 = (305514, 6559879) := by decide +kernel
theorem w141ug104 : pluckerUGFast 74 22 22 9 96 4 = (305514, 6559879) := by
  apply pluckerUGFast_of_chunk cMF_w141ug104 root_w141ug104 cm_w141ug104 rl_w141ug104
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w141ug104_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w141ug104_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w141ug104_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w141ug104_3]
  exact w141ug104_4


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug105 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_w141ug105 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_w141ug105 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug105 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_w141ug105 := by decide +kernel
private theorem rl_w141ug105 : buildRInf 0 140 200 1 = rIL_w141ug105 := by decide +kernel
private theorem w141ug105_0 : pluckerChunk 74 22 22 9 96 0 11 cML_w141ug105 rIL_w141ug105 140 26 92 0 0 = (103205, 310059) := by decide +kernel
private theorem w141ug105_1 : pluckerChunk 74 22 22 9 96 0 11 cML_w141ug105 rIL_w141ug105 140 26 66 103205 310059 = (281945, 2806496) := by decide +kernel
private theorem w141ug105_2 : pluckerChunk 74 22 22 9 96 0 11 cML_w141ug105 rIL_w141ug105 140 26 40 281945 2806496 = (368588, 6072601) := by decide +kernel
private theorem w141ug105_3 : pluckerChunk 74 22 22 9 96 0 11 cML_w141ug105 rIL_w141ug105 140 26 14 368588 6072601 = (378899, 6668706) := by decide +kernel
private theorem w141ug105_4 : pluckerChunk 74 22 22 9 96 0 11 cML_w141ug105 rIL_w141ug105 140 14 0 378899 6668706 = (378899, 6668706) := by decide +kernel
theorem w141ug105 : pluckerUGFast 74 22 22 9 96 0 = (378899, 6668706) := by
  apply pluckerUGFast_of_chunk cMF_w141ug105 root_w141ug105 cm_w141ug105 rl_w141ug105
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w141ug105_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w141ug105_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w141ug105_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w141ug105_3]
  exact w141ug105_4

private def cML_w141ug106 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w141ug106 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w141ug106 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w141ug106 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w141ug106 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w141ug106 := by decide +kernel
private theorem rl_w141ug106 : buildRInf 3 126 200 1 = rIL_w141ug106 := by decide +kernel
private theorem w141ug106_0 : pluckerChunk 71 21 21 8 92 3 11 cML_w141ug106 rIL_w141ug106 126 26 87 0 0 = (89399, 568596) := by decide +kernel
private theorem w141ug106_1 : pluckerChunk 71 21 21 8 92 3 11 cML_w141ug106 rIL_w141ug106 126 26 61 89399 568596 = (218520, 3247131) := by decide +kernel
private theorem w141ug106_2 : pluckerChunk 71 21 21 8 92 3 11 cML_w141ug106 rIL_w141ug106 126 26 35 218520 3247131 = (263197, 5221054) := by decide +kernel
private theorem w141ug106_3 : pluckerChunk 71 21 21 8 92 3 11 cML_w141ug106 rIL_w141ug106 126 26 9 263197 5221054 = (263823, 5261111) := by decide +kernel
private theorem w141ug106_4 : pluckerChunk 71 21 21 8 92 3 11 cML_w141ug106 rIL_w141ug106 126 9 0 263823 5261111 = (263823, 5261111) := by decide +kernel
theorem w141ug106 : pluckerUGFast 71 21 21 8 92 3 = (263823, 5261111) := by
  apply pluckerUGFast_of_chunk cMF_w141ug106 root_w141ug106 cm_w141ug106 rl_w141ug106
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w141ug106_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w141ug106_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w141ug106_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w141ug106_3]
  exact w141ug106_4

theorem w141stats053 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel

private theorem w141rank053_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
theorem w141rank053 : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact w141rank053_0

private def cML_w141ug107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w141ug107 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_w141ug107 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w141ug107 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w141ug107 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w141ug107 := by decide +kernel
private theorem rl_w141ug107 : buildRInf 2 117 200 1 = rIL_w141ug107 := by decide +kernel
private theorem w141ug107_0 : pluckerChunk 64 20 20 8 84 2 10 cML_w141ug107 rIL_w141ug107 117 26 78 0 0 = (77936, 423176) := by decide +kernel
private theorem w141ug107_1 : pluckerChunk 64 20 20 8 84 2 10 cML_w141ug107 rIL_w141ug107 117 26 52 77936 423176 = (180614, 2439604) := by decide +kernel
private theorem w141ug107_2 : pluckerChunk 64 20 20 8 84 2 10 cML_w141ug107 rIL_w141ug107 117 26 26 180614 2439604 = (207148, 3547119) := by decide +kernel
private theorem w141ug107_3 : pluckerChunk 64 20 20 8 84 2 10 cML_w141ug107 rIL_w141ug107 117 26 0 207148 3547119 = (207153, 3547434) := by decide +kernel
theorem w141ug107 : pluckerUGFast 64 20 20 8 84 2 = (207153, 3547434) := by
  apply pluckerUGFast_of_chunk cMF_w141ug107 root_w141ug107 cm_w141ug107 rl_w141ug107
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w141ug107_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w141ug107_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w141ug107_2]
  exact w141ug107_3

private def cML_w141ug108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w141ug108 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w141ug108 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w141ug108 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w141ug108 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w141ug108 := by decide +kernel
private theorem rl_w141ug108 : buildRInf 0 117 200 1 = rIL_w141ug108 := by decide +kernel
private theorem w141ug108_0 : pluckerChunk 64 20 20 8 84 0 10 cML_w141ug108 rIL_w141ug108 117 26 78 0 0 = (81373, 260469) := by decide +kernel
private theorem w141ug108_1 : pluckerChunk 64 20 20 8 84 0 10 cML_w141ug108 rIL_w141ug108 117 26 52 81373 260469 = (197336, 2061024) := by decide +kernel
private theorem w141ug108_2 : pluckerChunk 64 20 20 8 84 0 10 cML_w141ug108 rIL_w141ug108 117 26 26 197336 2061024 = (236241, 3548919) := by decide +kernel
private theorem w141ug108_3 : pluckerChunk 64 20 20 8 84 0 10 cML_w141ug108 rIL_w141ug108 117 26 0 236241 3548919 = (236727, 3576883) := by decide +kernel
theorem w141ug108 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk cMF_w141ug108 root_w141ug108 cm_w141ug108 rl_w141ug108
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w141ug108_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w141ug108_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w141ug108_2]
  exact w141ug108_3

theorem w141stats054 : triStatsFast 63 19 19 8 = (5886, 212364, 70914) := by decide +kernel

private theorem w141rank054_0 : triRankChunk 46 19 19 8 64 0 0 = 79829 := by decide +kernel
theorem w141rank054 : triRankFastB 46 63 19 19 8 = 79829 := by
  apply triRankFastB_of_chunk
  exact w141rank054_0

private def cML_w141ug109 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w141ug109 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w141ug109 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem root_w141ug109 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w141ug109 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_w141ug109 := by decide +kernel
private theorem rl_w141ug109 : buildRInf 1 108 200 1 = rIL_w141ug109 := by decide +kernel
private theorem w141ug109_0 : pluckerChunk 63 19 19 8 82 1 10 cML_w141ug109 rIL_w141ug109 108 26 75 0 0 = (75531, 336540) := by decide +kernel
private theorem w141ug109_1 : pluckerChunk 63 19 19 8 82 1 10 cML_w141ug109 rIL_w141ug109 108 26 49 75531 336540 = (171849, 2126134) := by decide +kernel
private theorem w141ug109_2 : pluckerChunk 63 19 19 8 82 1 10 cML_w141ug109 rIL_w141ug109 108 26 23 171849 2126134 = (197681, 3178273) := by decide +kernel
private theorem w141ug109_3 : pluckerChunk 63 19 19 8 82 1 10 cML_w141ug109 rIL_w141ug109 108 23 0 197681 3178273 = (197694, 3179070) := by decide +kernel
theorem w141ug109 : pluckerUGFast 63 19 19 8 82 1 = (197694, 3179070) := by
  apply pluckerUGFast_of_chunk cMF_w141ug109 root_w141ug109 cm_w141ug109 rl_w141ug109
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug109_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug109_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug109_2]
  exact w141ug109_3

private def cML_w141ug110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w141ug110 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w141ug110 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem root_w141ug110 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w141ug110 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_w141ug110 := by decide +kernel
private theorem rl_w141ug110 : buildRInf 0 108 200 1 = rIL_w141ug110 := by decide +kernel
private theorem w141ug110_0 : pluckerChunk 63 19 19 8 82 0 10 cML_w141ug110 rIL_w141ug110 108 26 75 0 0 = (77257, 255066) := by decide +kernel
private theorem w141ug110_1 : pluckerChunk 63 19 19 8 82 0 10 cML_w141ug110 rIL_w141ug110 108 26 49 77257 255066 = (180241, 1938733) := by decide +kernel
private theorem w141ug110_2 : pluckerChunk 63 19 19 8 82 0 10 cML_w141ug110 rIL_w141ug110 108 26 23 180241 1938733 = (212135, 3179185) := by decide +kernel
private theorem w141ug110_3 : pluckerChunk 63 19 19 8 82 0 10 cML_w141ug110 rIL_w141ug110 108 23 0 212135 3179185 = (212311, 3189456) := by decide +kernel
theorem w141ug110 : pluckerUGFast 63 19 19 8 82 0 = (212311, 3189456) := by
  apply pluckerUGFast_of_chunk cMF_w141ug110 root_w141ug110 cm_w141ug110 rl_w141ug110
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w141ug110_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w141ug110_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w141ug110_2]
  exact w141ug110_3

theorem w141stats055 : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel

private theorem w141rank055_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
theorem w141rank055 : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact w141rank055_0

private def cML_w141ug111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w141ug111 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_w141ug111 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w141ug111 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w141ug111 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w141ug111 := by decide +kernel
private theorem rl_w141ug111 : buildRInf 1 104 200 1 = rIL_w141ug111 := by decide +kernel
private theorem w141ug111_0 : pluckerChunk 64 19 19 7 83 1 10 cML_w141ug111 rIL_w141ug111 104 26 76 0 0 = (75127, 341739) := by decide +kernel
private theorem w141ug111_1 : pluckerChunk 64 19 19 7 83 1 10 cML_w141ug111 rIL_w141ug111 104 26 50 75127 341739 = (169930, 2131252) := by decide +kernel
private theorem w141ug111_2 : pluckerChunk 64 19 19 7 83 1 10 cML_w141ug111 rIL_w141ug111 104 26 24 169930 2131252 = (196455, 3225209) := by decide +kernel
private theorem w141ug111_3 : pluckerChunk 64 19 19 7 83 1 10 cML_w141ug111 rIL_w141ug111 104 24 0 196455 3225209 = (196486, 3227116) := by decide +kernel
theorem w141ug111 : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := by
  apply pluckerUGFast_of_chunk cMF_w141ug111 root_w141ug111 cm_w141ug111 rl_w141ug111
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug111_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug111_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug111_2]
  exact w141ug111_3


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w141ug112 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w141ug112 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w141ug112 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w141ug112 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w141ug112 := by decide +kernel
private theorem rl_w141ug112 : buildRInf 0 104 200 1 = rIL_w141ug112 := by decide +kernel
private theorem w141ug112_0 : pluckerChunk 64 19 19 7 83 0 10 cML_w141ug112 rIL_w141ug112 104 26 76 0 0 = (76838, 259485) := by decide +kernel
private theorem w141ug112_1 : pluckerChunk 64 19 19 7 83 0 10 cML_w141ug112 rIL_w141ug112 104 26 50 76838 259485 = (178033, 1944020) := by decide +kernel
private theorem w141ug112_2 : pluckerChunk 64 19 19 7 83 0 10 cML_w141ug112 rIL_w141ug112 104 26 24 178033 1944020 = (210503, 3222656) := by decide +kernel
private theorem w141ug112_3 : pluckerChunk 64 19 19 7 83 0 10 cML_w141ug112 rIL_w141ug112 104 24 0 210503 3222656 = (210752, 3237297) := by decide +kernel
theorem w141ug112 : pluckerUGFast 64 19 19 7 83 0 = (210752, 3237297) := by
  apply pluckerUGFast_of_chunk cMF_w141ug112 root_w141ug112 cm_w141ug112 rl_w141ug112
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug112_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug112_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug112_2]
  exact w141ug112_3

theorem w141stats056 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel

private theorem w141rank056_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
theorem w141rank056 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact w141rank056_0

private def cML_w141ug113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w141ug113 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w141ug113 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w141ug113 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w141ug113 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w141ug113 := by decide +kernel
private theorem rl_w141ug113 : buildRInf 1 96 200 1 = rIL_w141ug113 := by decide +kernel
private theorem w141ug113_0 : pluckerChunk 60 18 18 7 78 1 9 cML_w141ug113 rIL_w141ug113 96 26 70 0 0 = (66835, 314362) := by decide +kernel
private theorem w141ug113_1 : pluckerChunk 60 18 18 7 78 1 9 cML_w141ug113 rIL_w141ug113 96 26 44 66835 314362 = (143176, 1809293) := by decide +kernel
private theorem w141ug113_2 : pluckerChunk 60 18 18 7 78 1 9 cML_w141ug113 rIL_w141ug113 96 26 18 143176 1809293 = (158976, 2454306) := by decide +kernel
private theorem w141ug113_3 : pluckerChunk 60 18 18 7 78 1 9 cML_w141ug113 rIL_w141ug113 96 18 0 158976 2454306 = (158976, 2454306) := by decide +kernel
theorem w141ug113 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk cMF_w141ug113 root_w141ug113 cm_w141ug113 rl_w141ug113
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug113_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug113_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug113_2]
  exact w141ug113_3

private def cML_w141ug114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w141ug114 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w141ug114 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w141ug114 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w141ug114 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w141ug114 := by decide +kernel
private theorem rl_w141ug114 : buildRInf 0 96 200 1 = rIL_w141ug114 := by decide +kernel
private theorem w141ug114_0 : pluckerChunk 60 18 18 7 78 0 9 cML_w141ug114 rIL_w141ug114 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem w141ug114_1 : pluckerChunk 60 18 18 7 78 0 9 cML_w141ug114 rIL_w141ug114 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem w141ug114_2 : pluckerChunk 60 18 18 7 78 0 9 cML_w141ug114 rIL_w141ug114 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem w141ug114_3 : pluckerChunk 60 18 18 7 78 0 9 cML_w141ug114 rIL_w141ug114 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
theorem w141ug114 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_w141ug114 root_w141ug114 cm_w141ug114 rl_w141ug114
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug114_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug114_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug114_2]
  exact w141ug114_3

theorem w141stats057 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := by decide +kernel

private theorem w141rank057_0 : triRankChunk 43 17 17 7 60 0 0 = 57832 := by decide +kernel
theorem w141rank057 : triRankFastB 43 59 17 17 7 = 57832 := by
  apply triRankFastB_of_chunk
  exact w141rank057_0

private def cML_w141ug115 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w141ug115 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w141ug115 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem root_w141ug115 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w141ug115 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_w141ug115 := by decide +kernel
private theorem rl_w141ug115 : buildRInf 1 88 200 1 = rIL_w141ug115 := by decide +kernel
private theorem w141ug115_0 : pluckerChunk 59 17 17 7 76 1 9 cML_w141ug115 rIL_w141ug115 88 26 67 0 0 = (62544, 306398) := by decide +kernel
private theorem w141ug115_1 : pluckerChunk 59 17 17 7 76 1 9 cML_w141ug115 rIL_w141ug115 88 26 41 62544 306398 = (129068, 1668326) := by decide +kernel
private theorem w141ug115_2 : pluckerChunk 59 17 17 7 76 1 9 cML_w141ug115 rIL_w141ug115 88 26 15 129068 1668326 = (141200, 2169628) := by decide +kernel
private theorem w141ug115_3 : pluckerChunk 59 17 17 7 76 1 9 cML_w141ug115 rIL_w141ug115 88 15 0 141200 2169628 = (141200, 2169628) := by decide +kernel
theorem w141ug115 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := by
  apply pluckerUGFast_of_chunk cMF_w141ug115 root_w141ug115 cm_w141ug115 rl_w141ug115
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w141ug115_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w141ug115_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w141ug115_2]
  exact w141ug115_3

private def cML_w141ug116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w141ug116 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w141ug116 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem root_w141ug116 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w141ug116 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_w141ug116 := by decide +kernel
private theorem rl_w141ug116 : buildRInf 0 88 200 1 = rIL_w141ug116 := by decide +kernel
private theorem w141ug116_0 : pluckerChunk 59 17 17 7 76 0 9 cML_w141ug116 rIL_w141ug116 88 26 67 0 0 = (64254, 233737) := by decide +kernel
private theorem w141ug116_1 : pluckerChunk 59 17 17 7 76 0 9 cML_w141ug116 rIL_w141ug116 88 26 41 64254 233737 = (136274, 1545372) := by decide +kernel
private theorem w141ug116_2 : pluckerChunk 59 17 17 7 76 0 9 cML_w141ug116 rIL_w141ug116 88 26 15 136274 1545372 = (152234, 2177049) := by decide +kernel
private theorem w141ug116_3 : pluckerChunk 59 17 17 7 76 0 9 cML_w141ug116 rIL_w141ug116 88 15 0 152234 2177049 = (152234, 2177049) := by decide +kernel
theorem w141ug116 : pluckerUGFast 59 17 17 7 76 0 = (152234, 2177049) := by
  apply pluckerUGFast_of_chunk cMF_w141ug116 root_w141ug116 cm_w141ug116 rl_w141ug116
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w141ug116_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w141ug116_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w141ug116_2]
  exact w141ug116_3

theorem w141stats058 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := by decide +kernel

private theorem w141rank058_0 : triRankChunk 46 18 18 6 64 0 0 = 68600 := by decide +kernel
theorem w141rank058 : triRankFastB 46 63 18 18 6 = 68600 := by
  apply triRankFastB_of_chunk
  exact w141rank058_0

private def cML_w141ug117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_w141ug117 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w141ug117 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_w141ug117 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_w141ug117 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_w141ug117 := by decide +kernel
private theorem rl_w141ug117 : buildRInf 1 91 200 1 = rIL_w141ug117 := by decide +kernel
private theorem w141ug117_0 : pluckerChunk 63 18 18 6 81 1 9 cML_w141ug117 rIL_w141ug117 91 26 73 0 0 = (68272, 330530) := by decide +kernel
private theorem w141ug117_1 : pluckerChunk 63 18 18 6 81 1 9 cML_w141ug117 rIL_w141ug117 91 26 47 68272 330530 = (146979, 1910416) := by decide +kernel
private theorem w141ug117_2 : pluckerChunk 63 18 18 6 81 1 9 cML_w141ug117 rIL_w141ug117 91 26 21 146979 1910416 = (166532, 2732166) := by decide +kernel
private theorem w141ug117_3 : pluckerChunk 63 18 18 6 81 1 9 cML_w141ug117 rIL_w141ug117 91 21 0 166532 2732166 = (166532, 2732166) := by decide +kernel
theorem w141ug117 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := by
  apply pluckerUGFast_of_chunk cMF_w141ug117 root_w141ug117 cm_w141ug117 rl_w141ug117
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug117_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug117_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug117_2]
  exact w141ug117_3

private def cML_w141ug118 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_w141ug118 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w141ug118 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_w141ug118 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_w141ug118 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_w141ug118 := by decide +kernel
private theorem rl_w141ug118 : buildRInf 0 91 200 1 = rIL_w141ug118 := by decide +kernel
private theorem w141ug118_0 : pluckerChunk 63 18 18 6 81 0 9 cML_w141ug118 rIL_w141ug118 91 26 73 0 0 = (69944, 252596) := by decide +kernel
private theorem w141ug118_1 : pluckerChunk 63 18 18 6 81 0 9 cML_w141ug118 rIL_w141ug118 91 26 47 69944 252596 = (154259, 1755771) := by decide +kernel
private theorem w141ug118_2 : pluckerChunk 63 18 18 6 81 0 9 cML_w141ug118 rIL_w141ug118 91 26 21 154259 1755771 = (178652, 2738150) := by decide +kernel
private theorem w141ug118_3 : pluckerChunk 63 18 18 6 81 0 9 cML_w141ug118 rIL_w141ug118 91 21 0 178652 2738150 = (178694, 2740680) := by decide +kernel
theorem w141ug118 : pluckerUGFast 63 18 18 6 81 0 = (178694, 2740680) := by
  apply pluckerUGFast_of_chunk cMF_w141ug118 root_w141ug118 cm_w141ug118 rl_w141ug118
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w141ug118_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w141ug118_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w141ug118_2]
  exact w141ug118_3


end Koala7039.Projection

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w141stats059 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := by decide +kernel

private theorem w141rank059_0 : triRankChunk 45 17 17 6 63 0 0 = 61306 := by decide +kernel
theorem w141rank059 : triRankFastB 45 62 17 17 6 = 61306 := by
  apply triRankFastB_of_chunk
  exact w141rank059_0

private def cML_w141ug119 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w141ug119 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_w141ug119 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_w141ug119 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w141ug119 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_w141ug119 := by decide +kernel
private theorem rl_w141ug119 : buildRInf 1 84 200 1 = rIL_w141ug119 := by decide +kernel
private theorem w141ug119_0 : pluckerChunk 62 17 17 6 79 1 9 cML_w141ug119 rIL_w141ug119 84 26 70 0 0 = (64255, 322703) := by decide +kernel
private theorem w141ug119_1 : pluckerChunk 62 17 17 6 79 1 9 cML_w141ug119 rIL_w141ug119 84 26 44 64255 322703 = (133723, 1776536) := by decide +kernel
private theorem w141ug119_2 : pluckerChunk 62 17 17 6 79 1 9 cML_w141ug119 rIL_w141ug119 84 26 18 133723 1776536 = (149274, 2437113) := by decide +kernel
private theorem w141ug119_3 : pluckerChunk 62 17 17 6 79 1 9 cML_w141ug119 rIL_w141ug119 84 18 0 149274 2437113 = (149274, 2437113) := by decide +kernel
theorem w141ug119 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := by
  apply pluckerUGFast_of_chunk cMF_w141ug119 root_w141ug119 cm_w141ug119 rl_w141ug119
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug119_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug119_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug119_2]
  exact w141ug119_3

private def cML_w141ug120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w141ug120 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w141ug120 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_w141ug120 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w141ug120 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_w141ug120 := by decide +kernel
private theorem rl_w141ug120 : buildRInf 0 84 200 1 = rIL_w141ug120 := by decide +kernel
private theorem w141ug120_0 : pluckerChunk 62 17 17 6 79 0 9 cML_w141ug120 rIL_w141ug120 84 26 70 0 0 = (65926, 246980) := by decide +kernel
private theorem w141ug120_1 : pluckerChunk 62 17 17 6 79 0 9 cML_w141ug120 rIL_w141ug120 84 26 44 65926 246980 = (140608, 1640547) := by decide +kernel
private theorem w141ug120_2 : pluckerChunk 62 17 17 6 79 0 9 cML_w141ug120 rIL_w141ug120 84 26 18 140608 1640547 = (160342, 2444874) := by decide +kernel
private theorem w141ug120_3 : pluckerChunk 62 17 17 6 79 0 9 cML_w141ug120 rIL_w141ug120 84 18 0 160342 2444874 = (160345, 2445058) := by decide +kernel
theorem w141ug120 : pluckerUGFast 62 17 17 6 79 0 = (160345, 2445058) := by
  apply pluckerUGFast_of_chunk cMF_w141ug120 root_w141ug120 cm_w141ug120 rl_w141ug120
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w141ug120_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w141ug120_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w141ug120_2]
  exact w141ug120_3

theorem w141stats060 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel

private theorem w141rank060_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
theorem w141rank060 : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact w141rank060_0

private def cML_w141ug121 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w141ug121 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w141ug121 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w141ug121 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w141ug121 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w141ug121 := by decide +kernel
private theorem rl_w141ug121 : buildRInf 0 84 200 1 = rIL_w141ug121 := by decide +kernel
private theorem w141ug121_0 : pluckerChunk 59 17 17 6 76 0 9 cML_w141ug121 rIL_w141ug121 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem w141ug121_1 : pluckerChunk 59 17 17 6 76 0 9 cML_w141ug121 rIL_w141ug121 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem w141ug121_2 : pluckerChunk 59 17 17 6 76 0 9 cML_w141ug121 rIL_w141ug121 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem w141ug121_3 : pluckerChunk 59 17 17 6 76 0 9 cML_w141ug121 rIL_w141ug121 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
theorem w141ug121 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_w141ug121 root_w141ug121 cm_w141ug121 rl_w141ug121
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w141ug121_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w141ug121_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w141ug121_2]
  exact w141ug121_3

theorem w141stats061 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := by decide +kernel

private theorem w141rank061_0 : triRankChunk 41 16 16 6 57 0 0 = 46312 := by decide +kernel
theorem w141rank061 : triRankFastB 41 56 16 16 6 = 46312 := by
  apply triRankFastB_of_chunk
  exact w141rank061_0

private def cML_w141ug122 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w141ug122 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w141ug122 : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem root_w141ug122 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w141ug122 : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_w141ug122 := by decide +kernel
private theorem rl_w141ug122 : buildRInf 0 77 200 1 = rIL_w141ug122 := by decide +kernel
private theorem w141ug122_0 : pluckerChunk 56 16 16 6 72 0 8 cML_w141ug122 rIL_w141ug122 77 26 62 0 0 = (55573, 216999) := by decide +kernel
private theorem w141ug122_1 : pluckerChunk 56 16 16 6 72 0 8 cML_w141ug122 rIL_w141ug122 77 26 36 55573 216999 = (111050, 1283447) := by decide +kernel
private theorem w141ug122_2 : pluckerChunk 56 16 16 6 72 0 8 cML_w141ug122 rIL_w141ug122 77 26 10 111050 1283447 = (120056, 1640843) := by decide +kernel
private theorem w141ug122_3 : pluckerChunk 56 16 16 6 72 0 8 cML_w141ug122 rIL_w141ug122 77 10 0 120056 1640843 = (120056, 1640843) := by decide +kernel
theorem w141ug122 : pluckerUGFast 56 16 16 6 72 0 = (120056, 1640843) := by
  apply pluckerUGFast_of_chunk cMF_w141ug122 root_w141ug122 cm_w141ug122 rl_w141ug122
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug122_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug122_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug122_2]
  exact w141ug122_3

theorem w141stats062 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel

private theorem w141rank062_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
theorem w141rank062 : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact w141rank062_0

private def cML_w141ug123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w141ug123 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w141ug123 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w141ug123 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w141ug123 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w141ug123 := by decide +kernel
private theorem rl_w141ug123 : buildRInf 0 77 200 1 = rIL_w141ug123 := by decide +kernel
private theorem w141ug123_0 : pluckerChunk 53 16 16 6 69 0 8 cML_w141ug123 rIL_w141ug123 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem w141ug123_1 : pluckerChunk 53 16 16 6 69 0 8 cML_w141ug123 rIL_w141ug123 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem w141ug123_2 : pluckerChunk 53 16 16 6 69 0 8 cML_w141ug123 rIL_w141ug123 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem w141ug123_3 : pluckerChunk 53 16 16 6 69 0 8 cML_w141ug123 rIL_w141ug123 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
theorem w141ug123 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_w141ug123 root_w141ug123 cm_w141ug123 rl_w141ug123
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w141ug123_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w141ug123_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w141ug123_2]
  exact w141ug123_3


end Koala7039.Projection

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w141stats063 : triStatsFast 58 16 16 5 = (3672, 120642, 35703) := by decide +kernel

private theorem w141rank063_0 : triRankChunk 42 16 16 5 59 0 0 = 45825 := by decide +kernel
theorem w141rank063 : triRankFastB 42 58 16 16 5 = 45825 := by
  apply triRankFastB_of_chunk
  exact w141rank063_0

private def cML_w141ug124 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_w141ug124 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w141ug124 : cFastB 16 16 5 74 16 16 = 72 := by decide +kernel
private theorem root_w141ug124 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_w141ug124 : buildCMid 16 16 5 74 (nmin (58 + 1) 16) 0 = cML_w141ug124 := by decide +kernel
private theorem rl_w141ug124 : buildRInf 0 72 200 1 = rIL_w141ug124 := by decide +kernel
private theorem w141ug124_0 : pluckerChunk 58 16 16 5 74 0 8 cML_w141ug124 rIL_w141ug124 72 26 64 0 0 = (54982, 223405) := by decide +kernel
private theorem w141ug124_1 : pluckerChunk 58 16 16 5 74 0 8 cML_w141ug124 rIL_w141ug124 72 26 38 54982 223405 = (109863, 1307911) := by decide +kernel
private theorem w141ug124_2 : pluckerChunk 58 16 16 5 74 0 8 cML_w141ug124 rIL_w141ug124 72 26 12 109863 1307911 = (120027, 1721140) := by decide +kernel
private theorem w141ug124_3 : pluckerChunk 58 16 16 5 74 0 8 cML_w141ug124 rIL_w141ug124 72 12 0 120027 1721140 = (120027, 1721140) := by decide +kernel
theorem w141ug124 : pluckerUGFast 58 16 16 5 74 0 = (120027, 1721140) := by
  apply pluckerUGFast_of_chunk cMF_w141ug124 root_w141ug124 cm_w141ug124 rl_w141ug124
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w141ug124_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w141ug124_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w141ug124_2]
  exact w141ug124_3

theorem w141stats064 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel

private theorem w141rank064_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
theorem w141rank064 : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact w141rank064_0

private def cML_w141ug125 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w141ug125 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w141ug125 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_w141ug125 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w141ug125 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_w141ug125 := by decide +kernel
private theorem rl_w141ug125 : buildRInf 0 66 200 1 = rIL_w141ug125 := by decide +kernel
private theorem w141ug125_0 : pluckerChunk 55 15 15 5 70 0 8 cML_w141ug125 rIL_w141ug125 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem w141ug125_1 : pluckerChunk 55 15 15 5 70 0 8 cML_w141ug125 rIL_w141ug125 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem w141ug125_2 : pluckerChunk 55 15 15 5 70 0 8 cML_w141ug125 rIL_w141ug125 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem w141ug125_3 : pluckerChunk 55 15 15 5 70 0 8 cML_w141ug125 rIL_w141ug125 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
theorem w141ug125 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_w141ug125 root_w141ug125 cm_w141ug125 rl_w141ug125
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w141ug125_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w141ug125_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w141ug125_2]
  exact w141ug125_3

theorem w141stats065 : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel

private theorem w141rank065_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem w141rank065_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
theorem w141rank065 : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w141rank065_0]
  exact w141rank065_1

private def cML_w141ug126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w141ug126 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_w141ug126 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w141ug126 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w141ug126 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w141ug126 := by decide +kernel
private theorem rl_w141ug126 : buildRInf 19 216 200 1 = rIL_w141ug126 := by decide +kernel
private theorem w141ug126_0 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem w141ug126_1 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem w141ug126_2 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem w141ug126_3 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem w141ug126_4 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem w141ug126_5 : pluckerChunk 96 28 28 11 124 19 14 cML_w141ug126 rIL_w141ug126 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
theorem w141ug126 : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_w141ug126 root_w141ug126 cm_w141ug126 rl_w141ug126
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w141ug126_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug126_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug126_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug126_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug126_4]
  exact w141ug126_5

private def cML_w141ug127 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w141ug127 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem cMF_w141ug127 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w141ug127 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w141ug127 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w141ug127 := by decide +kernel
private theorem rl_w141ug127 : buildRInf 0 216 200 1 = rIL_w141ug127 := by decide +kernel
private theorem w141ug127_0 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 26 126 0 0 = (146487, 417727) := by decide +kernel
private theorem w141ug127_1 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 26 100 146487 417727 = (552233, 4491284) := by decide +kernel
private theorem w141ug127_2 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 26 74 552233 4491284 = (830864, 13452235) := by decide +kernel
private theorem w141ug127_3 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 26 48 830864 13452235 = (963620, 20995635) := by decide +kernel
private theorem w141ug127_4 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 26 22 963620 20995635 = (980815, 22327156) := by decide +kernel
private theorem w141ug127_5 : pluckerChunk 96 28 28 11 124 0 14 cML_w141ug127 rIL_w141ug127 216 22 0 980815 22327156 = (980815, 22327156) := by decide +kernel
theorem w141ug127 : pluckerUGFast 96 28 28 11 124 0 = (980815, 22327156) := by
  apply pluckerUGFast_of_chunk cMF_w141ug127 root_w141ug127 cm_w141ug127 rl_w141ug127
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w141ug127_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w141ug127_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w141ug127_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w141ug127_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w141ug127_4]
  exact w141ug127_5

private def cML_w141ug128 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w141ug128 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w141ug128 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w141ug128 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w141ug128 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w141ug128 := by decide +kernel
private theorem rl_w141ug128 : buildRInf 0 108 200 1 = rIL_w141ug128 := by decide +kernel
private theorem w141ug128_0 : pluckerChunk 64 19 19 8 83 0 10 cML_w141ug128 rIL_w141ug128 108 26 76 0 0 = (78727, 259931) := by decide +kernel
private theorem w141ug128_1 : pluckerChunk 64 19 19 8 83 0 10 cML_w141ug128 rIL_w141ug128 108 26 50 78727 259931 = (184519, 1993650) := by decide +kernel
private theorem w141ug128_2 : pluckerChunk 64 19 19 8 83 0 10 cML_w141ug128 rIL_w141ug128 108 26 24 184519 1993650 = (218913, 3340041) := by decide +kernel
private theorem w141ug128_3 : pluckerChunk 64 19 19 8 83 0 10 cML_w141ug128 rIL_w141ug128 108 24 0 218913 3340041 = (219222, 3358090) := by decide +kernel
theorem w141ug128 : pluckerUGFast 64 19 19 8 83 0 = (219222, 3358090) := by
  apply pluckerUGFast_of_chunk cMF_w141ug128 root_w141ug128 cm_w141ug128 rl_w141ug128
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w141ug128_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w141ug128_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w141ug128_2]
  exact w141ug128_3

theorem w141stats066 : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel

private theorem w141rank066_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem w141rank066_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
theorem w141rank066 : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w141rank066_0]
  exact w141rank066_1


end Koala7039.Projection

end BundlePiece19

section BundlePiece20

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w141ug129 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug129 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_w141ug129 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w141ug129 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug129 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w141ug129 := by decide +kernel
private theorem rl_w141ug129 : buildRInf 10 150 200 1 = rIL_w141ug129 := by decide +kernel
private theorem w141ug129_0 : pluckerChunk 78 23 23 9 101 10 12 cML_w141ug129 rIL_w141ug129 150 26 98 0 0 = (94584, 1243125) := by decide +kernel
private theorem w141ug129_1 : pluckerChunk 78 23 23 9 101 10 12 cML_w141ug129 rIL_w141ug129 150 26 72 94584 1243125 = (244656, 5407896) := by decide +kernel
private theorem w141ug129_2 : pluckerChunk 78 23 23 9 101 10 12 cML_w141ug129 rIL_w141ug129 150 26 46 244656 5407896 = (293953, 7934797) := by decide +kernel
private theorem w141ug129_3 : pluckerChunk 78 23 23 9 101 10 12 cML_w141ug129 rIL_w141ug129 150 26 20 293953 7934797 = (294212, 7953598) := by decide +kernel
private theorem w141ug129_4 : pluckerChunk 78 23 23 9 101 10 12 cML_w141ug129 rIL_w141ug129 150 20 0 294212 7953598 = (294212, 7953598) := by decide +kernel
theorem w141ug129 : pluckerUGFast 78 23 23 9 101 10 = (294212, 7953598) := by
  apply pluckerUGFast_of_chunk cMF_w141ug129 root_w141ug129 cm_w141ug129 rl_w141ug129
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w141ug129_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w141ug129_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w141ug129_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w141ug129_3]
  exact w141ug129_4

private def cML_w141ug130 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w141ug130 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w141ug130 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w141ug130 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w141ug130 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w141ug130 := by decide +kernel
private theorem rl_w141ug130 : buildRInf 0 150 200 1 = rIL_w141ug130 := by decide +kernel
private theorem w141ug130_0 : pluckerChunk 78 23 23 9 101 0 12 cML_w141ug130 rIL_w141ug130 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem w141ug130_1 : pluckerChunk 78 23 23 9 101 0 12 cML_w141ug130 rIL_w141ug130 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem w141ug130_2 : pluckerChunk 78 23 23 9 101 0 12 cML_w141ug130 rIL_w141ug130 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem w141ug130_3 : pluckerChunk 78 23 23 9 101 0 12 cML_w141ug130 rIL_w141ug130 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem w141ug130_4 : pluckerChunk 78 23 23 9 101 0 12 cML_w141ug130 rIL_w141ug130 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
theorem w141ug130 : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_w141ug130 root_w141ug130 cm_w141ug130 rl_w141ug130
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w141ug130_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w141ug130_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w141ug130_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w141ug130_3]
  exact w141ug130_4

private def cML_w141ug131 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w141ug131 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w141ug131 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_w141ug131 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w141ug131 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_w141ug131 := by decide +kernel
private theorem rl_w141ug131 : buildRInf 7 140 200 1 = rIL_w141ug131 := by decide +kernel
private theorem w141ug131_0 : pluckerChunk 74 22 22 9 96 7 11 cML_w141ug131 rIL_w141ug131 140 26 92 0 0 = (91297, 937266) := by decide +kernel
private theorem w141ug131_1 : pluckerChunk 74 22 22 9 96 7 11 cML_w141ug131 rIL_w141ug131 140 26 66 91297 937266 = (227610, 4373077) := by decide +kernel
private theorem w141ug131_2 : pluckerChunk 74 22 22 9 96 7 11 cML_w141ug131 rIL_w141ug131 140 26 40 227610 4373077 = (270198, 6435286) := by decide +kernel
private theorem w141ug131_3 : pluckerChunk 74 22 22 9 96 7 11 cML_w141ug131 rIL_w141ug131 140 26 14 270198 6435286 = (270338, 6445031) := by decide +kernel
private theorem w141ug131_4 : pluckerChunk 74 22 22 9 96 7 11 cML_w141ug131 rIL_w141ug131 140 14 0 270338 6445031 = (270338, 6445031) := by decide +kernel
theorem w141ug131 : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk cMF_w141ug131 root_w141ug131 cm_w141ug131 rl_w141ug131
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w141ug131_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w141ug131_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w141ug131_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w141ug131_3]
  exact w141ug131_4

theorem w141stats067 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel

private theorem w141rank067_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
theorem w141rank067 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w141rank067_0

private def cML_w141ug132 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w141ug132 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w141ug132 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w141ug132 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w141ug132 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w141ug132 := by decide +kernel
private theorem rl_w141ug132 : buildRInf 0 88 200 1 = rIL_w141ug132 := by decide +kernel
private theorem w141ug132_0 : pluckerChunk 57 17 17 7 74 0 9 cML_w141ug132 rIL_w141ug132 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem w141ug132_1 : pluckerChunk 57 17 17 7 74 0 9 cML_w141ug132 rIL_w141ug132 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem w141ug132_2 : pluckerChunk 57 17 17 7 74 0 9 cML_w141ug132 rIL_w141ug132 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem w141ug132_3 : pluckerChunk 57 17 17 7 74 0 9 cML_w141ug132 rIL_w141ug132 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
theorem w141ug132 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_w141ug132 root_w141ug132 cm_w141ug132 rl_w141ug132
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w141ug132_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w141ug132_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w141ug132_2]
  exact w141ug132_3

theorem w141stats068 : triStatsFast 104 31 31 12 = (23270, 1384240, 455442) := by decide +kernel

private theorem w141rank068_0 : triRankChunk 76 31 31 12 70 35 0 = 253340 := by decide +kernel
private theorem w141rank068_1 : triRankChunk 76 31 31 12 35 0 253340 = 519320 := by decide +kernel
theorem w141rank068 : triRankFastB 76 104 31 31 12 = 519320 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w141rank068_0]
  exact w141rank068_1

private def cML_w141ug133 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w141ug133 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w141ug133 : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem root_w141ug133 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w141ug133 : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_w141ug133 := by decide +kernel
private theorem rl_w141ug133 : buildRInf 21 260 200 1 = rIL_w141ug133 := by decide +kernel
private theorem w141ug133_0 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 140 0 0 = (124264, 2964044) := by decide +kernel
private theorem w141ug133_1 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 114 124264 2964044 = (491477, 15147478) := by decide +kernel
private theorem w141ug133_2 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 88 491477 15147478 = (697033, 27007170) := by decide +kernel
private theorem w141ug133_3 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 62 697033 27007170 = (738922, 30357246) := by decide +kernel
private theorem w141ug133_4 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 36 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem w141ug133_5 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 26 10 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem w141ug133_6 : pluckerChunk 104 31 31 12 135 21 16 cML_w141ug133 rIL_w141ug133 260 10 0 738922 30357246 = (738922, 30357246) := by decide +kernel
theorem w141ug133 : pluckerUGFast 104 31 31 12 135 21 = (738922, 30357246) := by
  apply pluckerUGFast_of_chunk cMF_w141ug133 root_w141ug133 cm_w141ug133 rl_w141ug133
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug133_5]
  exact w141ug133_6

private def cML_w141ug134 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w141ug134 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256]
private theorem cMF_w141ug134 : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem root_w141ug134 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w141ug134 : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_w141ug134 := by decide +kernel
private theorem rl_w141ug134 : buildRInf 0 260 200 1 = rIL_w141ug134 := by decide +kernel
private theorem w141ug134_0 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 140 0 0 = (160573, 456665) := by decide +kernel
private theorem w141ug134_1 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 114 160573 456665 = (691582, 5086697) := by decide +kernel
private theorem w141ug134_2 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 88 691582 5086697 = (1093626, 16750351) := by decide +kernel
private theorem w141ug134_3 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 62 1093626 16750351 = (1320190, 29018009) := by decide +kernel
private theorem w141ug134_4 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 36 1320190 29018009 = (1382005, 33770498) := by decide +kernel
private theorem w141ug134_5 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 26 10 1382005 33770498 = (1382374, 33806652) := by decide +kernel
private theorem w141ug134_6 : pluckerChunk 104 31 31 12 135 0 16 cML_w141ug134 rIL_w141ug134 260 10 0 1382374 33806652 = (1382374, 33806652) := by decide +kernel
theorem w141ug134 : pluckerUGFast 104 31 31 12 135 0 = (1382374, 33806652) := by
  apply pluckerUGFast_of_chunk cMF_w141ug134 root_w141ug134 cm_w141ug134 rl_w141ug134
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w141ug134_5]
  exact w141ug134_6


end Koala7039.Projection

end BundlePiece20
