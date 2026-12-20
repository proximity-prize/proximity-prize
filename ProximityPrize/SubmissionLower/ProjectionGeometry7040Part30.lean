import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part3
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats228_64_60_23 : triStatsFast 228 64 60 23 = (196906, 25474539, 7883359) := by decide +kernel

private theorem projectionRank166_228_64_60_23_0 : triRankChunk 166 64 60 23 70 159 0 = 334045 := by decide +kernel
private theorem projectionRank166_228_64_60_23_1 : triRankChunk 166 64 60 23 70 89 334045 = 3448023 := by decide +kernel
private theorem projectionRank166_228_64_60_23_2 : triRankChunk 166 64 60 23 70 19 3448023 = 9409155 := by decide +kernel
private theorem projectionRank166_228_64_60_23_3 : triRankChunk 166 64 60 23 19 0 9409155 = 9611980 := by decide +kernel
theorem projectionRank166_228_64_60_23 : triRankFastB 166 228 64 60 23 = 9611980 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, projectionRank166_228_64_60_23_0]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, projectionRank166_228_64_60_23_1]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, projectionRank166_228_64_60_23_2]
  exact projectionRank166_228_64_60_23_3
private def cML_projectionUG228_64_60_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993]
private def rIL_projectionUG228_64_60_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978]
private theorem cMF_projectionUG228_64_60_23_23 : cFastB 64 60 23 292 60 64 = 998 := by decide +kernel
private theorem root_projectionUG228_64_60_23_23 : Nat.sqrt 998 = 31 := by decide +kernel
private theorem cm_projectionUG228_64_60_23_23 : buildCMid 64 60 23 292 (nmin (228 + 1) 60) 0 = cML_projectionUG228_64_60_23_23 := by decide +kernel
private theorem rl_projectionUG228_64_60_23_23 : buildRInf 23 998 200 1 = rIL_projectionUG228_64_60_23_23 := by decide +kernel
private theorem projectionUG228_64_60_23_23_0 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 330 0 0 = (335202, 8657676) := by decide +kernel
private theorem projectionUG228_64_60_23_23_1 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 304 335202 8657676 = (2318168, 65008491) := by decide +kernel
private theorem projectionUG228_64_60_23_23_2 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 278 2318168 65008491 = (6264950, 204815000) := by decide +kernel
private theorem projectionUG228_64_60_23_23_3 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 252 6264950 204815000 = (9865586, 415489282) := by decide +kernel
private theorem projectionUG228_64_60_23_23_4 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 226 9865586 415489282 = (12791574, 662747332) := by decide +kernel
private theorem projectionUG228_64_60_23_23_5 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 200 12791574 662747332 = (15042914, 911507454) := by decide +kernel
private theorem projectionUG228_64_60_23_23_6 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 174 15042914 911507454 = (16619606, 1126687952) := by decide +kernel
private theorem projectionUG228_64_60_23_23_7 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 148 16619606 1126687952 = (17521655, 1273207254) := by decide +kernel
private theorem projectionUG228_64_60_23_23_8 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 122 17521655 1273207254 = (17793216, 1324291139) := by decide +kernel
private theorem projectionUG228_64_60_23_23_9 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 96 17793216 1324291139 = (17799076, 1325544589) := by decide +kernel
private theorem projectionUG228_64_60_23_23_10 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 70 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
private theorem projectionUG228_64_60_23_23_11 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 44 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
private theorem projectionUG228_64_60_23_23_12 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 26 18 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
private theorem projectionUG228_64_60_23_23_13 : pluckerChunk 228 64 60 23 292 23 31 cML_projectionUG228_64_60_23_23 rIL_projectionUG228_64_60_23_23 998 18 0 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
theorem projectionUG228_64_60_23_23 : pluckerUGFast 228 64 60 23 292 23 = (17799076, 1325544589) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG228_64_60_23_23 root_projectionUG228_64_60_23_23 cm_projectionUG228_64_60_23_23 rl_projectionUG228_64_60_23_23
  rw [show 64 + 292 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_0]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_1]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_2]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_3]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_4]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_5]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_6]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_7]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_8]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_9]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_10]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_11]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_23_12]
  exact projectionUG228_64_60_23_23_13
private def cML_projectionUG228_64_60_23_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993]
private def rIL_projectionUG228_64_60_23_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_projectionUG228_64_60_23_60 : cFastB 64 60 23 292 60 64 = 998 := by decide +kernel
private theorem root_projectionUG228_64_60_23_60 : Nat.sqrt 998 = 31 := by decide +kernel
private theorem cm_projectionUG228_64_60_23_60 : buildCMid 64 60 23 292 (nmin (228 + 1) 60) 0 = cML_projectionUG228_64_60_23_60 := by decide +kernel
private theorem rl_projectionUG228_64_60_23_60 : buildRInf 60 998 200 1 = rIL_projectionUG228_64_60_23_60 := by decide +kernel
private theorem projectionUG228_64_60_23_60_0 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 330 0 0 = (271229, 17041765) := by decide +kernel
private theorem projectionUG228_64_60_23_60_1 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 304 271229 17041765 = (1846788, 120149443) := by decide +kernel
private theorem projectionUG228_64_60_23_60_2 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 278 1846788 120149443 = (4893503, 341557653) := by decide +kernel
private theorem projectionUG228_64_60_23_60_3 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 252 4893503 341557653 = (7522467, 593906373) := by decide +kernel
private theorem projectionUG228_64_60_23_60_4 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 226 7522467 593906373 = (9476783, 832311917) := by decide +kernel
private theorem projectionUG228_64_60_23_60_5 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 200 9476783 832311917 = (10756451, 1021692589) := by decide +kernel
private theorem projectionUG228_64_60_23_60_6 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 174 10756451 1021692589 = (11363872, 1127373407) := by decide +kernel
private theorem projectionUG228_64_60_23_60_7 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 148 11363872 1127373407 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_8 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 122 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_9 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 96 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_10 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 70 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_11 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 44 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_12 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 26 18 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem projectionUG228_64_60_23_60_13 : pluckerChunk 228 64 60 23 292 60 31 cML_projectionUG228_64_60_23_60 rIL_projectionUG228_64_60_23_60 998 18 0 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
theorem projectionUG228_64_60_23_60 : pluckerUGFast 228 64 60 23 292 60 = (11451443, 1144802034) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG228_64_60_23_60 root_projectionUG228_64_60_23_60 cm_projectionUG228_64_60_23_60 rl_projectionUG228_64_60_23_60
  rw [show 64 + 292 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_0]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_1]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_2]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_3]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_4]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_5]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_6]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_7]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_8]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_9]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_10]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_11]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG228_64_60_23_60_12]
  exact projectionUG228_64_60_23_60_13
theorem projectionStats231_64_64_23 : triStatsFast 231 64 64 23 = (201600, 26412204, 8113208) := by decide +kernel

private theorem projectionRank168_231_64_64_23_0 : triRankChunk 168 64 64 23 70 162 0 = 325670 := by decide +kernel
private theorem projectionRank168_231_64_64_23_1 : triRankChunk 168 64 64 23 70 92 325670 = 3411192 := by decide +kernel
private theorem projectionRank168_231_64_64_23_2 : triRankChunk 168 64 64 23 70 22 3411192 = 9642354 := by decide +kernel
private theorem projectionRank168_231_64_64_23_3 : triRankChunk 168 64 64 23 22 0 9642354 = 9950508 := by decide +kernel
theorem projectionRank168_231_64_64_23 : triRankFastB 168 231 64 64 23 = 9950508 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, projectionRank168_231_64_64_23_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, projectionRank168_231_64_64_23_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, projectionRank168_231_64_64_23_2]
  exact projectionRank168_231_64_64_23_3
private def cML_projectionUG231_64_64_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_projectionUG231_64_64_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978]
private theorem cMF_projectionUG231_64_64_23_23 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem root_projectionUG231_64_64_23_23 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_projectionUG231_64_64_23_23 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_projectionUG231_64_64_23_23 := by decide +kernel
private theorem rl_projectionUG231_64_64_23_23 : buildRInf 23 1008 200 1 = rIL_projectionUG231_64_64_23_23 := by decide +kernel
private theorem projectionUG231_64_64_23_23_0 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 333 0 0 = (340389, 8791572) := by decide +kernel
private theorem projectionUG231_64_64_23_23_1 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 307 340389 8791572 = (2356388, 66077967) := by decide +kernel
private theorem projectionUG231_64_64_23_23_2 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 281 2356388 66077967 = (6401218, 208556697) := by decide +kernel
private theorem projectionUG231_64_64_23_23_3 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 255 6401218 208556697 = (10120128, 424606401) := by decide +kernel
private theorem projectionUG231_64_64_23_23_4 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 229 10120128 424606401 = (13157630, 680041217) := by decide +kernel
private theorem projectionUG231_64_64_23_23_5 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 203 13157630 680041217 = (15513724, 939427929) := by decide +kernel
private theorem projectionUG231_64_64_23_23_6 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 177 15513724 939427929 = (17188410, 1167333321) := by decide +kernel
private theorem projectionUG231_64_64_23_23_7 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 151 17188410 1167333321 = (18181688, 1328323925) := by decide +kernel
private theorem projectionUG231_64_64_23_23_8 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 125 18181688 1328323925 = (18522118, 1392296586) := by decide +kernel
private theorem projectionUG231_64_64_23_23_9 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 99 18522118 1392296586 = (18536175, 1395293156) := by decide +kernel
private theorem projectionUG231_64_64_23_23_10 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 73 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem projectionUG231_64_64_23_23_11 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 47 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem projectionUG231_64_64_23_23_12 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 26 21 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem projectionUG231_64_64_23_23_13 : pluckerChunk 231 64 64 23 295 23 31 cML_projectionUG231_64_64_23_23 rIL_projectionUG231_64_64_23_23 1008 21 0 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
theorem projectionUG231_64_64_23_23 : pluckerUGFast 231 64 64 23 295 23 = (18536175, 1395293156) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG231_64_64_23_23 root_projectionUG231_64_64_23_23 cm_projectionUG231_64_64_23_23 rl_projectionUG231_64_64_23_23
  rw [show 64 + 295 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_0]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_1]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_2]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_3]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_4]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_5]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_6]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_7]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_8]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_9]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_10]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_11]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_23_12]
  exact projectionUG231_64_64_23_23_13
private def cML_projectionUG231_64_64_23_64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_projectionUG231_64_64_23_64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_projectionUG231_64_64_23_64 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem root_projectionUG231_64_64_23_64 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_projectionUG231_64_64_23_64 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_projectionUG231_64_64_23_64 := by decide +kernel
private theorem rl_projectionUG231_64_64_23_64 : buildRInf 64 1008 200 1 = rIL_projectionUG231_64_64_23_64 := by decide +kernel
private theorem projectionUG231_64_64_23_64_0 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 333 0 0 = (269500, 18011160) := by decide +kernel
private theorem projectionUG231_64_64_23_64_1 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 307 269500 18011160 = (1834048, 126657763) := by decide +kernel
private theorem projectionUG231_64_64_23_64_2 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 281 1834048 126657763 = (4876569, 359270795) := by decide +kernel
private theorem projectionUG231_64_64_23_64_3 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 255 4876569 359270795 = (7508835, 621443147) := by decide +kernel
private theorem projectionUG231_64_64_23_64_4 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 229 7508835 621443147 = (9459693, 866495123) := by decide +kernel
private theorem projectionUG231_64_64_23_64_5 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 203 9459693 866495123 = (10729143, 1058993507) := by decide +kernel
private theorem projectionUG231_64_64_23_64_6 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 177 10729143 1058993507 = (11320349, 1164041926) := by decide +kernel
private theorem projectionUG231_64_64_23_64_7 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 151 11320349 1164041926 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_8 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 125 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_9 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 99 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_10 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 73 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_11 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 47 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_12 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 26 21 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem projectionUG231_64_64_23_64_13 : pluckerChunk 231 64 64 23 295 64 31 cML_projectionUG231_64_64_23_64 rIL_projectionUG231_64_64_23_64 1008 21 0 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
theorem projectionUG231_64_64_23_64 : pluckerUGFast 231 64 64 23 295 64 = (11399670, 1180124997) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG231_64_64_23_64 root_projectionUG231_64_64_23_64 cm_projectionUG231_64_64_23_64 rl_projectionUG231_64_64_23_64
  rw [show 64 + 295 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_0]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_1]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_2]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_3]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_4]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_5]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_6]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_7]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_8]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_9]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_10]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_11]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_64_64_23_64_12]
  exact projectionUG231_64_64_23_64_13
theorem projectionStats231_70_70_29 : triStatsFast 231 70 70 29 = (248220, 32873505, 11121865) := by decide +kernel

private theorem projectionRank169_231_70_70_29_0 : triRankChunk 169 70 70 29 70 162 0 = 490278 := by decide +kernel
private theorem projectionRank169_231_70_70_29_1 : triRankChunk 169 70 70 29 70 92 490278 = 4464060 := by decide +kernel
private theorem projectionRank169_231_70_70_29_2 : triRankChunk 169 70 70 29 70 22 4464060 = 11906557 := by decide +kernel
private theorem projectionRank169_231_70_70_29_3 : triRankChunk 169 70 70 29 22 0 11906557 = 12216735 := by decide +kernel
theorem projectionRank169_231_70_70_29 : triRankFastB 169 231 70 70 29 = 12216735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, projectionRank169_231_70_70_29_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, projectionRank169_231_70_70_29_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, projectionRank169_231_70_70_29_2]
  exact projectionRank169_231_70_70_29_3
private def cML_projectionUG231_70_70_29_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_projectionUG231_70_70_29_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem cMF_projectionUG231_70_70_29_5 : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_projectionUG231_70_70_29_5 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_projectionUG231_70_70_29_5 : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_projectionUG231_70_70_29_5 := by decide +kernel
private theorem rl_projectionUG231_70_70_29_5 : buildRInf 5 1260 200 1 = rIL_projectionUG231_70_70_29_5 := by decide +kernel
private theorem projectionUG231_70_70_29_5_0 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 345 0 0 = (371511, 2907750) := by decide +kernel
private theorem projectionUG231_70_70_29_5_1 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 319 371511 2907750 = (2588427, 25947240) := by decide +kernel
private theorem projectionUG231_70_70_29_5_2 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 293 2588427 25947240 = (7731430, 97899768) := by decide +kernel
private theorem projectionUG231_70_70_29_5_3 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 267 7731430 97899768 = (13300335, 248154237) := by decide +kernel
private theorem projectionUG231_70_70_29_5_4 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 241 13300335 248154237 = (18127516, 485861314) := by decide +kernel
private theorem projectionUG231_70_70_29_5_5 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 215 18127516 485861314 = (22110040, 784076218) := by decide +kernel
private theorem projectionUG231_70_70_29_5_6 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 189 22110040 784076218 = (25240804, 1099439890) := by decide +kernel
private theorem projectionUG231_70_70_29_5_7 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 163 25240804 1099439890 = (27519808, 1387660810) := by decide +kernel
private theorem projectionUG231_70_70_29_5_8 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 137 27519808 1387660810 = (28947307, 1604489767) := by decide +kernel
private theorem projectionUG231_70_70_29_5_9 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 111 28947307 1604489767 = (29578652, 1716044979) := by decide +kernel
private theorem projectionUG231_70_70_29_5_10 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 85 29578652 1716044979 = (29688970, 1738168726) := by decide +kernel
private theorem projectionUG231_70_70_29_5_11 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 59 29688970 1738168726 = (29688979, 1738170792) := by decide +kernel
private theorem projectionUG231_70_70_29_5_12 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 33 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem projectionUG231_70_70_29_5_13 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 26 7 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem projectionUG231_70_70_29_5_14 : pluckerChunk 231 70 70 29 301 5 35 cML_projectionUG231_70_70_29_5 rIL_projectionUG231_70_70_29_5 1260 7 0 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
theorem projectionUG231_70_70_29_5 : pluckerUGFast 231 70 70 29 301 5 = (29688979, 1738170792) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG231_70_70_29_5 root_projectionUG231_70_70_29_5 cm_projectionUG231_70_70_29_5 rl_projectionUG231_70_70_29_5
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_5_13]
  exact projectionUG231_70_70_29_5_14
private def cML_projectionUG231_70_70_29_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_projectionUG231_70_70_29_70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_projectionUG231_70_70_29_70 : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_projectionUG231_70_70_29_70 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_projectionUG231_70_70_29_70 : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_projectionUG231_70_70_29_70 := by decide +kernel
private theorem rl_projectionUG231_70_70_29_70 : buildRInf 70 1260 200 1 = rIL_projectionUG231_70_70_29_70 := by decide +kernel
private theorem projectionUG231_70_70_29_70_0 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 345 0 0 = (259126, 18872790) := by decide +kernel
private theorem projectionUG231_70_70_29_70_1 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 319 259126 18872790 = (1759482, 132049275) := by decide +kernel
private theorem projectionUG231_70_70_29_70_2 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 293 1759482 132049275 = (5085698, 397419198) := by decide +kernel
private theorem projectionUG231_70_70_29_70_3 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 267 5085698 397419198 = (8273820, 715478036) := by decide +kernel
private theorem projectionUG231_70_70_29_70_4 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 241 8273820 715478036 = (10610180, 1009376706) := by decide +kernel
private theorem projectionUG231_70_70_29_70_5 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 215 10610180 1009376706 = (12094780, 1234823610) := by decide +kernel
private theorem projectionUG231_70_70_29_70_6 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 189 12094780 1234823610 = (12739775, 1349639286) := by decide +kernel
private theorem projectionUG231_70_70_29_70_7 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 163 12739775 1349639286 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_8 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 137 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_9 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 111 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_10 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 85 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_11 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 59 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_12 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 33 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_13 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 26 7 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem projectionUG231_70_70_29_70_14 : pluckerChunk 231 70 70 29 301 70 35 cML_projectionUG231_70_70_29_70 rIL_projectionUG231_70_70_29_70 1260 7 0 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
theorem projectionUG231_70_70_29_70 : pluckerUGFast 231 70 70 29 301 70 = (12811430, 1364215881) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG231_70_70_29_70 root_projectionUG231_70_70_29_70 cm_projectionUG231_70_70_29_70 rl_projectionUG231_70_70_29_70
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_70_13]
  exact projectionUG231_70_70_29_70_14
private def cML_projectionUG231_70_70_29_99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_projectionUG231_70_70_29_99 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_projectionUG231_70_70_29_99 : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_projectionUG231_70_70_29_99 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_projectionUG231_70_70_29_99 : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_projectionUG231_70_70_29_99 := by decide +kernel
private theorem rl_projectionUG231_70_70_29_99 : buildRInf 99 1260 200 1 = rIL_projectionUG231_70_70_29_99 := by decide +kernel
private theorem projectionUG231_70_70_29_99_0 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 345 0 0 = (208985, 21282400) := by decide +kernel
private theorem projectionUG231_70_70_29_99_1 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 319 208985 21282400 = (1389645, 144622428) := by decide +kernel
private theorem projectionUG231_70_70_29_99_2 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 293 1389645 144622428 = (3913953, 419469522) := by decide +kernel
private theorem projectionUG231_70_70_29_99_3 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 267 3913953 419469522 = (6152035, 707730396) := by decide +kernel
private theorem projectionUG231_70_70_29_99_4 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 241 6152035 707730396 = (7538355, 922428780) := by decide +kernel
private theorem projectionUG231_70_70_29_99_5 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 215 7538355 922428780 = (8093651, 1022955837) := by decide +kernel
private theorem projectionUG231_70_70_29_99_6 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 189 8093651 1022955837 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_7 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 163 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_8 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 137 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_9 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 111 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_10 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 85 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_11 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 59 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_12 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 33 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_13 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 26 7 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem projectionUG231_70_70_29_99_14 : pluckerChunk 231 70 70 29 301 99 35 cML_projectionUG231_70_70_29_99 rIL_projectionUG231_70_70_29_99 1260 7 0 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
theorem projectionUG231_70_70_29_99 : pluckerUGFast 231 70 70 29 301 99 = (8138515, 1032222576) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG231_70_70_29_99 root_projectionUG231_70_70_29_99 cm_projectionUG231_70_70_29_99 rl_projectionUG231_70_70_29_99
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG231_70_70_29_99_13]
  exact projectionUG231_70_70_29_99_14
theorem projectionStats247_70_70_26 : triStatsFast 247 70 70 26 = (258795, 36350775, 11445732) := by decide +kernel

private theorem projectionRank180_247_70_70_26_0 : triRankChunk 180 70 70 26 70 178 0 = 374390 := by decide +kernel
private theorem projectionRank180_247_70_70_26_1 : triRankChunk 180 70 70 26 70 108 374390 = 3853490 := by decide +kernel
private theorem projectionRank180_247_70_70_26_2 : triRankChunk 180 70 70 26 70 38 3853490 = 12197948 := by decide +kernel
private theorem projectionRank180_247_70_70_26_3 : triRankChunk 180 70 70 26 38 0 12197948 = 13660565 := by decide +kernel
theorem projectionRank180_247_70_70_26 : triRankFastB 180 247 70 70 26 = 13660565 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, projectionRank180_247_70_70_26_0]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, projectionRank180_247_70_70_26_1]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, projectionRank180_247_70_70_26_2]
  exact projectionRank180_247_70_70_26_3
private def cML_projectionUG247_70_70_26_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 756, 783, 810, 837, 864, 890, 915, 939, 962, 984, 1005, 1025, 1044, 1062, 1079, 1095, 1110, 1124, 1137, 1149, 1160, 1170, 1179, 1187, 1194, 1200, 1205, 1209, 1212, 1214]
private def rIL_projectionUG247_70_70_26_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883, 927, 972, 1017, 1063, 1109, 1156, 1203]
private theorem cMF_projectionUG247_70_70_26_26 : cFastB 70 70 26 317 70 70 = 1215 := by decide +kernel
private theorem root_projectionUG247_70_70_26_26 : Nat.sqrt 1215 = 34 := by decide +kernel
private theorem cm_projectionUG247_70_70_26_26 : buildCMid 70 70 26 317 (nmin (247 + 1) 70) 0 = cML_projectionUG247_70_70_26_26 := by decide +kernel
private theorem rl_projectionUG247_70_70_26_26 : buildRInf 26 1215 200 1 = rIL_projectionUG247_70_70_26_26 := by decide +kernel
private theorem projectionUG247_70_70_26_26_0 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 361 0 0 = (362866, 10460386) := by decide +kernel
private theorem projectionUG247_70_70_26_26_1 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 335 362866 10460386 = (2524662, 78329427) := by decide +kernel
private theorem projectionUG247_70_70_26_26_2 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 309 2524662 78329427 = (7381415, 252975681) := by decide +kernel
private theorem projectionUG247_70_70_26_26_3 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 283 7381415 252975681 = (12349149, 530175342) := by decide +kernel
private theorem projectionUG247_70_70_26_26_4 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 257 12349149 530175342 = (16495720, 869381872) := by decide +kernel
private theorem projectionUG247_70_70_26_26_5 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 231 16495720 869381872 = (19820951, 1227909834) := by decide +kernel
private theorem projectionUG247_70_70_26_26_6 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 205 19820951 1227909834 = (22324842, 1563049548) := by decide +kernel
private theorem projectionUG247_70_70_26_26_7 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 179 22324842 1563049548 = (24007393, 1832091334) := by decide +kernel
private theorem projectionUG247_70_70_26_26_8 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 153 24007393 1832091334 = (24870389, 1992637520) := by decide +kernel
private theorem projectionUG247_70_70_26_26_9 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 127 24870389 1992637520 = (25052064, 2031136766) := by decide +kernel
private theorem projectionUG247_70_70_26_26_10 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 101 25052064 2031136766 = (25052324, 2031199472) := by decide +kernel
private theorem projectionUG247_70_70_26_26_11 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 75 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem projectionUG247_70_70_26_26_12 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 49 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem projectionUG247_70_70_26_26_13 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 26 23 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem projectionUG247_70_70_26_26_14 : pluckerChunk 247 70 70 26 317 26 34 cML_projectionUG247_70_70_26_26 rIL_projectionUG247_70_70_26_26 1215 23 0 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
theorem projectionUG247_70_70_26_26 : pluckerUGFast 247 70 70 26 317 26 = (25052324, 2031199472) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG247_70_70_26_26 root_projectionUG247_70_70_26_26 cm_projectionUG247_70_70_26_26 rl_projectionUG247_70_70_26_26
  rw [show 70 + 317 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_0]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_1]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_2]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_3]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_4]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_5]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_6]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_7]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_8]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_9]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_10]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_11]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_12]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_26_13]
  exact projectionUG247_70_70_26_26_14
private def cML_projectionUG247_70_70_26_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 756, 783, 810, 837, 864, 890, 915, 939, 962, 984, 1005, 1025, 1044, 1062, 1079, 1095, 1110, 1124, 1137, 1149, 1160, 1170, 1179, 1187, 1194, 1200, 1205, 1209, 1212, 1214]
private def rIL_projectionUG247_70_70_26_70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_projectionUG247_70_70_26_70 : cFastB 70 70 26 317 70 70 = 1215 := by decide +kernel
private theorem root_projectionUG247_70_70_26_70 : Nat.sqrt 1215 = 34 := by decide +kernel
private theorem cm_projectionUG247_70_70_26_70 : buildCMid 70 70 26 317 (nmin (247 + 1) 70) 0 = cML_projectionUG247_70_70_26_70 := by decide +kernel
private theorem rl_projectionUG247_70_70_26_70 : buildRInf 70 1215 200 1 = rIL_projectionUG247_70_70_26_70 := by decide +kernel
private theorem projectionUG247_70_70_26_70_0 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 361 0 0 = (286790, 20887110) := by decide +kernel
private theorem projectionUG247_70_70_26_70_1 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 335 286790 20887110 = (1963530, 147346683) := by decide +kernel
private theorem projectionUG247_70_70_26_70_2 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 309 1963530 147346683 = (5631373, 441172777) := by decide +kernel
private theorem projectionUG247_70_70_26_70_3 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 283 5631373 441172777 = (9195648, 798626887) := by decide +kernel
private theorem projectionUG247_70_70_26_70_4 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 257 9195648 798626887 = (11938583, 1145123037) := by decide +kernel
private theorem projectionUG247_70_70_26_70_5 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 231 11938583 1145123037 = (13860178, 1437951547) := by decide +kernel
private theorem projectionUG247_70_70_26_70_6 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 205 13860178 1437951547 = (14960472, 1634405786) := by decide +kernel
private theorem projectionUG247_70_70_26_70_7 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 179 14960472 1634405786 = (15297068, 1703352557) := by decide +kernel
private theorem projectionUG247_70_70_26_70_8 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 153 15297068 1703352557 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_9 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 127 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_10 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 101 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_11 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 75 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_12 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 49 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_13 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 26 23 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem projectionUG247_70_70_26_70_14 : pluckerChunk 247 70 70 26 317 70 34 cML_projectionUG247_70_70_26_70 rIL_projectionUG247_70_70_26_70 1215 23 0 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
theorem projectionUG247_70_70_26_70 : pluckerUGFast 247 70 70 26 317 70 = (15304533, 1705082219) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG247_70_70_26_70 root_projectionUG247_70_70_26_70 cm_projectionUG247_70_70_26_70 rl_projectionUG247_70_70_26_70
  rw [show 70 + 317 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_0]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_1]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_2]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_3]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_4]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_5]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_6]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_7]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_8]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_9]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_10]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_11]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_12]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG247_70_70_26_70_13]
  exact projectionUG247_70_70_26_70_14

end Koala7000.MiddleBanks
