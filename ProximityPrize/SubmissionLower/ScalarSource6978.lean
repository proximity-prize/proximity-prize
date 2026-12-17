import ProximityPrize.SubmissionLower.ScalarCore6978

section MergedScalarGrade6978
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

-- 135 Hall cuts save 924 rank units.
private def allowance : ℕ → ℕ → ℕ
  | 81, 12 => 195
  | 83, 11 => 180
  | 84, 10 => 176
  | 84, 11 => 168
  | 85, 10 => 165
  | 86, 9 => 160
  | 86, 10 => 154
  | 87, 9 => 150
  | 87, 10 => 143
  | 88, 8 => 144
  | 88, 9 => 140
  | 89, 8 => 135
  | 89, 9 => 130
  | 90, 7 => 128
  | 90, 8 => 126
  | 90, 9 => 120
  | 91, 6 => 119
  | 91, 7 => 120
  | 91, 8 => 117
  | 92, 6 => 112
  | 92, 7 => 112
  | 92, 8 => 108
  | 93, 5 => 102
  | 93, 6 => 105
  | 93, 7 => 104
  | 93, 8 => 99
  | 94, 5 => 96
  | 94, 6 => 98
  | 94, 7 => 96
  | 95, 4 => 85
  | 95, 5 => 90
  | 95, 6 => 91
  | 95, 7 => 88
  | 96, 4 => 80
  | 96, 5 => 84
  | 96, 6 => 84
  | 96, 7 => 80
  | 97, 3 => 68
  | 97, 4 => 75
  | 97, 5 => 78
  | 97, 6 => 77
  | 98, 3 => 64
  | 98, 4 => 70
  | 98, 5 => 72
  | 98, 6 => 70
  | 99, 2 => 51
  | 99, 3 => 60
  | 99, 4 => 65
  | 99, 5 => 66
  | 99, 6 => 63
  | 100, 2 => 48
  | 100, 3 => 56
  | 100, 4 => 60
  | 100, 5 => 60
  | 101, 1 => 34
  | 101, 2 => 45
  | 101, 3 => 52
  | 101, 4 => 55
  | 101, 5 => 54
  | 102, 1 => 32
  | 102, 2 => 42
  | 102, 3 => 48
  | 102, 4 => 50
  | 102, 5 => 48
  | 103, 0 => 17
  | 103, 1 => 30
  | 103, 2 => 39
  | 103, 3 => 44
  | 103, 4 => 45
  | 104, 0 => 15
  | 104, 1 => 27
  | 104, 2 => 35
  | 104, 3 => 39
  | 104, 4 => 39
  | 104, 5 => 35
  | 105, 0 => 14
  | 105, 1 => 25
  | 105, 2 => 32
  | 105, 3 => 35
  | 105, 4 => 34
  | 106, 0 => 12
  | 106, 1 => 21
  | 106, 2 => 27
  | 106, 3 => 29
  | 106, 4 => 27
  | 106, 5 => 24
  | 107, 0 => 11
  | 107, 1 => 19
  | 107, 2 => 24
  | 107, 3 => 25
  | 107, 4 => 23
  | 108, 0 => 9
  | 108, 1 => 15
  | 108, 2 => 18
  | 108, 3 => 18
  | 108, 4 => 17
  | 108, 5 => 15
  | 109, 0 => 8
  | 109, 1 => 13
  | 109, 2 => 15
  | 109, 3 => 15
  | 109, 4 => 14
  | 110, 0 => 6
  | 110, 1 => 9
  | 110, 2 => 9
  | 110, 3 => 9
  | 110, 4 => 9
  | 110, 5 => 8
  | 111, 0 => 5
  | 111, 1 => 7
  | 111, 2 => 7
  | 111, 3 => 7
  | 111, 4 => 7
  | 112, 0 => 3
  | 112, 1 => 3
  | 112, 2 => 3
  | 112, 3 => 3
  | 112, 4 => 3
  | 112, 5 => 3
  | 113, 0 => 2
  | 113, 1 => 2
  | 113, 2 => 2
  | 113, 3 => 2
  | 113, 4 => 2
  | 114, 0 => 0
  | 114, 1 => 0
  | 114, 2 => 0
  | 114, 3 => 0
  | 114, 4 => 0
  | 114, 5 => 0
  | 115, 0 => 0
  | 115, 1 => 0
  | 115, 2 => 0
  | 115, 3 => 0
  | 115, 4 => 0
  | q, u => nominalCut q u
private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 36)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact (block_rank_le_cut 81 12).trans ((rank_le_cut 81 12 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 11).trans ((rank_le_cut 83 11 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 10).trans ((rank_le_cut 84 10 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 11).trans ((rank_le_cut 84 11 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 10).trans ((rank_le_cut 85 10 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 9).trans ((rank_le_cut 86 9 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 10).trans ((rank_le_cut 86 10 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 9).trans ((rank_le_cut 87 9 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 10).trans ((rank_le_cut 87 10 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 8).trans ((rank_le_cut 88 8 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 9).trans ((rank_le_cut 88 9 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 8).trans ((rank_le_cut 89 8 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 9).trans ((rank_le_cut 89 9 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 7).trans ((rank_le_cut 90 7 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 8).trans ((rank_le_cut 90 8 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 9).trans ((rank_le_cut 90 9 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 6).trans ((rank_le_cut 91 6 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 7).trans ((rank_le_cut 91 7 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 8).trans ((rank_le_cut 91 8 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 6).trans ((rank_le_cut 92 6 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 7).trans ((rank_le_cut 92 7 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 8).trans ((rank_le_cut 92 8 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 5).trans ((rank_le_cut 93 5 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 6).trans ((rank_le_cut 93 6 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 7).trans ((rank_le_cut 93 7 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 8).trans ((rank_le_cut 93 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 5).trans ((rank_le_cut 94 5 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 6).trans ((rank_le_cut 94 6 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 7).trans ((rank_le_cut 94 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 4).trans ((rank_le_cut 95 4 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 5).trans ((rank_le_cut 95 5 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 6).trans ((rank_le_cut 95 6 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 7).trans ((rank_le_cut 95 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 4).trans ((rank_le_cut 96 4 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 5).trans ((rank_le_cut 96 5 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 6).trans ((rank_le_cut 96 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 7).trans ((rank_le_cut 96 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 3).trans ((rank_le_cut 97 3 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 4).trans ((rank_le_cut 97 4 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 5).trans ((rank_le_cut 97 5 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 6).trans ((rank_le_cut 97 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 3).trans ((rank_le_cut 98 3 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 4).trans ((rank_le_cut 98 4 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 5).trans ((rank_le_cut 98 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 6).trans ((rank_le_cut 98 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 2).trans ((rank_le_cut 99 2 13).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 3).trans ((rank_le_cut 99 3 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 4).trans ((rank_le_cut 99 4 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 5).trans ((rank_le_cut 99 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 6).trans ((rank_le_cut 99 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 2).trans ((rank_le_cut 100 2 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 3).trans ((rank_le_cut 100 3 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 4).trans ((rank_le_cut 100 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 5).trans ((rank_le_cut 100 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 1).trans ((rank_le_cut 101 1 14).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 2).trans ((rank_le_cut 101 2 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 3).trans ((rank_le_cut 101 3 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 4).trans ((rank_le_cut 101 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 5).trans ((rank_le_cut 101 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 1).trans ((rank_le_cut 102 1 13).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 2).trans ((rank_le_cut 102 2 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 3).trans ((rank_le_cut 102 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 4).trans ((rank_le_cut 102 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 5).trans ((rank_le_cut 102 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 0).trans ((rank_le_cut 103 0 15).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 1).trans ((rank_le_cut 103 1 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 2).trans ((rank_le_cut 103 2 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 3).trans ((rank_le_cut 103 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 4).trans ((rank_le_cut 103 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 0).trans ((rank_le_cut 104 0 14).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 1).trans ((rank_le_cut 104 1 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 2).trans ((rank_le_cut 104 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 3).trans ((rank_le_cut 104 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 4).trans ((rank_le_cut 104 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 5).trans ((rank_le_cut 104 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 0).trans ((rank_le_cut 105 0 13).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 1).trans ((rank_le_cut 105 1 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 2).trans ((rank_le_cut 105 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 3).trans ((rank_le_cut 105 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 4).trans ((rank_le_cut 105 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 0).trans ((rank_le_cut 106 0 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 1).trans ((rank_le_cut 106 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 2).trans ((rank_le_cut 106 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 3).trans ((rank_le_cut 106 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 4).trans ((rank_le_cut 106 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 106 5).trans ((rank_le_cut 106 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 107 0).trans ((rank_le_cut 107 0 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 107 1).trans ((rank_le_cut 107 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 107 2).trans ((rank_le_cut 107 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 107 3).trans ((rank_le_cut 107 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 107 4).trans ((rank_le_cut 107 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 0).trans ((rank_le_cut 108 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 1).trans ((rank_le_cut 108 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 2).trans ((rank_le_cut 108 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 3).trans ((rank_le_cut 108 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 4).trans ((rank_le_cut 108 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 108 5).trans ((rank_le_cut 108 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 109 0).trans ((rank_le_cut 109 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 109 1).trans ((rank_le_cut 109 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 109 2).trans ((rank_le_cut 109 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 109 3).trans ((rank_le_cut 109 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 109 4).trans ((rank_le_cut 109 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 0).trans ((rank_le_cut 110 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 1).trans ((rank_le_cut 110 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 2).trans ((rank_le_cut 110 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 3).trans ((rank_le_cut 110 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 4).trans ((rank_le_cut 110 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 110 5).trans ((rank_le_cut 110 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 111 0).trans ((rank_le_cut 111 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 111 1).trans ((rank_le_cut 111 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 111 2).trans ((rank_le_cut 111 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 111 3).trans ((rank_le_cut 111 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 111 4).trans ((rank_le_cut 111 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 0).trans ((rank_le_cut 112 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 1).trans ((rank_le_cut 112 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 2).trans ((rank_le_cut 112 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 3).trans ((rank_le_cut 112 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 4).trans ((rank_le_cut 112 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 112 5).trans ((rank_le_cut 112 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 113 0).trans ((rank_le_cut 113 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 113 1).trans ((rank_le_cut 113 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 113 2).trans ((rank_le_cut 113 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 113 3).trans ((rank_le_cut 113 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 113 4).trans ((rank_le_cut 113 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 0).trans ((rank_le_cut 114 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 1).trans ((rank_le_cut 114 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 2).trans ((rank_le_cut 114 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 3).trans ((rank_le_cut 114 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 4).trans ((rank_le_cut 114 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 114 5).trans ((rank_le_cut 114 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 115 0).trans ((rank_le_cut 115 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 115 1).trans ((rank_le_cut 115 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 115 2).trans ((rank_le_cut 115 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 115 3).trans ((rank_le_cut 115 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 115 4).trans ((rank_le_cut 115 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)
private def grade (q : ℕ) := total (allowance q) (120 - q)
private def gradeTable : Fin 116 → ℕ := ![84, 249, 492, 810, 1200, 1659, 2184, 2772, 3420, 4125, 4884, 5694, 6552, 7455, 8400, 9384, 10404, 11457, 12474, 13455, 14336, 15120, 15810, 16409, 16920, 17346, 17690, 17955, 18144, 18260, 18306, 18285, 18200, 18054, 17850, 17591, 17280, 16920, 16560, 16200, 15840, 15480, 15120, 14760, 14400, 14040, 13680, 13320, 12960, 12601, 12243, 11887, 11533, 11182, 10834, 10490, 10148, 9808, 9473, 9143, 8819, 8495, 8177, 7866, 7560, 7256, 6960, 6671, 6383, 6104, 5832, 5562, 5302, 5046, 4796, 4556, 4317, 4089, 3864, 3648, 3438, 3233, 3038, 2845, 2662, 2483, 2312, 2147, 1988, 1837, 1690, 1552, 1418, 1292, 1172, 1058, 951, 850, 756, 667, 586, 510, 441, 378, 315, 265, 210, 172, 126, 99, 63, 46, 21, 13, 0, 0]
private theorem grade_0 : grade 0 = 84 := by decide +kernel
private theorem grade_1 : grade 1 = 249 := by decide +kernel
private theorem grade_2 : grade 2 = 492 := by decide +kernel
private theorem grade_3 : grade 3 = 810 := by decide +kernel
private theorem grade_4 : grade 4 = 1200 := by decide +kernel
private theorem grade_5 : grade 5 = 1659 := by decide +kernel
private theorem grade_6 : grade 6 = 2184 := by decide +kernel
private theorem grade_7 : grade 7 = 2772 := by decide +kernel
private theorem grade_8 : grade 8 = 3420 := by decide +kernel
private theorem grade_9 : grade 9 = 4125 := by decide +kernel
private theorem grade_10 : grade 10 = 4884 := by decide +kernel
private theorem grade_11 : grade 11 = 5694 := by decide +kernel
private theorem grade_12 : grade 12 = 6552 := by decide +kernel
private theorem grade_13 : grade 13 = 7455 := by decide +kernel
private theorem grade_14 : grade 14 = 8400 := by decide +kernel
private theorem grade_15 : grade 15 = 9384 := by decide +kernel
private theorem grade_16 : grade 16 = 10404 := by decide +kernel
private theorem grade_17 : grade 17 = 11457 := by decide +kernel
private theorem grade_18 : grade 18 = 12474 := by decide +kernel
private theorem grade_19 : grade 19 = 13455 := by decide +kernel
private theorem grade_20 : grade 20 = 14336 := by decide +kernel
private theorem grade_21 : grade 21 = 15120 := by decide +kernel
private theorem grade_22 : grade 22 = 15810 := by decide +kernel
private theorem grade_23 : grade 23 = 16409 := by decide +kernel
private theorem grade_24 : grade 24 = 16920 := by decide +kernel
private theorem grade_25 : grade 25 = 17346 := by decide +kernel
private theorem grade_26 : grade 26 = 17690 := by decide +kernel
private theorem grade_27 : grade 27 = 17955 := by decide +kernel
private theorem grade_28 : grade 28 = 18144 := by decide +kernel
private theorem grade_29 : grade 29 = 18260 := by decide +kernel
private theorem grade_30 : grade 30 = 18306 := by decide +kernel
private theorem grade_31 : grade 31 = 18285 := by decide +kernel
private theorem grade_32 : grade 32 = 18200 := by decide +kernel
private theorem grade_33 : grade 33 = 18054 := by decide +kernel
private theorem grade_34 : grade 34 = 17850 := by decide +kernel
private theorem grade_35 : grade 35 = 17591 := by decide +kernel
private theorem grade_36 : grade 36 = 17280 := by decide +kernel
private theorem grade_37 : grade 37 = 16920 := by decide +kernel
private theorem grade_38 : grade 38 = 16560 := by decide +kernel
private theorem grade_39 : grade 39 = 16200 := by decide +kernel
private theorem grade_40 : grade 40 = 15840 := by decide +kernel
private theorem grade_41 : grade 41 = 15480 := by decide +kernel
private theorem grade_42 : grade 42 = 15120 := by decide +kernel
private theorem grade_43 : grade 43 = 14760 := by decide +kernel
private theorem grade_44 : grade 44 = 14400 := by decide +kernel
private theorem grade_45 : grade 45 = 14040 := by decide +kernel
private theorem grade_46 : grade 46 = 13680 := by decide +kernel
private theorem grade_47 : grade 47 = 13320 := by decide +kernel
private theorem grade_48 : grade 48 = 12960 := by decide +kernel
private theorem grade_49 : grade 49 = 12601 := by decide +kernel
private theorem grade_50 : grade 50 = 12243 := by decide +kernel
private theorem grade_51 : grade 51 = 11887 := by decide +kernel
private theorem grade_52 : grade 52 = 11533 := by decide +kernel
private theorem grade_53 : grade 53 = 11182 := by decide +kernel
private theorem grade_54 : grade 54 = 10834 := by decide +kernel
private theorem grade_55 : grade 55 = 10490 := by decide +kernel
private theorem grade_56 : grade 56 = 10148 := by decide +kernel
private theorem grade_57 : grade 57 = 9808 := by decide +kernel
private theorem grade_58 : grade 58 = 9473 := by decide +kernel
private theorem grade_59 : grade 59 = 9143 := by decide +kernel
private theorem grade_60 : grade 60 = 8819 := by decide +kernel
private theorem grade_61 : grade 61 = 8495 := by decide +kernel
private theorem grade_62 : grade 62 = 8177 := by decide +kernel
private theorem grade_63 : grade 63 = 7866 := by decide +kernel
private theorem grade_64 : grade 64 = 7560 := by decide +kernel
private theorem grade_65 : grade 65 = 7256 := by decide +kernel
private theorem grade_66 : grade 66 = 6960 := by decide +kernel
private theorem grade_67 : grade 67 = 6671 := by decide +kernel
private theorem grade_68 : grade 68 = 6383 := by decide +kernel
private theorem grade_69 : grade 69 = 6104 := by decide +kernel
private theorem grade_70 : grade 70 = 5832 := by decide +kernel
private theorem grade_71 : grade 71 = 5562 := by decide +kernel
private theorem grade_72 : grade 72 = 5302 := by decide +kernel
private theorem grade_73 : grade 73 = 5046 := by decide +kernel
private theorem grade_74 : grade 74 = 4796 := by decide +kernel
private theorem grade_75 : grade 75 = 4556 := by decide +kernel
private theorem grade_76 : grade 76 = 4317 := by decide +kernel
private theorem grade_77 : grade 77 = 4089 := by decide +kernel
private theorem grade_78 : grade 78 = 3864 := by decide +kernel
private theorem grade_79 : grade 79 = 3648 := by decide +kernel
private theorem grade_80 : grade 80 = 3438 := by decide +kernel
private theorem grade_81 : grade 81 = 3233 := by decide +kernel
private theorem grade_82 : grade 82 = 3038 := by decide +kernel
private theorem grade_83 : grade 83 = 2845 := by decide +kernel
private theorem grade_84 : grade 84 = 2662 := by decide +kernel
private theorem grade_85 : grade 85 = 2483 := by decide +kernel
private theorem grade_86 : grade 86 = 2312 := by decide +kernel
private theorem grade_87 : grade 87 = 2147 := by decide +kernel
private theorem grade_88 : grade 88 = 1988 := by decide +kernel
private theorem grade_89 : grade 89 = 1837 := by decide +kernel
private theorem grade_90 : grade 90 = 1690 := by decide +kernel
private theorem grade_91 : grade 91 = 1552 := by decide +kernel
private theorem grade_92 : grade 92 = 1418 := by decide +kernel
private theorem grade_93 : grade 93 = 1292 := by decide +kernel
private theorem grade_94 : grade 94 = 1172 := by decide +kernel
private theorem grade_95 : grade 95 = 1058 := by decide +kernel
private theorem grade_96 : grade 96 = 951 := by decide +kernel
private theorem grade_97 : grade 97 = 850 := by decide +kernel
private theorem grade_98 : grade 98 = 756 := by decide +kernel
private theorem grade_99 : grade 99 = 667 := by decide +kernel
private theorem grade_100 : grade 100 = 586 := by decide +kernel
private theorem grade_101 : grade 101 = 510 := by decide +kernel
private theorem grade_102 : grade 102 = 441 := by decide +kernel
private theorem grade_103 : grade 103 = 378 := by decide +kernel
private theorem grade_104 : grade 104 = 315 := by decide +kernel
private theorem grade_105 : grade 105 = 265 := by decide +kernel
private theorem grade_106 : grade 106 = 210 := by decide +kernel
private theorem grade_107 : grade 107 = 172 := by decide +kernel
private theorem grade_108 : grade 108 = 126 := by decide +kernel
private theorem grade_109 : grade 109 = 99 := by decide +kernel
private theorem grade_110 : grade 110 = 63 := by decide +kernel
private theorem grade_111 : grade 111 = 46 := by decide +kernel
private theorem grade_112 : grade 112 = 21 := by decide +kernel
private theorem grade_113 : grade 113 = 13 := by decide +kernel
private theorem grade_114 : grade 114 = 0 := by decide +kernel
private theorem grade_115 : grade 115 = 0 := by decide +kernel
private theorem grade_table (q : Fin 116) : grade q.val = gradeTable q := by
  fin_cases q
  · exact grade_0
  · exact grade_1
  · exact grade_2
  · exact grade_3
  · exact grade_4
  · exact grade_5
  · exact grade_6
  · exact grade_7
  · exact grade_8
  · exact grade_9
  · exact grade_10
  · exact grade_11
  · exact grade_12
  · exact grade_13
  · exact grade_14
  · exact grade_15
  · exact grade_16
  · exact grade_17
  · exact grade_18
  · exact grade_19
  · exact grade_20
  · exact grade_21
  · exact grade_22
  · exact grade_23
  · exact grade_24
  · exact grade_25
  · exact grade_26
  · exact grade_27
  · exact grade_28
  · exact grade_29
  · exact grade_30
  · exact grade_31
  · exact grade_32
  · exact grade_33
  · exact grade_34
  · exact grade_35
  · exact grade_36
  · exact grade_37
  · exact grade_38
  · exact grade_39
  · exact grade_40
  · exact grade_41
  · exact grade_42
  · exact grade_43
  · exact grade_44
  · exact grade_45
  · exact grade_46
  · exact grade_47
  · exact grade_48
  · exact grade_49
  · exact grade_50
  · exact grade_51
  · exact grade_52
  · exact grade_53
  · exact grade_54
  · exact grade_55
  · exact grade_56
  · exact grade_57
  · exact grade_58
  · exact grade_59
  · exact grade_60
  · exact grade_61
  · exact grade_62
  · exact grade_63
  · exact grade_64
  · exact grade_65
  · exact grade_66
  · exact grade_67
  · exact grade_68
  · exact grade_69
  · exact grade_70
  · exact grade_71
  · exact grade_72
  · exact grade_73
  · exact grade_74
  · exact grade_75
  · exact grade_76
  · exact grade_77
  · exact grade_78
  · exact grade_79
  · exact grade_80
  · exact grade_81
  · exact grade_82
  · exact grade_83
  · exact grade_84
  · exact grade_85
  · exact grade_86
  · exact grade_87
  · exact grade_88
  · exact grade_89
  · exact grade_90
  · exact grade_91
  · exact grade_92
  · exact grade_93
  · exact grade_94
  · exact grade_95
  · exact grade_96
  · exact grade_97
  · exact grade_98
  · exact grade_99
  · exact grade_100
  · exact grade_101
  · exact grade_102
  · exact grade_103
  · exact grade_104
  · exact grade_105
  · exact grade_106
  · exact grade_107
  · exact grade_108
  · exact grade_109
  · exact grade_110
  · exact grade_111
  · exact grade_112
  · exact grade_113
  · exact grade_114
  · exact grade_115
theorem prefix_bound : CJ0.prefixRank source 116 ≤ 861269 := by
  change (∑ q ∈ range 116, ∑ u ∈ range (120 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 36)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 116, ∑ u ∈ range (120 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 116, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 116, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 861269 := by decide +kernel
end Koala6978.ScalarCore

end MergedScalarGrade6978

section MergedScalarSource6978

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Certified 69.94 order-two scalar source (`m = 84, B = 115, J = 36, C = 17`,
trimmed cap using Hall cuts, prefix rank ≤ 861269, surplus = +33914368). -/

namespace Koala6978.ScalarSource
open Koala6978.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6978 : i4.Source := ⟨84, 115, 36, 17, source.E⟩

theorem small6978_shape : i4.Rz small6978 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179497 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179497 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 116 := by
    intro x hx hq
    have hb : x.q ≤ 115 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 116 ≤ 861269 := prefix_bound
  have hrank := (a9M.proof 179497 small6978 116 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179497 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179497 small6978 hs hw
  have hc : small6978.E.card = 35168 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 2322746 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 814406 := moments.2.2
  have hm : small6978.m = 84 := rfl
  have surplus : i4.n * 861269 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179497 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179497 small6978 w < Fintype.card (i4.apU 179497 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179497) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource

end MergedScalarSource6978
