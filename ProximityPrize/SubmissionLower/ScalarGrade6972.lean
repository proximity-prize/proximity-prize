import ProximityPrize.SubmissionLower.ScalarBlocks6972A
import ProximityPrize.SubmissionLower.ScalarBlocks6972B
import ProximityPrize.SubmissionLower.ScalarBlocks6972C
import ProximityPrize.SubmissionLower.ScalarBlocks6972D

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6972.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

private def allowance : ℕ → ℕ → ℕ
  | 14, 50 => 113
  | 15, 48 => 125
  | 15, 49 => 123
  | 16, 47 => 135
  | 16, 48 => 132
  | 17, 46 => 144
  | 17, 47 => 140
  | 18, 45 => 152
  | 18, 46 => 147
  | 19, 44 => 159
  | 19, 45 => 153
  | 20, 43 => 165
  | 20, 44 => 158
  | 21, 42 => 170
  | 21, 43 => 162
  | 22, 41 => 174
  | 22, 42 => 165
  | 23, 40 => 177
  | 23, 41 => 167
  | 24, 39 => 179
  | 24, 40 => 168
  | 25, 38 => 180
  | 25, 39 => 168
  | 26, 37 => 180
  | 27, 36 => 180
  | 28, 35 => 180
  | 29, 34 => 180
  | 30, 33 => 180
  | 31, 32 => 180
  | 32, 31 => 180
  | 33, 30 => 180
  | 34, 29 => 180
  | 35, 28 => 180
  | 36, 27 => 180
  | 37, 26 => 180
  | 38, 25 => 180
  | 39, 24 => 180
  | 40, 23 => 179
  | 40, 24 => 168
  | 41, 22 => 178
  | 41, 23 => 168
  | 42, 21 => 176
  | 42, 22 => 168
  | 43, 20 => 174
  | 43, 21 => 167
  | 44, 19 => 171
  | 44, 20 => 166
  | 45, 18 => 168
  | 45, 19 => 164
  | 46, 17 => 164
  | 46, 18 => 162
  | 46, 19 => 155
  | 47, 16 => 160
  | 47, 17 => 159
  | 47, 18 => 154
  | 48, 15 => 155
  | 48, 16 => 156
  | 48, 17 => 152
  | 49, 15 => 152
  | 49, 16 => 150
  | 49, 17 => 143
  | 50, 14 => 148
  | 50, 15 => 147
  | 50, 16 => 142
  | 51, 14 => 144
  | 51, 15 => 140
  | 52, 13 => 140
  | 52, 14 => 138
  | 52, 15 => 131
  | 53, 13 => 135
  | 53, 14 => 130
  | 54, 12 => 132
  | 54, 13 => 128
  | 55, 12 => 126
  | 55, 13 => 120
  | 56, 11 => 123
  | 56, 12 => 119
  | 57, 11 => 117
  | 58, 10 => 115
  | 58, 11 => 109
  | 59, 10 => 108
  | 60, 9 => 106
  | 61, 9 => 99
  | 62, 8 => 97
  | 64, 7 => 87
  | 65, 7 => 80
  | 66, 6 => 77
  | 67, 6 => 70
  | 68, 5 => 66
  | 68, 6 => 63
  | 69, 5 => 60
  | 70, 4 => 55
  | 70, 5 => 54
  | 71, 4 => 50
  | 71, 5 => 48
  | 72, 3 => 44
  | 72, 4 => 45
  | 73, 3 => 40
  | 73, 4 => 40
  | 74, 2 => 33
  | 74, 3 => 36
  | 74, 4 => 35
  | 75, 2 => 30
  | 75, 3 => 32
  | 76, 1 => 22
  | 76, 2 => 27
  | 76, 3 => 28
  | 77, 1 => 20
  | 77, 2 => 24
  | 77, 3 => 24
  | 78, 0 => 11
  | 78, 1 => 18
  | 78, 2 => 21
  | 79, 0 => 10
  | 79, 1 => 16
  | 79, 2 => 18
  | 80, 0 => 8
  | 80, 1 => 13
  | 80, 2 => 14
  | 81, 0 => 7
  | 81, 1 => 11
  | 81, 2 => 11
  | 82, 0 => 5
  | 82, 1 => 7
  | 82, 2 => 7
  | 83, 0 => 4
  | 83, 1 => 5
  | 83, 2 => 5
  | 84, 0 => 2
  | 84, 1 => 2
  | 84, 2 => 2
  | 85, 0 => 1
  | 85, 1 => 1
  | 85, 2 => 1
  | 86, 0 => 0
  | 86, 1 => 0
  | 86, 2 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 26)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact cut_14_50
  · exact cut_15_48
  · exact cut_15_49
  · exact cut_16_47
  · exact cut_16_48
  · exact cut_17_46
  · exact cut_17_47
  · exact cut_18_45
  · exact cut_18_46
  · exact cut_19_44
  · exact cut_19_45
  · exact cut_20_43
  · exact cut_20_44
  · exact cut_21_42
  · exact cut_21_43
  · exact cut_22_41
  · exact cut_22_42
  · exact cut_23_40
  · exact cut_23_41
  · exact cut_24_39
  · exact cut_24_40
  · exact cut_25_38
  · exact cut_25_39
  · exact cut_26_37
  · exact cut_27_36
  · exact cut_28_35
  · exact cut_29_34
  · exact cut_30_33
  · exact cut_31_32
  · exact cut_32_31
  · exact cut_33_30
  · exact cut_34_29
  · exact cut_35_28
  · exact cut_36_27
  · exact cut_37_26
  · exact cut_38_25
  · exact cut_39_24
  · exact cut_40_23
  · exact cut_40_24
  · exact cut_41_22
  · exact cut_41_23
  · exact cut_42_21
  · exact cut_42_22
  · exact cut_43_20
  · exact cut_43_21
  · exact cut_44_19
  · exact cut_44_20
  · exact cut_45_18
  · exact cut_45_19
  · exact cut_46_17
  · exact cut_46_18
  · exact cut_46_19
  · exact cut_47_16
  · exact cut_47_17
  · exact cut_47_18
  · exact cut_48_15
  · exact cut_48_16
  · exact cut_48_17
  · exact cut_49_15
  · exact cut_49_16
  · exact cut_49_17
  · exact cut_50_14
  · exact cut_50_15
  · exact cut_50_16
  · exact cut_51_14
  · exact cut_51_15
  · exact cut_52_13
  · exact cut_52_14
  · exact cut_52_15
  · exact cut_53_13
  · exact cut_53_14
  · exact cut_54_12
  · exact cut_54_13
  · exact cut_55_12
  · exact cut_55_13
  · exact cut_56_11
  · exact cut_56_12
  · exact cut_57_11
  · exact cut_58_10
  · exact cut_58_11
  · exact cut_59_10
  · exact cut_60_9
  · exact cut_61_9
  · exact cut_62_8
  · exact cut_64_7
  · exact (block_rank_le_cut 65 7).trans ((rank_le_cut 65 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 66 6).trans ((rank_le_cut 66 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 67 6).trans ((rank_le_cut 67 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 68 5).trans ((rank_le_cut 68 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 68 6).trans ((rank_le_cut 68 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 69 5).trans ((rank_le_cut 69 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 4).trans ((rank_le_cut 70 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 5).trans ((rank_le_cut 70 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 4).trans ((rank_le_cut 71 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 5).trans ((rank_le_cut 71 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 3).trans ((rank_le_cut 72 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 4).trans ((rank_le_cut 72 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 3).trans ((rank_le_cut 73 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 4).trans ((rank_le_cut 73 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 2).trans ((rank_le_cut 74 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 3).trans ((rank_le_cut 74 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 4).trans ((rank_le_cut 74 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 2).trans ((rank_le_cut 75 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 3).trans ((rank_le_cut 75 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 1).trans ((rank_le_cut 76 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 2).trans ((rank_le_cut 76 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 3).trans ((rank_le_cut 76 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 1).trans ((rank_le_cut 77 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 2).trans ((rank_le_cut 77 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 3).trans ((rank_le_cut 77 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 0).trans ((rank_le_cut 78 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 1).trans ((rank_le_cut 78 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 2).trans ((rank_le_cut 78 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 0).trans ((rank_le_cut 79 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 1).trans ((rank_le_cut 79 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 2).trans ((rank_le_cut 79 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 0).trans ((rank_le_cut 80 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 1).trans ((rank_le_cut 80 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 2).trans ((rank_le_cut 80 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 0).trans ((rank_le_cut 81 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 1).trans ((rank_le_cut 81 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 2).trans ((rank_le_cut 81 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 0).trans ((rank_le_cut 82 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 1).trans ((rank_le_cut 82 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 0).trans ((rank_le_cut 83 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 1).trans ((rank_le_cut 83 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 0).trans ((rank_le_cut 84 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 0).trans ((rank_le_cut 85 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (89 - q)
private def gradeTable : Fin 87 → ℕ := ![63, 186, 366, 600, 885, 1218, 1596, 2016, 2475, 2970, 3498, 4056, 4590, 5100, 5586, 6048, 6439, 6762, 7020, 7216, 7353, 7434, 7462, 7440, 7371, 7258, 7105, 6913, 6721, 6529, 6337, 6145, 5953, 5761, 5569, 5377, 5185, 4993, 4802, 4612, 4422, 4235, 4050, 3867, 3687, 3510, 3336, 3166, 3000, 2838, 2680, 2527, 2377, 2233, 2092, 1957, 1825, 1700, 1577, 1461, 1348, 1241, 1137, 1040, 945, 857, 772, 693, 617, 548, 481, 421, 364, 313, 265, 223, 184, 150, 120, 94, 69, 51, 32, 21, 9, 4, 0]
private theorem grade_0 : grade 0 = 63 := by decide +kernel
private theorem grade_1 : grade 1 = 186 := by decide +kernel
private theorem grade_2 : grade 2 = 366 := by decide +kernel
private theorem grade_3 : grade 3 = 600 := by decide +kernel
private theorem grade_4 : grade 4 = 885 := by decide +kernel
private theorem grade_5 : grade 5 = 1218 := by decide +kernel
private theorem grade_6 : grade 6 = 1596 := by decide +kernel
private theorem grade_7 : grade 7 = 2016 := by decide +kernel
private theorem grade_8 : grade 8 = 2475 := by decide +kernel
private theorem grade_9 : grade 9 = 2970 := by decide +kernel
private theorem grade_10 : grade 10 = 3498 := by decide +kernel
private theorem grade_11 : grade 11 = 4056 := by decide +kernel
private theorem grade_12 : grade 12 = 4590 := by decide +kernel
private theorem grade_13 : grade 13 = 5100 := by decide +kernel
private theorem grade_14 : grade 14 = 5586 := by decide +kernel
private theorem grade_15 : grade 15 = 6048 := by decide +kernel
private theorem grade_16 : grade 16 = 6439 := by decide +kernel
private theorem grade_17 : grade 17 = 6762 := by decide +kernel
private theorem grade_18 : grade 18 = 7020 := by decide +kernel
private theorem grade_19 : grade 19 = 7216 := by decide +kernel
private theorem grade_20 : grade 20 = 7353 := by decide +kernel
private theorem grade_21 : grade 21 = 7434 := by decide +kernel
private theorem grade_22 : grade 22 = 7462 := by decide +kernel
private theorem grade_23 : grade 23 = 7440 := by decide +kernel
private theorem grade_24 : grade 24 = 7371 := by decide +kernel
private theorem grade_25 : grade 25 = 7258 := by decide +kernel
private theorem grade_26 : grade 26 = 7105 := by decide +kernel
private theorem grade_27 : grade 27 = 6913 := by decide +kernel
private theorem grade_28 : grade 28 = 6721 := by decide +kernel
private theorem grade_29 : grade 29 = 6529 := by decide +kernel
private theorem grade_30 : grade 30 = 6337 := by decide +kernel
private theorem grade_31 : grade 31 = 6145 := by decide +kernel
private theorem grade_32 : grade 32 = 5953 := by decide +kernel
private theorem grade_33 : grade 33 = 5761 := by decide +kernel
private theorem grade_34 : grade 34 = 5569 := by decide +kernel
private theorem grade_35 : grade 35 = 5377 := by decide +kernel
private theorem grade_36 : grade 36 = 5185 := by decide +kernel
private theorem grade_37 : grade 37 = 4993 := by decide +kernel
private theorem grade_38 : grade 38 = 4802 := by decide +kernel
private theorem grade_39 : grade 39 = 4612 := by decide +kernel
private theorem grade_40 : grade 40 = 4422 := by decide +kernel
private theorem grade_41 : grade 41 = 4235 := by decide +kernel
private theorem grade_42 : grade 42 = 4050 := by decide +kernel
private theorem grade_43 : grade 43 = 3867 := by decide +kernel
private theorem grade_44 : grade 44 = 3687 := by decide +kernel
private theorem grade_45 : grade 45 = 3510 := by decide +kernel
private theorem grade_46 : grade 46 = 3336 := by decide +kernel
private theorem grade_47 : grade 47 = 3166 := by decide +kernel
private theorem grade_48 : grade 48 = 3000 := by decide +kernel
private theorem grade_49 : grade 49 = 2838 := by decide +kernel
private theorem grade_50 : grade 50 = 2680 := by decide +kernel
private theorem grade_51 : grade 51 = 2527 := by decide +kernel
private theorem grade_52 : grade 52 = 2377 := by decide +kernel
private theorem grade_53 : grade 53 = 2233 := by decide +kernel
private theorem grade_54 : grade 54 = 2092 := by decide +kernel
private theorem grade_55 : grade 55 = 1957 := by decide +kernel
private theorem grade_56 : grade 56 = 1825 := by decide +kernel
private theorem grade_57 : grade 57 = 1700 := by decide +kernel
private theorem grade_58 : grade 58 = 1577 := by decide +kernel
private theorem grade_59 : grade 59 = 1461 := by decide +kernel
private theorem grade_60 : grade 60 = 1348 := by decide +kernel
private theorem grade_61 : grade 61 = 1241 := by decide +kernel
private theorem grade_62 : grade 62 = 1137 := by decide +kernel
private theorem grade_63 : grade 63 = 1040 := by decide +kernel
private theorem grade_64 : grade 64 = 945 := by decide +kernel
private theorem grade_65 : grade 65 = 857 := by decide +kernel
private theorem grade_66 : grade 66 = 772 := by decide +kernel
private theorem grade_67 : grade 67 = 693 := by decide +kernel
private theorem grade_68 : grade 68 = 617 := by decide +kernel
private theorem grade_69 : grade 69 = 548 := by decide +kernel
private theorem grade_70 : grade 70 = 481 := by decide +kernel
private theorem grade_71 : grade 71 = 421 := by decide +kernel
private theorem grade_72 : grade 72 = 364 := by decide +kernel
private theorem grade_73 : grade 73 = 313 := by decide +kernel
private theorem grade_74 : grade 74 = 265 := by decide +kernel
private theorem grade_75 : grade 75 = 223 := by decide +kernel
private theorem grade_76 : grade 76 = 184 := by decide +kernel
private theorem grade_77 : grade 77 = 150 := by decide +kernel
private theorem grade_78 : grade 78 = 120 := by decide +kernel
private theorem grade_79 : grade 79 = 94 := by decide +kernel
private theorem grade_80 : grade 80 = 69 := by decide +kernel
private theorem grade_81 : grade 81 = 51 := by decide +kernel
private theorem grade_82 : grade 82 = 32 := by decide +kernel
private theorem grade_83 : grade 83 = 21 := by decide +kernel
private theorem grade_84 : grade 84 = 9 := by decide +kernel
private theorem grade_85 : grade 85 = 4 := by decide +kernel
private theorem grade_86 : grade 86 = 0 := by decide +kernel
private theorem grade_table (q : Fin 87) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 87 ≤ 263549 := by
  change (∑ q ∈ range 87, ∑ u ∈ range (89 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 26)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 87, ∑ u ∈ range (89 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 87, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 87, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 263549 := by decide +kernel
end Koala6972.ScalarCore
