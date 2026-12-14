import ProximityPrize.SubmissionLower.ScalarBlocks6979
import ProximityPrize.SubmissionLower.ScalarBlocks6978A
import ProximityPrize.SubmissionLower.ScalarBlocks6978B
import ProximityPrize.SubmissionLower.ScalarBlocks6978C
import ProximityPrize.SubmissionLower.ScalarBlocks6978D

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

private def allowance : ℕ → ℕ → ℕ
  | 15, 56 => 129
  | 16, 54 => 142
  | 16, 55 => 140
  | 17, 52 => 155
  | 17, 53 => 153
  | 17, 54 => 150
  | 18, 51 => 166
  | 18, 52 => 163
  | 18, 53 => 159
  | 19, 50 => 176
  | 19, 51 => 172
  | 19, 52 => 167
  | 20, 49 => 185
  | 20, 50 => 180
  | 20, 51 => 174
  | 21, 48 => 193
  | 21, 49 => 187
  | 21, 50 => 180
  | 22, 47 => 200
  | 22, 48 => 193
  | 22, 49 => 185
  | 23, 46 => 206
  | 23, 47 => 198
  | 23, 48 => 189
  | 24, 45 => 211
  | 24, 46 => 202
  | 24, 47 => 192
  | 25, 44 => 215
  | 25, 45 => 205
  | 25, 46 => 194
  | 26, 43 => 218
  | 26, 44 => 207
  | 26, 45 => 195
  | 27, 42 => 220
  | 27, 43 => 208
  | 27, 44 => 195
  | 28, 41 => 221
  | 28, 42 => 208
  | 28, 43 => 195
  | 29, 40 => 221
  | 29, 41 => 208
  | 29, 42 => 195
  | 30, 39 => 221
  | 30, 40 => 208
  | 30, 41 => 195
  | 31, 38 => 221
  | 31, 39 => 208
  | 31, 40 => 195
  | 32, 37 => 221
  | 32, 38 => 208
  | 32, 39 => 195
  | 33, 36 => 221
  | 33, 37 => 208
  | 33, 38 => 195
  | 34, 35 => 221
  | 34, 36 => 208
  | 34, 37 => 195
  | 35, 34 => 221
  | 35, 35 => 208
  | 35, 36 => 195
  | 36, 33 => 221
  | 36, 34 => 208
  | 36, 35 => 195
  | 37, 32 => 221
  | 37, 33 => 208
  | 37, 34 => 195
  | 38, 31 => 221
  | 38, 32 => 208
  | 38, 33 => 195
  | 39, 30 => 221
  | 39, 31 => 208
  | 39, 32 => 195
  | 40, 29 => 221
  | 40, 30 => 208
  | 40, 31 => 195
  | 41, 28 => 221
  | 41, 29 => 208
  | 41, 30 => 195
  | 42, 27 => 221
  | 42, 28 => 208
  | 42, 29 => 195
  | 43, 26 => 220
  | 43, 27 => 208
  | 43, 28 => 195
  | 44, 25 => 219
  | 44, 26 => 208
  | 44, 27 => 195
  | 45, 24 => 217
  | 45, 25 => 208
  | 45, 26 => 195
  | 46, 23 => 215
  | 46, 24 => 207
  | 46, 25 => 195
  | 47, 22 => 212
  | 47, 23 => 206
  | 47, 24 => 195
  | 48, 21 => 209
  | 48, 22 => 204
  | 48, 23 => 195
  | 49, 20 => 205
  | 49, 21 => 202
  | 49, 22 => 194
  | 50, 19 => 201
  | 50, 20 => 199
  | 50, 21 => 193
  | 51, 18 => 196
  | 51, 19 => 196
  | 51, 20 => 191
  | 52, 17 => 191
  | 52, 18 => 192
  | 52, 19 => 189
  | 52, 20 => 181
  | 53, 17 => 188
  | 53, 18 => 186
  | 53, 19 => 180
  | 54, 16 => 183
  | 54, 17 => 183
  | 54, 18 => 178
  | 55, 16 => 179
  | 55, 17 => 176
  | 55, 18 => 168
  | 56, 15 => 175
  | 56, 16 => 173
  | 56, 17 => 167
  | 57, 15 => 170
  | 57, 16 => 165
  | 58, 14 => 166
  | 58, 15 => 163
  | 58, 16 => 155
  | 59, 14 => 160
  | 59, 15 => 154
  | 60, 13 => 157
  | 60, 14 => 152
  | 61, 13 => 150
  | 61, 14 => 143
  | 62, 12 => 147
  | 62, 13 => 142
  | 63, 12 => 140
  | 64, 11 => 138
  | 64, 12 => 131
  | 65, 11 => 130
  | 66, 10 => 128
  | 67, 10 => 120
  | 68, 9 => 118
  | 70, 8 => 107
  | 71, 8 => 99
  | 72, 7 => 96
  | 73, 7 => 88
  | 74, 6 => 84
  | 74, 7 => 80
  | 75, 6 => 77
  | 76, 5 => 72
  | 76, 6 => 70
  | 77, 5 => 66
  | 77, 6 => 63
  | 78, 4 => 60
  | 78, 5 => 60
  | 79, 4 => 55
  | 79, 5 => 54
  | 80, 3 => 48
  | 80, 4 => 50
  | 80, 5 => 48
  | 81, 3 => 44
  | 81, 4 => 45
  | 82, 2 => 36
  | 82, 3 => 40
  | 82, 4 => 40
  | 83, 2 => 33
  | 83, 3 => 36
  | 83, 4 => 35
  | 84, 1 => 24
  | 84, 2 => 30
  | 84, 3 => 32
  | 85, 1 => 22
  | 85, 2 => 27
  | 85, 3 => 28
  | 86, 0 => 12
  | 86, 1 => 20
  | 86, 2 => 24
  | 86, 3 => 24
  | 87, 0 => 10
  | 87, 1 => 17
  | 87, 2 => 20
  | 87, 3 => 19
  | 88, 0 => 9
  | 88, 1 => 15
  | 88, 2 => 17
  | 88, 3 => 15
  | 89, 0 => 7
  | 89, 1 => 11
  | 89, 2 => 12
  | 89, 3 => 11
  | 90, 0 => 6
  | 90, 1 => 9
  | 90, 2 => 9
  | 90, 3 => 8
  | 91, 0 => 4
  | 91, 1 => 5
  | 91, 2 => 5
  | 91, 3 => 5
  | 92, 0 => 3
  | 92, 1 => 3
  | 92, 2 => 3
  | 92, 3 => 3
  | 93, 0 => 1
  | 93, 1 => 1
  | 93, 2 => 1
  | 93, 3 => 1
  | 94, 0 => 0
  | 94, 1 => 0
  | 94, 2 => 0
  | 94, 3 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 29)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact tight_15_56
  · exact tight_16_54
  · exact tight_16_55
  · exact tight_17_52
  · exact tight_17_53
  · exact tight_17_54
  · exact tight_18_51
  · exact tight_18_52
  · exact tight_18_53
  · exact tight_19_50
  · exact tight_19_51
  · exact tight_19_52
  · exact tight_20_49
  · exact tight_20_50
  · exact tight_20_51
  · exact tight_21_48
  · exact tight_21_49
  · exact tight_21_50
  · exact tight_22_47
  · exact tight_22_48
  · exact tight_22_49
  · exact tight_23_46
  · exact tight_23_47
  · exact tight_23_48
  · exact tight_24_45
  · exact tight_24_46
  · exact tight_24_47
  · exact tight_25_44
  · exact tight_25_45
  · exact tight_25_46
  · exact tight_26_43
  · exact tight_26_44
  · exact tight_26_45
  · exact tight_27_42
  · exact tight_27_43
  · exact tight_27_44
  · exact tight_28_41
  · exact tight_28_42
  · exact tight_28_43
  · exact tight_29_40
  · exact tight_29_41
  · exact tight_29_42
  · exact tight_30_39
  · exact tight_30_40
  · exact tight_30_41
  · exact tight_31_38
  · exact tight_31_39
  · exact tight_31_40
  · exact tight_32_37
  · exact tight_32_38
  · exact tight_32_39
  · exact tight_33_36
  · exact tight_33_37
  · exact tight_33_38
  · exact tight_34_35
  · exact tight_34_36
  · exact tight_34_37
  · exact tight_35_34
  · exact tight_35_35
  · exact tight_35_36
  · exact tight_36_33
  · exact tight_36_34
  · exact tight_36_35
  · exact tight_37_32
  · exact tight_37_33
  · exact tight_37_34
  · exact tight_38_31
  · exact tight_38_32
  · exact tight_38_33
  · exact tight_39_30
  · exact tight_39_31
  · exact tight_39_32
  · exact tight_40_29
  · exact tight_40_30
  · exact tight_40_31
  · exact tight_41_28
  · exact tight_41_29
  · exact tight_41_30
  · exact tight_42_27
  · exact tight_42_28
  · exact tight_42_29
  · exact tight_43_26
  · exact tight_43_27
  · exact tight_43_28
  · exact tight_44_25
  · exact tight_44_26
  · exact tight_44_27
  · exact tight_45_24
  · exact tight_45_25
  · exact tight_45_26
  · exact tight_46_23
  · exact tight_46_24
  · exact tight_46_25
  · exact tight_47_22
  · exact tight_47_23
  · exact tight_47_24
  · exact tight_48_21
  · exact tight_48_22
  · exact tight_48_23
  · exact tight_49_20
  · exact tight_49_21
  · exact tight_49_22
  · exact tight_50_19
  · exact tight_50_20
  · exact tight_50_21
  · exact tight_51_18
  · exact tight_51_19
  · exact tight_51_20
  · exact tight_52_17
  · exact tight_52_18
  · exact tight_52_19
  · exact tight_52_20
  · exact tight_53_17
  · exact tight_53_18
  · exact tight_53_19
  · exact tight_54_16
  · exact tight_54_17
  · exact tight_54_18
  · exact tight_55_16
  · exact tight_55_17
  · exact tight_55_18
  · exact tight_56_15
  · exact tight_56_16
  · exact tight_56_17
  · exact tight_57_15
  · exact tight_57_16
  · exact tight_58_14
  · exact tight_58_15
  · exact tight_58_16
  · exact tight_59_14
  · exact tight_59_15
  · exact tight_60_13
  · exact tight_60_14
  · exact tight_61_13
  · exact tight_61_14
  · exact tight_62_12
  · exact tight_62_13
  · exact tight_63_12
  · exact tight_64_11
  · exact tight_64_12
  · exact tight_65_11
  · exact tight_66_10
  · exact tight_67_10
  · exact tight_68_9
  · exact tight_70_8
  · exact (block_rank_le_cut 71 8).trans ((rank_le_cut 71 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 7).trans ((rank_le_cut 72 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 7).trans ((rank_le_cut 73 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 6).trans ((rank_le_cut 74 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 7).trans ((rank_le_cut 74 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 6).trans ((rank_le_cut 75 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 5).trans ((rank_le_cut 76 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 6).trans ((rank_le_cut 76 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 5).trans ((rank_le_cut 77 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 6).trans ((rank_le_cut 77 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 4).trans ((rank_le_cut 78 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 5).trans ((rank_le_cut 78 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 4).trans ((rank_le_cut 79 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 5).trans ((rank_le_cut 79 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 3).trans ((rank_le_cut 80 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 4).trans ((rank_le_cut 80 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 5).trans ((rank_le_cut 80 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 3).trans ((rank_le_cut 81 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 4).trans ((rank_le_cut 81 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 3).trans ((rank_le_cut 82 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 4).trans ((rank_le_cut 82 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 3).trans ((rank_le_cut 83 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 4).trans ((rank_le_cut 83 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 3).trans ((rank_le_cut 84 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 3).trans ((rank_le_cut 85 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 3).trans ((rank_le_cut 86 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 0).trans ((rank_le_cut 87 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 1).trans ((rank_le_cut 87 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 2).trans ((rank_le_cut 87 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 3).trans ((rank_le_cut 87 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 0).trans ((rank_le_cut 88 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 1).trans ((rank_le_cut 88 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 2).trans ((rank_le_cut 88 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 3).trans ((rank_le_cut 88 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 0).trans ((rank_le_cut 89 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 1).trans ((rank_le_cut 89 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 2).trans ((rank_le_cut 89 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 3).trans ((rank_le_cut 89 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 0).trans ((rank_le_cut 90 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 1).trans ((rank_le_cut 90 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 2).trans ((rank_le_cut 90 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 0).trans ((rank_le_cut 91 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 1).trans ((rank_le_cut 91 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 2).trans ((rank_le_cut 91 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 3).trans ((rank_le_cut 91 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 0).trans ((rank_le_cut 92 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 1).trans ((rank_le_cut 92 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 2).trans ((rank_le_cut 92 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 3).trans ((rank_le_cut 92 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 0).trans ((rank_le_cut 93 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 1).trans ((rank_le_cut 93 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 2).trans ((rank_le_cut 93 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 3).trans ((rank_le_cut 93 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 0).trans ((rank_le_cut 94 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 1).trans ((rank_le_cut 94 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 2).trans ((rank_le_cut 94 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 3).trans ((rank_le_cut 94 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (98 - q)
private def gradeTable : Fin 95 → ℕ := ![69, 204, 402, 660, 975, 1344, 1764, 2232, 2745, 3300, 3894, 4524, 5187, 5824, 6435, 7020, 7579, 8112, 8568, 8950, 9261, 9504, 9682, 9798, 9855, 9856, 9804, 9702, 9553, 9360, 9126, 8892, 8658, 8424, 8190, 7956, 7722, 7488, 7254, 7020, 6786, 6553, 6321, 6090, 5861, 5634, 5409, 5187, 4968, 4752, 4540, 4332, 4128, 3929, 3734, 3544, 3358, 3178, 3001, 2831, 2664, 2504, 2347, 2198, 2051, 1912, 1776, 1647, 1521, 1403, 1287, 1179, 1074, 976, 881, 794, 709, 632, 558, 491, 427, 370, 316, 268, 224, 185, 150, 116, 90, 63, 45, 26, 15, 5, 0]
private theorem grade_0 : grade 0 = 69 := by decide +kernel
private theorem grade_1 : grade 1 = 204 := by decide +kernel
private theorem grade_2 : grade 2 = 402 := by decide +kernel
private theorem grade_3 : grade 3 = 660 := by decide +kernel
private theorem grade_4 : grade 4 = 975 := by decide +kernel
private theorem grade_5 : grade 5 = 1344 := by decide +kernel
private theorem grade_6 : grade 6 = 1764 := by decide +kernel
private theorem grade_7 : grade 7 = 2232 := by decide +kernel
private theorem grade_8 : grade 8 = 2745 := by decide +kernel
private theorem grade_9 : grade 9 = 3300 := by decide +kernel
private theorem grade_10 : grade 10 = 3894 := by decide +kernel
private theorem grade_11 : grade 11 = 4524 := by decide +kernel
private theorem grade_12 : grade 12 = 5187 := by decide +kernel
private theorem grade_13 : grade 13 = 5824 := by decide +kernel
private theorem grade_14 : grade 14 = 6435 := by decide +kernel
private theorem grade_15 : grade 15 = 7020 := by decide +kernel
private theorem grade_16 : grade 16 = 7579 := by decide +kernel
private theorem grade_17 : grade 17 = 8112 := by decide +kernel
private theorem grade_18 : grade 18 = 8568 := by decide +kernel
private theorem grade_19 : grade 19 = 8950 := by decide +kernel
private theorem grade_20 : grade 20 = 9261 := by decide +kernel
private theorem grade_21 : grade 21 = 9504 := by decide +kernel
private theorem grade_22 : grade 22 = 9682 := by decide +kernel
private theorem grade_23 : grade 23 = 9798 := by decide +kernel
private theorem grade_24 : grade 24 = 9855 := by decide +kernel
private theorem grade_25 : grade 25 = 9856 := by decide +kernel
private theorem grade_26 : grade 26 = 9804 := by decide +kernel
private theorem grade_27 : grade 27 = 9702 := by decide +kernel
private theorem grade_28 : grade 28 = 9553 := by decide +kernel
private theorem grade_29 : grade 29 = 9360 := by decide +kernel
private theorem grade_30 : grade 30 = 9126 := by decide +kernel
private theorem grade_31 : grade 31 = 8892 := by decide +kernel
private theorem grade_32 : grade 32 = 8658 := by decide +kernel
private theorem grade_33 : grade 33 = 8424 := by decide +kernel
private theorem grade_34 : grade 34 = 8190 := by decide +kernel
private theorem grade_35 : grade 35 = 7956 := by decide +kernel
private theorem grade_36 : grade 36 = 7722 := by decide +kernel
private theorem grade_37 : grade 37 = 7488 := by decide +kernel
private theorem grade_38 : grade 38 = 7254 := by decide +kernel
private theorem grade_39 : grade 39 = 7020 := by decide +kernel
private theorem grade_40 : grade 40 = 6786 := by decide +kernel
private theorem grade_41 : grade 41 = 6553 := by decide +kernel
private theorem grade_42 : grade 42 = 6321 := by decide +kernel
private theorem grade_43 : grade 43 = 6090 := by decide +kernel
private theorem grade_44 : grade 44 = 5861 := by decide +kernel
private theorem grade_45 : grade 45 = 5634 := by decide +kernel
private theorem grade_46 : grade 46 = 5409 := by decide +kernel
private theorem grade_47 : grade 47 = 5187 := by decide +kernel
private theorem grade_48 : grade 48 = 4968 := by decide +kernel
private theorem grade_49 : grade 49 = 4752 := by decide +kernel
private theorem grade_50 : grade 50 = 4540 := by decide +kernel
private theorem grade_51 : grade 51 = 4332 := by decide +kernel
private theorem grade_52 : grade 52 = 4128 := by decide +kernel
private theorem grade_53 : grade 53 = 3929 := by decide +kernel
private theorem grade_54 : grade 54 = 3734 := by decide +kernel
private theorem grade_55 : grade 55 = 3544 := by decide +kernel
private theorem grade_56 : grade 56 = 3358 := by decide +kernel
private theorem grade_57 : grade 57 = 3178 := by decide +kernel
private theorem grade_58 : grade 58 = 3001 := by decide +kernel
private theorem grade_59 : grade 59 = 2831 := by decide +kernel
private theorem grade_60 : grade 60 = 2664 := by decide +kernel
private theorem grade_61 : grade 61 = 2504 := by decide +kernel
private theorem grade_62 : grade 62 = 2347 := by decide +kernel
private theorem grade_63 : grade 63 = 2198 := by decide +kernel
private theorem grade_64 : grade 64 = 2051 := by decide +kernel
private theorem grade_65 : grade 65 = 1912 := by decide +kernel
private theorem grade_66 : grade 66 = 1776 := by decide +kernel
private theorem grade_67 : grade 67 = 1647 := by decide +kernel
private theorem grade_68 : grade 68 = 1521 := by decide +kernel
private theorem grade_69 : grade 69 = 1403 := by decide +kernel
private theorem grade_70 : grade 70 = 1287 := by decide +kernel
private theorem grade_71 : grade 71 = 1179 := by decide +kernel
private theorem grade_72 : grade 72 = 1074 := by decide +kernel
private theorem grade_73 : grade 73 = 976 := by decide +kernel
private theorem grade_74 : grade 74 = 881 := by decide +kernel
private theorem grade_75 : grade 75 = 794 := by decide +kernel
private theorem grade_76 : grade 76 = 709 := by decide +kernel
private theorem grade_77 : grade 77 = 632 := by decide +kernel
private theorem grade_78 : grade 78 = 558 := by decide +kernel
private theorem grade_79 : grade 79 = 491 := by decide +kernel
private theorem grade_80 : grade 80 = 427 := by decide +kernel
private theorem grade_81 : grade 81 = 370 := by decide +kernel
private theorem grade_82 : grade 82 = 316 := by decide +kernel
private theorem grade_83 : grade 83 = 268 := by decide +kernel
private theorem grade_84 : grade 84 = 224 := by decide +kernel
private theorem grade_85 : grade 85 = 185 := by decide +kernel
private theorem grade_86 : grade 86 = 150 := by decide +kernel
private theorem grade_87 : grade 87 = 116 := by decide +kernel
private theorem grade_88 : grade 88 = 90 := by decide +kernel
private theorem grade_89 : grade 89 = 63 := by decide +kernel
private theorem grade_90 : grade 90 = 45 := by decide +kernel
private theorem grade_91 : grade 91 = 26 := by decide +kernel
private theorem grade_92 : grade 92 = 15 := by decide +kernel
private theorem grade_93 : grade 93 = 5 := by decide +kernel
private theorem grade_94 : grade 94 = 0 := by decide +kernel
private theorem grade_table (q : Fin 95) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 95 ≤ 381933 := by
  change (∑ q ∈ range 95, ∑ u ∈ range (98 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 29)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 95, ∑ u ∈ range (98 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 95, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 95, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 381933 := by decide +kernel
end Koala6978.ScalarCore
