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
  | 15, 55 => 129
  | 16, 53 => 142
  | 16, 54 => 140
  | 17, 51 => 155
  | 17, 52 => 153
  | 17, 53 => 150
  | 18, 50 => 166
  | 18, 51 => 163
  | 18, 52 => 159
  | 19, 49 => 176
  | 19, 50 => 172
  | 19, 51 => 167
  | 20, 48 => 185
  | 20, 49 => 180
  | 20, 50 => 174
  | 21, 47 => 193
  | 21, 48 => 187
  | 21, 49 => 180
  | 22, 46 => 200
  | 22, 47 => 193
  | 22, 48 => 185
  | 23, 45 => 206
  | 23, 46 => 198
  | 23, 47 => 189
  | 24, 44 => 211
  | 24, 45 => 202
  | 24, 46 => 192
  | 25, 43 => 215
  | 25, 44 => 205
  | 25, 45 => 194
  | 26, 42 => 218
  | 26, 43 => 207
  | 26, 44 => 195
  | 27, 41 => 220
  | 27, 42 => 208
  | 27, 43 => 195
  | 28, 40 => 221
  | 28, 41 => 208
  | 28, 42 => 195
  | 29, 39 => 221
  | 29, 40 => 208
  | 29, 41 => 195
  | 30, 38 => 221
  | 30, 39 => 208
  | 30, 40 => 195
  | 31, 37 => 221
  | 31, 38 => 208
  | 31, 39 => 195
  | 32, 36 => 221
  | 32, 37 => 208
  | 32, 38 => 195
  | 33, 35 => 221
  | 33, 36 => 208
  | 33, 37 => 195
  | 34, 34 => 221
  | 34, 35 => 208
  | 34, 36 => 195
  | 35, 33 => 221
  | 35, 34 => 208
  | 35, 35 => 195
  | 36, 32 => 221
  | 36, 33 => 208
  | 36, 34 => 195
  | 37, 31 => 221
  | 37, 32 => 208
  | 37, 33 => 195
  | 38, 30 => 221
  | 38, 31 => 208
  | 38, 32 => 195
  | 39, 29 => 221
  | 39, 30 => 208
  | 39, 31 => 195
  | 40, 28 => 221
  | 40, 29 => 208
  | 40, 30 => 195
  | 41, 27 => 221
  | 41, 28 => 208
  | 41, 29 => 195
  | 42, 26 => 220
  | 42, 27 => 208
  | 42, 28 => 195
  | 43, 25 => 219
  | 43, 26 => 208
  | 43, 27 => 195
  | 44, 24 => 217
  | 44, 25 => 208
  | 44, 26 => 195
  | 45, 23 => 215
  | 45, 24 => 207
  | 45, 25 => 195
  | 46, 22 => 212
  | 46, 23 => 206
  | 46, 24 => 195
  | 47, 21 => 209
  | 47, 22 => 204
  | 47, 23 => 195
  | 48, 20 => 205
  | 48, 21 => 202
  | 48, 22 => 194
  | 49, 19 => 201
  | 49, 20 => 199
  | 49, 21 => 193
  | 50, 18 => 196
  | 50, 19 => 196
  | 50, 20 => 191
  | 51, 17 => 191
  | 51, 18 => 192
  | 51, 19 => 189
  | 51, 20 => 181
  | 52, 17 => 188
  | 52, 18 => 186
  | 52, 19 => 180
  | 53, 16 => 183
  | 53, 17 => 183
  | 53, 18 => 178
  | 54, 16 => 179
  | 54, 17 => 176
  | 54, 18 => 168
  | 55, 15 => 175
  | 55, 16 => 173
  | 55, 17 => 167
  | 56, 15 => 170
  | 56, 16 => 165
  | 57, 14 => 166
  | 57, 15 => 163
  | 57, 16 => 155
  | 58, 14 => 160
  | 58, 15 => 154
  | 59, 13 => 157
  | 59, 14 => 152
  | 60, 13 => 150
  | 60, 14 => 143
  | 61, 12 => 147
  | 61, 13 => 142
  | 62, 12 => 140
  | 63, 11 => 138
  | 63, 12 => 131
  | 64, 11 => 130
  | 65, 10 => 128
  | 66, 10 => 120
  | 67, 9 => 118
  | 69, 8 => 107
  | 70, 8 => 99
  | 71, 7 => 96
  | 72, 7 => 88
  | 73, 6 => 84
  | 73, 7 => 80
  | 74, 6 => 77
  | 75, 5 => 72
  | 75, 6 => 70
  | 76, 5 => 66
  | 76, 6 => 63
  | 77, 4 => 60
  | 77, 5 => 60
  | 78, 4 => 55
  | 78, 5 => 54
  | 79, 3 => 48
  | 79, 4 => 50
  | 79, 5 => 48
  | 80, 3 => 44
  | 80, 4 => 45
  | 81, 2 => 36
  | 81, 3 => 40
  | 81, 4 => 40
  | 82, 2 => 33
  | 82, 3 => 36
  | 82, 4 => 35
  | 83, 1 => 24
  | 83, 2 => 30
  | 83, 3 => 32
  | 84, 1 => 21
  | 84, 2 => 26
  | 84, 3 => 27
  | 84, 4 => 24
  | 85, 0 => 11
  | 85, 1 => 19
  | 85, 2 => 23
  | 85, 3 => 23
  | 86, 0 => 9
  | 86, 1 => 15
  | 86, 2 => 18
  | 86, 3 => 17
  | 86, 4 => 15
  | 87, 0 => 8
  | 87, 1 => 13
  | 87, 2 => 15
  | 87, 3 => 14
  | 88, 0 => 6
  | 88, 1 => 9
  | 88, 2 => 9
  | 88, 3 => 9
  | 88, 4 => 8
  | 89, 0 => 5
  | 89, 1 => 7
  | 89, 2 => 7
  | 89, 3 => 7
  | 90, 0 => 3
  | 90, 1 => 3
  | 90, 2 => 3
  | 90, 3 => 3
  | 90, 4 => 3
  | 91, 0 => 2
  | 91, 1 => 2
  | 91, 2 => 2
  | 91, 3 => 2
  | 92, 0 => 0
  | 92, 1 => 0
  | 92, 2 => 0
  | 92, 3 => 0
  | 92, 4 => 0
  | 93, 0 => 0
  | 93, 1 => 0
  | 93, 2 => 0
  | 93, 3 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 29)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact tight_15_55
  · exact tight_16_53
  · exact tight_16_54
  · exact tight_17_51
  · exact tight_17_52
  · exact tight_17_53
  · exact tight_18_50
  · exact tight_18_51
  · exact tight_18_52
  · exact tight_19_49
  · exact tight_19_50
  · exact tight_19_51
  · exact tight_20_48
  · exact tight_20_49
  · exact tight_20_50
  · exact tight_21_47
  · exact tight_21_48
  · exact tight_21_49
  · exact tight_22_46
  · exact tight_22_47
  · exact tight_22_48
  · exact tight_23_45
  · exact tight_23_46
  · exact tight_23_47
  · exact tight_24_44
  · exact tight_24_45
  · exact tight_24_46
  · exact tight_25_43
  · exact tight_25_44
  · exact tight_25_45
  · exact tight_26_42
  · exact tight_26_43
  · exact tight_26_44
  · exact tight_27_41
  · exact tight_27_42
  · exact tight_27_43
  · exact tight_28_40
  · exact tight_28_41
  · exact tight_28_42
  · exact tight_29_39
  · exact tight_29_40
  · exact tight_29_41
  · exact tight_30_38
  · exact tight_30_39
  · exact tight_30_40
  · exact tight_31_37
  · exact tight_31_38
  · exact tight_31_39
  · exact tight_32_36
  · exact tight_32_37
  · exact tight_32_38
  · exact tight_33_35
  · exact tight_33_36
  · exact tight_33_37
  · exact tight_34_34
  · exact tight_34_35
  · exact tight_34_36
  · exact tight_35_33
  · exact tight_35_34
  · exact tight_35_35
  · exact tight_36_32
  · exact tight_36_33
  · exact tight_36_34
  · exact tight_37_31
  · exact tight_37_32
  · exact tight_37_33
  · exact tight_38_30
  · exact tight_38_31
  · exact tight_38_32
  · exact tight_39_29
  · exact tight_39_30
  · exact tight_39_31
  · exact tight_40_28
  · exact tight_40_29
  · exact tight_40_30
  · exact tight_41_27
  · exact tight_41_28
  · exact tight_41_29
  · exact tight_42_26
  · exact tight_42_27
  · exact tight_42_28
  · exact tight_43_25
  · exact tight_43_26
  · exact tight_43_27
  · exact tight_44_24
  · exact tight_44_25
  · exact tight_44_26
  · exact tight_45_23
  · exact tight_45_24
  · exact tight_45_25
  · exact tight_46_22
  · exact tight_46_23
  · exact tight_46_24
  · exact tight_47_21
  · exact tight_47_22
  · exact tight_47_23
  · exact tight_48_20
  · exact tight_48_21
  · exact tight_48_22
  · exact tight_49_19
  · exact tight_49_20
  · exact tight_49_21
  · exact tight_50_18
  · exact tight_50_19
  · exact tight_50_20
  · exact tight_51_17
  · exact tight_51_18
  · exact tight_51_19
  · exact tight_51_20
  · exact tight_52_17
  · exact tight_52_18
  · exact tight_52_19
  · exact tight_53_16
  · exact tight_53_17
  · exact tight_53_18
  · exact tight_54_16
  · exact tight_54_17
  · exact tight_54_18
  · exact tight_55_15
  · exact tight_55_16
  · exact tight_55_17
  · exact tight_56_15
  · exact tight_56_16
  · exact tight_57_14
  · exact tight_57_15
  · exact tight_57_16
  · exact tight_58_14
  · exact tight_58_15
  · exact tight_59_13
  · exact tight_59_14
  · exact tight_60_13
  · exact tight_60_14
  · exact tight_61_12
  · exact tight_61_13
  · exact tight_62_12
  · exact tight_63_11
  · exact tight_63_12
  · exact tight_64_11
  · exact tight_65_10
  · exact tight_66_10
  · exact tight_67_9
  · exact tight_69_8
  · exact (block_rank_le_cut 70 8).trans ((rank_le_cut 70 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 7).trans ((rank_le_cut 71 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 7).trans ((rank_le_cut 72 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 6).trans ((rank_le_cut 73 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 7).trans ((rank_le_cut 73 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 6).trans ((rank_le_cut 74 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 5).trans ((rank_le_cut 75 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 6).trans ((rank_le_cut 75 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 5).trans ((rank_le_cut 76 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 6).trans ((rank_le_cut 76 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 4).trans ((rank_le_cut 77 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 5).trans ((rank_le_cut 77 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 4).trans ((rank_le_cut 78 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 5).trans ((rank_le_cut 78 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 3).trans ((rank_le_cut 79 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 4).trans ((rank_le_cut 79 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 5).trans ((rank_le_cut 79 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 3).trans ((rank_le_cut 80 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 4).trans ((rank_le_cut 80 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 2).trans ((rank_le_cut 81 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 3).trans ((rank_le_cut 81 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 4).trans ((rank_le_cut 81 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 3).trans ((rank_le_cut 82 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 4).trans ((rank_le_cut 82 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 1).trans ((rank_le_cut 83 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 3).trans ((rank_le_cut 83 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 3).trans ((rank_le_cut 84 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 4).trans ((rank_le_cut 84 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 0).trans ((rank_le_cut 85 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 3).trans ((rank_le_cut 85 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 3).trans ((rank_le_cut 86 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 4).trans ((rank_le_cut 86 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 0).trans ((rank_le_cut 87 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 1).trans ((rank_le_cut 87 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 2).trans ((rank_le_cut 87 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 3).trans ((rank_le_cut 87 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 0).trans ((rank_le_cut 88 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 1).trans ((rank_le_cut 88 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 2).trans ((rank_le_cut 88 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 3).trans ((rank_le_cut 88 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 4).trans ((rank_le_cut 88 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 0).trans ((rank_le_cut 89 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 1).trans ((rank_le_cut 89 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 2).trans ((rank_le_cut 89 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 3).trans ((rank_le_cut 89 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 0).trans ((rank_le_cut 90 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 1).trans ((rank_le_cut 90 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 2).trans ((rank_le_cut 90 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 4).trans ((rank_le_cut 90 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 0).trans ((rank_le_cut 91 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 1).trans ((rank_le_cut 91 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 2).trans ((rank_le_cut 91 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 3).trans ((rank_le_cut 91 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 0).trans ((rank_le_cut 92 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 1).trans ((rank_le_cut 92 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 2).trans ((rank_le_cut 92 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 3).trans ((rank_le_cut 92 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 4).trans ((rank_le_cut 92 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 0).trans ((rank_le_cut 93 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 1).trans ((rank_le_cut 93 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 2).trans ((rank_le_cut 93 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 3).trans ((rank_le_cut 93 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (97 - q)
private def gradeTable : Fin 94 → ℕ := ![68, 201, 396, 650, 960, 1323, 1736, 2196, 2700, 3245, 3828, 4446, 5096, 5720, 6318, 6890, 7436, 7956, 8400, 8771, 9072, 9306, 9476, 9585, 9636, 9632, 9576, 9471, 9320, 9126, 8892, 8658, 8424, 8190, 7956, 7722, 7488, 7254, 7020, 6786, 6553, 6321, 6090, 5861, 5634, 5409, 5187, 4968, 4752, 4540, 4332, 4128, 3929, 3734, 3544, 3358, 3178, 3001, 2831, 2664, 2504, 2347, 2198, 2051, 1912, 1776, 1647, 1521, 1403, 1287, 1179, 1074, 976, 881, 794, 709, 632, 558, 491, 427, 370, 316, 268, 224, 180, 146, 108, 84, 54, 39, 18, 11, 0, 0]
private theorem grade_0 : grade 0 = 68 := by decide +kernel
private theorem grade_1 : grade 1 = 201 := by decide +kernel
private theorem grade_2 : grade 2 = 396 := by decide +kernel
private theorem grade_3 : grade 3 = 650 := by decide +kernel
private theorem grade_4 : grade 4 = 960 := by decide +kernel
private theorem grade_5 : grade 5 = 1323 := by decide +kernel
private theorem grade_6 : grade 6 = 1736 := by decide +kernel
private theorem grade_7 : grade 7 = 2196 := by decide +kernel
private theorem grade_8 : grade 8 = 2700 := by decide +kernel
private theorem grade_9 : grade 9 = 3245 := by decide +kernel
private theorem grade_10 : grade 10 = 3828 := by decide +kernel
private theorem grade_11 : grade 11 = 4446 := by decide +kernel
private theorem grade_12 : grade 12 = 5096 := by decide +kernel
private theorem grade_13 : grade 13 = 5720 := by decide +kernel
private theorem grade_14 : grade 14 = 6318 := by decide +kernel
private theorem grade_15 : grade 15 = 6890 := by decide +kernel
private theorem grade_16 : grade 16 = 7436 := by decide +kernel
private theorem grade_17 : grade 17 = 7956 := by decide +kernel
private theorem grade_18 : grade 18 = 8400 := by decide +kernel
private theorem grade_19 : grade 19 = 8771 := by decide +kernel
private theorem grade_20 : grade 20 = 9072 := by decide +kernel
private theorem grade_21 : grade 21 = 9306 := by decide +kernel
private theorem grade_22 : grade 22 = 9476 := by decide +kernel
private theorem grade_23 : grade 23 = 9585 := by decide +kernel
private theorem grade_24 : grade 24 = 9636 := by decide +kernel
private theorem grade_25 : grade 25 = 9632 := by decide +kernel
private theorem grade_26 : grade 26 = 9576 := by decide +kernel
private theorem grade_27 : grade 27 = 9471 := by decide +kernel
private theorem grade_28 : grade 28 = 9320 := by decide +kernel
private theorem grade_29 : grade 29 = 9126 := by decide +kernel
private theorem grade_30 : grade 30 = 8892 := by decide +kernel
private theorem grade_31 : grade 31 = 8658 := by decide +kernel
private theorem grade_32 : grade 32 = 8424 := by decide +kernel
private theorem grade_33 : grade 33 = 8190 := by decide +kernel
private theorem grade_34 : grade 34 = 7956 := by decide +kernel
private theorem grade_35 : grade 35 = 7722 := by decide +kernel
private theorem grade_36 : grade 36 = 7488 := by decide +kernel
private theorem grade_37 : grade 37 = 7254 := by decide +kernel
private theorem grade_38 : grade 38 = 7020 := by decide +kernel
private theorem grade_39 : grade 39 = 6786 := by decide +kernel
private theorem grade_40 : grade 40 = 6553 := by decide +kernel
private theorem grade_41 : grade 41 = 6321 := by decide +kernel
private theorem grade_42 : grade 42 = 6090 := by decide +kernel
private theorem grade_43 : grade 43 = 5861 := by decide +kernel
private theorem grade_44 : grade 44 = 5634 := by decide +kernel
private theorem grade_45 : grade 45 = 5409 := by decide +kernel
private theorem grade_46 : grade 46 = 5187 := by decide +kernel
private theorem grade_47 : grade 47 = 4968 := by decide +kernel
private theorem grade_48 : grade 48 = 4752 := by decide +kernel
private theorem grade_49 : grade 49 = 4540 := by decide +kernel
private theorem grade_50 : grade 50 = 4332 := by decide +kernel
private theorem grade_51 : grade 51 = 4128 := by decide +kernel
private theorem grade_52 : grade 52 = 3929 := by decide +kernel
private theorem grade_53 : grade 53 = 3734 := by decide +kernel
private theorem grade_54 : grade 54 = 3544 := by decide +kernel
private theorem grade_55 : grade 55 = 3358 := by decide +kernel
private theorem grade_56 : grade 56 = 3178 := by decide +kernel
private theorem grade_57 : grade 57 = 3001 := by decide +kernel
private theorem grade_58 : grade 58 = 2831 := by decide +kernel
private theorem grade_59 : grade 59 = 2664 := by decide +kernel
private theorem grade_60 : grade 60 = 2504 := by decide +kernel
private theorem grade_61 : grade 61 = 2347 := by decide +kernel
private theorem grade_62 : grade 62 = 2198 := by decide +kernel
private theorem grade_63 : grade 63 = 2051 := by decide +kernel
private theorem grade_64 : grade 64 = 1912 := by decide +kernel
private theorem grade_65 : grade 65 = 1776 := by decide +kernel
private theorem grade_66 : grade 66 = 1647 := by decide +kernel
private theorem grade_67 : grade 67 = 1521 := by decide +kernel
private theorem grade_68 : grade 68 = 1403 := by decide +kernel
private theorem grade_69 : grade 69 = 1287 := by decide +kernel
private theorem grade_70 : grade 70 = 1179 := by decide +kernel
private theorem grade_71 : grade 71 = 1074 := by decide +kernel
private theorem grade_72 : grade 72 = 976 := by decide +kernel
private theorem grade_73 : grade 73 = 881 := by decide +kernel
private theorem grade_74 : grade 74 = 794 := by decide +kernel
private theorem grade_75 : grade 75 = 709 := by decide +kernel
private theorem grade_76 : grade 76 = 632 := by decide +kernel
private theorem grade_77 : grade 77 = 558 := by decide +kernel
private theorem grade_78 : grade 78 = 491 := by decide +kernel
private theorem grade_79 : grade 79 = 427 := by decide +kernel
private theorem grade_80 : grade 80 = 370 := by decide +kernel
private theorem grade_81 : grade 81 = 316 := by decide +kernel
private theorem grade_82 : grade 82 = 268 := by decide +kernel
private theorem grade_83 : grade 83 = 224 := by decide +kernel
private theorem grade_84 : grade 84 = 180 := by decide +kernel
private theorem grade_85 : grade 85 = 146 := by decide +kernel
private theorem grade_86 : grade 86 = 108 := by decide +kernel
private theorem grade_87 : grade 87 = 84 := by decide +kernel
private theorem grade_88 : grade 88 = 54 := by decide +kernel
private theorem grade_89 : grade 89 = 39 := by decide +kernel
private theorem grade_90 : grade 90 = 18 := by decide +kernel
private theorem grade_91 : grade 91 = 11 := by decide +kernel
private theorem grade_92 : grade 92 = 0 := by decide +kernel
private theorem grade_93 : grade 93 = 0 := by decide +kernel
private theorem grade_table (q : Fin 94) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 94 ≤ 369125 := by
  change (∑ q ∈ range 94, ∑ u ∈ range (97 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 29)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 94, ∑ u ∈ range (97 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 94, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 94, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 369125 := by decide +kernel
end Koala6978.ScalarCore
