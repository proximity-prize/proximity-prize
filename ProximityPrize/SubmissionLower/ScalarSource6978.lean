import ProximityPrize.SubmissionLower.ScalarBlocks6978A
import ProximityPrize.SubmissionLower.ScalarBlocks6978B
import ProximityPrize.SubmissionLower.ScalarBlocks6978C
import ProximityPrize.SubmissionLower.ScalarBlocks6978D

section Merged_ScalarGrade6978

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

private def allowance : ℕ → ℕ → ℕ
  | 15, 52 => 129
  | 16, 50 => 142
  | 16, 51 => 140
  | 17, 49 => 153
  | 17, 50 => 150
  | 18, 48 => 163
  | 18, 49 => 159
  | 19, 47 => 172
  | 19, 48 => 167
  | 20, 46 => 180
  | 20, 47 => 174
  | 21, 45 => 187
  | 21, 46 => 180
  | 22, 44 => 193
  | 22, 45 => 185
  | 23, 43 => 198
  | 23, 44 => 189
  | 24, 42 => 202
  | 24, 43 => 192
  | 25, 41 => 205
  | 25, 42 => 194
  | 26, 40 => 207
  | 26, 41 => 195
  | 27, 39 => 208
  | 27, 40 => 195
  | 28, 38 => 208
  | 28, 39 => 195
  | 29, 37 => 208
  | 29, 38 => 195
  | 30, 36 => 208
  | 30, 37 => 195
  | 31, 35 => 208
  | 31, 36 => 195
  | 32, 34 => 208
  | 32, 35 => 195
  | 33, 33 => 208
  | 33, 34 => 195
  | 34, 32 => 208
  | 34, 33 => 195
  | 35, 31 => 208
  | 35, 32 => 195
  | 36, 30 => 208
  | 36, 31 => 195
  | 37, 29 => 208
  | 37, 30 => 195
  | 38, 28 => 208
  | 38, 29 => 195
  | 39, 27 => 208
  | 39, 28 => 195
  | 40, 26 => 208
  | 40, 27 => 195
  | 41, 25 => 207
  | 41, 26 => 195
  | 42, 24 => 206
  | 42, 25 => 195
  | 43, 24 => 195
  | 44, 23 => 194
  | 45, 21 => 199
  | 46, 20 => 196
  | 47, 19 => 192
  | 47, 21 => 181
  | 48, 18 => 188
  | 48, 19 => 186
  | 48, 20 => 180
  | 49, 17 => 183
  | 49, 18 => 183
  | 49, 19 => 178
  | 50, 16 => 178
  | 50, 17 => 179
  | 50, 18 => 176
  | 50, 19 => 168
  | 51, 16 => 175
  | 51, 17 => 173
  | 51, 18 => 167
  | 52, 15 => 170
  | 52, 16 => 170
  | 52, 17 => 165
  | 53, 15 => 166
  | 53, 16 => 163
  | 53, 17 => 155
  | 54, 14 => 162
  | 54, 15 => 160
  | 54, 16 => 154
  | 55, 14 => 157
  | 55, 15 => 152
  | 56, 13 => 153
  | 56, 14 => 150
  | 56, 15 => 143
  | 57, 13 => 147
  | 57, 14 => 142
  | 58, 12 => 144
  | 58, 13 => 140
  | 59, 12 => 138
  | 59, 13 => 131
  | 60, 11 => 135
  | 60, 12 => 130
  | 61, 11 => 128
  | 62, 10 => 126
  | 62, 11 => 120
  | 63, 10 => 119
  | 64, 9 => 116
  | 65, 9 => 109
  | 66, 8 => 108
  | 67, 8 => 99
  | 68, 7 => 96
  | 69, 7 => 88
  | 70, 6 => 84
  | 70, 7 => 80
  | 71, 6 => 77
  | 72, 5 => 72
  | 72, 6 => 70
  | 73, 5 => 66
  | 73, 6 => 63
  | 74, 4 => 60
  | 74, 5 => 60
  | 75, 4 => 55
  | 75, 5 => 54
  | 76, 3 => 48
  | 76, 4 => 50
  | 76, 5 => 48
  | 77, 3 => 44
  | 77, 4 => 45
  | 78, 2 => 36
  | 78, 3 => 40
  | 78, 4 => 40
  | 79, 2 => 33
  | 79, 3 => 36
  | 79, 4 => 35
  | 80, 1 => 24
  | 80, 2 => 30
  | 80, 3 => 32
  | 81, 1 => 22
  | 81, 2 => 27
  | 81, 3 => 28
  | 82, 0 => 12
  | 82, 1 => 20
  | 82, 2 => 24
  | 82, 3 => 24
  | 83, 0 => 10
  | 83, 1 => 17
  | 83, 2 => 20
  | 83, 3 => 19
  | 84, 0 => 9
  | 84, 1 => 15
  | 84, 2 => 17
  | 84, 3 => 15
  | 85, 0 => 7
  | 85, 1 => 11
  | 85, 2 => 12
  | 85, 3 => 11
  | 86, 0 => 6
  | 86, 1 => 9
  | 86, 2 => 9
  | 86, 3 => 8
  | 87, 0 => 4
  | 87, 1 => 5
  | 87, 2 => 5
  | 87, 3 => 5
  | 88, 0 => 3
  | 88, 1 => 3
  | 88, 2 => 3
  | 88, 3 => 3
  | 89, 0 => 1
  | 89, 1 => 1
  | 89, 2 => 1
  | 89, 3 => 1
  | 90, 0 => 0
  | 90, 1 => 0
  | 90, 2 => 0
  | 90, 3 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 28)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact cut_15_52
  · exact cut_16_50
  · exact cut_16_51
  · exact cut_17_49
  · exact cut_17_50
  · exact cut_18_48
  · exact cut_18_49
  · exact cut_19_47
  · exact cut_19_48
  · exact cut_20_46
  · exact cut_20_47
  · exact cut_21_45
  · exact cut_21_46
  · exact cut_22_44
  · exact cut_22_45
  · exact cut_23_43
  · exact cut_23_44
  · exact cut_24_42
  · exact cut_24_43
  · exact cut_25_41
  · exact cut_25_42
  · exact cut_26_40
  · exact cut_26_41
  · exact cut_27_39
  · exact cut_27_40
  · exact cut_28_38
  · exact cut_28_39
  · exact cut_29_37
  · exact cut_29_38
  · exact cut_30_36
  · exact cut_30_37
  · exact cut_31_35
  · exact cut_31_36
  · exact cut_32_34
  · exact cut_32_35
  · exact cut_33_33
  · exact cut_33_34
  · exact cut_34_32
  · exact cut_34_33
  · exact cut_35_31
  · exact cut_35_32
  · exact cut_36_30
  · exact cut_36_31
  · exact cut_37_29
  · exact cut_37_30
  · exact cut_38_28
  · exact cut_38_29
  · exact cut_39_27
  · exact cut_39_28
  · exact cut_40_26
  · exact cut_40_27
  · exact cut_41_25
  · exact cut_41_26
  · exact cut_42_24
  · exact cut_42_25
  · exact cut_43_24
  · exact cut_44_23
  · exact cut_45_21
  · exact cut_46_20
  · exact cut_47_19
  · exact cut_47_21
  · exact cut_48_18
  · exact cut_48_19
  · exact cut_48_20
  · exact cut_49_17
  · exact cut_49_18
  · exact cut_49_19
  · exact cut_50_16
  · exact cut_50_17
  · exact cut_50_18
  · exact cut_50_19
  · exact cut_51_16
  · exact cut_51_17
  · exact cut_51_18
  · exact cut_52_15
  · exact cut_52_16
  · exact cut_52_17
  · exact cut_53_15
  · exact cut_53_16
  · exact cut_53_17
  · exact cut_54_14
  · exact cut_54_15
  · exact cut_54_16
  · exact cut_55_14
  · exact cut_55_15
  · exact cut_56_13
  · exact cut_56_14
  · exact cut_56_15
  · exact cut_57_13
  · exact cut_57_14
  · exact cut_58_12
  · exact cut_58_13
  · exact cut_59_12
  · exact cut_59_13
  · exact cut_60_11
  · exact cut_60_12
  · exact cut_61_11
  · exact cut_62_10
  · exact cut_62_11
  · exact cut_63_10
  · exact cut_64_9
  · exact cut_65_9
  · exact (block_rank_le_cut 66 8).trans ((rank_le_cut 66 8 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 67 8).trans ((rank_le_cut 67 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 68 7).trans ((rank_le_cut 68 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 69 7).trans ((rank_le_cut 69 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 6).trans ((rank_le_cut 70 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 7).trans ((rank_le_cut 70 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 6).trans ((rank_le_cut 71 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 5).trans ((rank_le_cut 72 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 6).trans ((rank_le_cut 72 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 5).trans ((rank_le_cut 73 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 6).trans ((rank_le_cut 73 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 4).trans ((rank_le_cut 74 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 5).trans ((rank_le_cut 74 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 4).trans ((rank_le_cut 75 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 5).trans ((rank_le_cut 75 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 3).trans ((rank_le_cut 76 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 4).trans ((rank_le_cut 76 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 5).trans ((rank_le_cut 76 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 3).trans ((rank_le_cut 77 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 4).trans ((rank_le_cut 77 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 2).trans ((rank_le_cut 78 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 3).trans ((rank_le_cut 78 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 4).trans ((rank_le_cut 78 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 2).trans ((rank_le_cut 79 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 3).trans ((rank_le_cut 79 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 4).trans ((rank_le_cut 79 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 1).trans ((rank_le_cut 80 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 2).trans ((rank_le_cut 80 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 3).trans ((rank_le_cut 80 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 1).trans ((rank_le_cut 81 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 2).trans ((rank_le_cut 81 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 3).trans ((rank_le_cut 81 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 0).trans ((rank_le_cut 82 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 1).trans ((rank_le_cut 82 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 3).trans ((rank_le_cut 82 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 0).trans ((rank_le_cut 83 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 1).trans ((rank_le_cut 83 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 3).trans ((rank_le_cut 83 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 0).trans ((rank_le_cut 84 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 3).trans ((rank_le_cut 84 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 0).trans ((rank_le_cut 85 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 3).trans ((rank_le_cut 85 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 3).trans ((rank_le_cut 86 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 0).trans ((rank_le_cut 87 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 1).trans ((rank_le_cut 87 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 2).trans ((rank_le_cut 87 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 3).trans ((rank_le_cut 87 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 0).trans ((rank_le_cut 88 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 1).trans ((rank_le_cut 88 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 2).trans ((rank_le_cut 88 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 3).trans ((rank_le_cut 88 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 0).trans ((rank_le_cut 89 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 1).trans ((rank_le_cut 89 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 2).trans ((rank_le_cut 89 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 3).trans ((rank_le_cut 89 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 0).trans ((rank_le_cut 90 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 1).trans ((rank_le_cut 90 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 2).trans ((rank_le_cut 90 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (94 - q)
private def gradeTable : Fin 91 → ℕ := ![66, 195, 384, 630, 930, 1281, 1680, 2124, 2610, 3135, 3696, 4290, 4914, 5512, 6084, 6630, 7150, 7595, 7968, 8272, 8510, 8685, 8800, 8858, 8862, 8815, 8720, 8580, 8398, 8177, 7956, 7735, 7514, 7293, 7072, 6851, 6630, 6409, 6188, 5968, 5749, 5531, 5315, 5107, 4896, 4683, 4479, 4278, 4072, 3877, 3686, 3500, 3318, 3141, 2968, 2801, 2637, 2480, 2326, 2179, 2035, 1898, 1764, 1637, 1513, 1396, 1284, 1175, 1072, 974, 880, 793, 709, 632, 558, 491, 427, 370, 316, 268, 224, 185, 150, 116, 90, 63, 45, 26, 15, 5, 0]
private theorem grade_0 : grade 0 = 66 := by decide +kernel
private theorem grade_1 : grade 1 = 195 := by decide +kernel
private theorem grade_2 : grade 2 = 384 := by decide +kernel
private theorem grade_3 : grade 3 = 630 := by decide +kernel
private theorem grade_4 : grade 4 = 930 := by decide +kernel
private theorem grade_5 : grade 5 = 1281 := by decide +kernel
private theorem grade_6 : grade 6 = 1680 := by decide +kernel
private theorem grade_7 : grade 7 = 2124 := by decide +kernel
private theorem grade_8 : grade 8 = 2610 := by decide +kernel
private theorem grade_9 : grade 9 = 3135 := by decide +kernel
private theorem grade_10 : grade 10 = 3696 := by decide +kernel
private theorem grade_11 : grade 11 = 4290 := by decide +kernel
private theorem grade_12 : grade 12 = 4914 := by decide +kernel
private theorem grade_13 : grade 13 = 5512 := by decide +kernel
private theorem grade_14 : grade 14 = 6084 := by decide +kernel
private theorem grade_15 : grade 15 = 6630 := by decide +kernel
private theorem grade_16 : grade 16 = 7150 := by decide +kernel
private theorem grade_17 : grade 17 = 7595 := by decide +kernel
private theorem grade_18 : grade 18 = 7968 := by decide +kernel
private theorem grade_19 : grade 19 = 8272 := by decide +kernel
private theorem grade_20 : grade 20 = 8510 := by decide +kernel
private theorem grade_21 : grade 21 = 8685 := by decide +kernel
private theorem grade_22 : grade 22 = 8800 := by decide +kernel
private theorem grade_23 : grade 23 = 8858 := by decide +kernel
private theorem grade_24 : grade 24 = 8862 := by decide +kernel
private theorem grade_25 : grade 25 = 8815 := by decide +kernel
private theorem grade_26 : grade 26 = 8720 := by decide +kernel
private theorem grade_27 : grade 27 = 8580 := by decide +kernel
private theorem grade_28 : grade 28 = 8398 := by decide +kernel
private theorem grade_29 : grade 29 = 8177 := by decide +kernel
private theorem grade_30 : grade 30 = 7956 := by decide +kernel
private theorem grade_31 : grade 31 = 7735 := by decide +kernel
private theorem grade_32 : grade 32 = 7514 := by decide +kernel
private theorem grade_33 : grade 33 = 7293 := by decide +kernel
private theorem grade_34 : grade 34 = 7072 := by decide +kernel
private theorem grade_35 : grade 35 = 6851 := by decide +kernel
private theorem grade_36 : grade 36 = 6630 := by decide +kernel
private theorem grade_37 : grade 37 = 6409 := by decide +kernel
private theorem grade_38 : grade 38 = 6188 := by decide +kernel
private theorem grade_39 : grade 39 = 5968 := by decide +kernel
private theorem grade_40 : grade 40 = 5749 := by decide +kernel
private theorem grade_41 : grade 41 = 5531 := by decide +kernel
private theorem grade_42 : grade 42 = 5315 := by decide +kernel
private theorem grade_43 : grade 43 = 5107 := by decide +kernel
private theorem grade_44 : grade 44 = 4896 := by decide +kernel
private theorem grade_45 : grade 45 = 4683 := by decide +kernel
private theorem grade_46 : grade 46 = 4479 := by decide +kernel
private theorem grade_47 : grade 47 = 4278 := by decide +kernel
private theorem grade_48 : grade 48 = 4072 := by decide +kernel
private theorem grade_49 : grade 49 = 3877 := by decide +kernel
private theorem grade_50 : grade 50 = 3686 := by decide +kernel
private theorem grade_51 : grade 51 = 3500 := by decide +kernel
private theorem grade_52 : grade 52 = 3318 := by decide +kernel
private theorem grade_53 : grade 53 = 3141 := by decide +kernel
private theorem grade_54 : grade 54 = 2968 := by decide +kernel
private theorem grade_55 : grade 55 = 2801 := by decide +kernel
private theorem grade_56 : grade 56 = 2637 := by decide +kernel
private theorem grade_57 : grade 57 = 2480 := by decide +kernel
private theorem grade_58 : grade 58 = 2326 := by decide +kernel
private theorem grade_59 : grade 59 = 2179 := by decide +kernel
private theorem grade_60 : grade 60 = 2035 := by decide +kernel
private theorem grade_61 : grade 61 = 1898 := by decide +kernel
private theorem grade_62 : grade 62 = 1764 := by decide +kernel
private theorem grade_63 : grade 63 = 1637 := by decide +kernel
private theorem grade_64 : grade 64 = 1513 := by decide +kernel
private theorem grade_65 : grade 65 = 1396 := by decide +kernel
private theorem grade_66 : grade 66 = 1284 := by decide +kernel
private theorem grade_67 : grade 67 = 1175 := by decide +kernel
private theorem grade_68 : grade 68 = 1072 := by decide +kernel
private theorem grade_69 : grade 69 = 974 := by decide +kernel
private theorem grade_70 : grade 70 = 880 := by decide +kernel
private theorem grade_71 : grade 71 = 793 := by decide +kernel
private theorem grade_72 : grade 72 = 709 := by decide +kernel
private theorem grade_73 : grade 73 = 632 := by decide +kernel
private theorem grade_74 : grade 74 = 558 := by decide +kernel
private theorem grade_75 : grade 75 = 491 := by decide +kernel
private theorem grade_76 : grade 76 = 427 := by decide +kernel
private theorem grade_77 : grade 77 = 370 := by decide +kernel
private theorem grade_78 : grade 78 = 316 := by decide +kernel
private theorem grade_79 : grade 79 = 268 := by decide +kernel
private theorem grade_80 : grade 80 = 224 := by decide +kernel
private theorem grade_81 : grade 81 = 185 := by decide +kernel
private theorem grade_82 : grade 82 = 150 := by decide +kernel
private theorem grade_83 : grade 83 = 116 := by decide +kernel
private theorem grade_84 : grade 84 = 90 := by decide +kernel
private theorem grade_85 : grade 85 = 63 := by decide +kernel
private theorem grade_86 : grade 86 = 45 := by decide +kernel
private theorem grade_87 : grade 87 = 26 := by decide +kernel
private theorem grade_88 : grade 88 = 15 := by decide +kernel
private theorem grade_89 : grade 89 = 5 := by decide +kernel
private theorem grade_90 : grade 90 = 0 := by decide +kernel
private theorem grade_table (q : Fin 91) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 91 ≤ 329301 := by
  change (∑ q ∈ range 91, ∑ u ∈ range (94 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 28)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 91, ∑ u ∈ range (94 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 91, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 91, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 329301 := by decide +kernel
end Koala6978.ScalarCore

end Merged_ScalarGrade6978


set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Locked 69.78 order-two scalar source (`m = 66, B = 90, J = 28, C = 12`,
taper `cut(q) = 28 - (q - 81)/2`, prefix rank ≤ 329301, surplus = +1960029). -/

namespace Koala6978.ScalarSource
open Koala6978.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6978 : i4.Source := ⟨66, 90, 28, 12, source.E⟩

theorem small6978_shape : i4.Rz small6978 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179652 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179652 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 91 := by
    intro x hx hq
    have hb : x.q ≤ 90 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 91 ≤ 329301 := prefix_bound
  have hrank := (a9M.proof 179652 small6978 91 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179652 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179652 small6978 hs hw
  have hc : small6978.E.card = 16977 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 877165 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 302824 := moments.2.2
  have hm : small6978.m = 66 := rfl
  have surplus : i4.n * 329301 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179652 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179652 small6978 w < Fintype.card (i4.apU 179652 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179652) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource
