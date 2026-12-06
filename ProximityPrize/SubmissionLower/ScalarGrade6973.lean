import ProximityPrize.SubmissionLower.ScalarBlocks6973A
import ProximityPrize.SubmissionLower.ScalarBlocks6973B
import ProximityPrize.SubmissionLower.ScalarBlocks6973C
import ProximityPrize.SubmissionLower.ScalarBlocks6973D

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6973.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

private def allowance : ℕ → ℕ → ℕ
  | 41, 23 => 181
  | 42, 22 => 180
  | 43, 21 => 178
  | 44, 20 => 176
  | 44, 21 => 168
  | 45, 19 => 173
  | 45, 20 => 167
  | 46, 18 => 170
  | 46, 19 => 165
  | 47, 17 => 166
  | 47, 18 => 163
  | 47, 19 => 155
  | 48, 16 => 162
  | 48, 17 => 160
  | 48, 18 => 154
  | 49, 15 => 157
  | 49, 16 => 157
  | 49, 17 => 152
  | 50, 14 => 152
  | 50, 15 => 153
  | 50, 16 => 150
  | 50, 17 => 143
  | 51, 14 => 149
  | 51, 15 => 147
  | 51, 16 => 142
  | 52, 13 => 144
  | 52, 14 => 144
  | 52, 15 => 140
  | 53, 13 => 140
  | 53, 14 => 138
  | 53, 15 => 131
  | 54, 12 => 136
  | 54, 13 => 135
  | 54, 14 => 130
  | 55, 12 => 132
  | 55, 13 => 128
  | 56, 11 => 128
  | 56, 12 => 126
  | 56, 13 => 120
  | 57, 11 => 123
  | 57, 12 => 119
  | 58, 10 => 120
  | 58, 11 => 117
  | 59, 10 => 115
  | 59, 11 => 109
  | 60, 9 => 111
  | 60, 10 => 108
  | 61, 9 => 106
  | 62, 8 => 102
  | 62, 9 => 99
  | 63, 8 => 97
  | 64, 7 => 92
  | 65, 7 => 87
  | 66, 6 => 82
  | 66, 7 => 80
  | 67, 6 => 77
  | 68, 5 => 71
  | 68, 6 => 70
  | 69, 5 => 66
  | 69, 6 => 63
  | 70, 4 => 60
  | 70, 5 => 60
  | 71, 4 => 55
  | 71, 5 => 54
  | 72, 3 => 48
  | 72, 4 => 50
  | 72, 5 => 48
  | 73, 3 => 44
  | 73, 4 => 45
  | 74, 2 => 36
  | 74, 3 => 40
  | 74, 4 => 40
  | 75, 2 => 33
  | 75, 3 => 36
  | 75, 4 => 35
  | 76, 1 => 24
  | 76, 2 => 30
  | 76, 3 => 32
  | 77, 1 => 22
  | 77, 2 => 27
  | 77, 3 => 28
  | 78, 0 => 12
  | 78, 1 => 20
  | 78, 2 => 24
  | 78, 3 => 24
  | 79, 0 => 11
  | 79, 1 => 18
  | 79, 2 => 21
  | 80, 0 => 10
  | 80, 1 => 16
  | 80, 2 => 18
  | 81, 0 => 9
  | 81, 1 => 14
  | 81, 2 => 15
  | 82, 0 => 7
  | 82, 1 => 11
  | 82, 2 => 11
  | 83, 0 => 6
  | 83, 1 => 9
  | 83, 2 => 8
  | 84, 0 => 4
  | 84, 1 => 5
  | 84, 2 => 5
  | 85, 0 => 3
  | 85, 1 => 3
  | 85, 2 => 3
  | 86, 0 => 1
  | 86, 1 => 1
  | 86, 2 => 1
  | 87, 0 => 0
  | 87, 1 => 0
  | 87, 2 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 26)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact cut_41_23
  · exact cut_42_22
  · exact cut_43_21
  · exact cut_44_20
  · exact cut_44_21
  · exact cut_45_19
  · exact cut_45_20
  · exact cut_46_18
  · exact cut_46_19
  · exact cut_47_17
  · exact cut_47_18
  · exact cut_47_19
  · exact cut_48_16
  · exact cut_48_17
  · exact cut_48_18
  · exact cut_49_15
  · exact cut_49_16
  · exact cut_49_17
  · exact cut_50_14
  · exact cut_50_15
  · exact cut_50_16
  · exact cut_50_17
  · exact cut_51_14
  · exact cut_51_15
  · exact cut_51_16
  · exact cut_52_13
  · exact cut_52_14
  · exact cut_52_15
  · exact cut_53_13
  · exact cut_53_14
  · exact cut_53_15
  · exact cut_54_12
  · exact cut_54_13
  · exact cut_54_14
  · exact cut_55_12
  · exact cut_55_13
  · exact cut_56_11
  · exact cut_56_12
  · exact cut_56_13
  · exact cut_57_11
  · exact cut_57_12
  · exact cut_58_10
  · exact cut_58_11
  · exact cut_59_10
  · exact cut_59_11
  · exact cut_60_9
  · exact cut_60_10
  · exact cut_61_9
  · exact cut_62_8
  · exact cut_62_9
  · exact cut_63_8
  · exact cut_64_7
  · exact cut_65_7
  · exact cut_66_6
  · exact (block_rank_le_cut 66 7).trans ((rank_le_cut 66 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 67 6).trans ((rank_le_cut 67 6 3).trans (by decide +kernel))
  · exact cut_68_5
  · exact (block_rank_le_cut 68 6).trans ((rank_le_cut 68 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 69 5).trans ((rank_le_cut 69 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 69 6).trans ((rank_le_cut 69 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 4).trans ((rank_le_cut 70 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 5).trans ((rank_le_cut 70 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 4).trans ((rank_le_cut 71 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 5).trans ((rank_le_cut 71 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 3).trans ((rank_le_cut 72 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 4).trans ((rank_le_cut 72 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 5).trans ((rank_le_cut 72 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 3).trans ((rank_le_cut 73 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 4).trans ((rank_le_cut 73 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 2).trans ((rank_le_cut 74 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 3).trans ((rank_le_cut 74 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 4).trans ((rank_le_cut 74 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 2).trans ((rank_le_cut 75 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 3).trans ((rank_le_cut 75 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 4).trans ((rank_le_cut 75 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 1).trans ((rank_le_cut 76 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 2).trans ((rank_le_cut 76 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 3).trans ((rank_le_cut 76 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 1).trans ((rank_le_cut 77 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 2).trans ((rank_le_cut 77 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 3).trans ((rank_le_cut 77 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 0).trans ((rank_le_cut 78 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 1).trans ((rank_le_cut 78 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 2).trans ((rank_le_cut 78 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 3).trans ((rank_le_cut 78 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 0).trans ((rank_le_cut 79 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 1).trans ((rank_le_cut 79 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 2).trans ((rank_le_cut 79 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 0).trans ((rank_le_cut 80 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 1).trans ((rank_le_cut 80 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 2).trans ((rank_le_cut 80 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 0).trans ((rank_le_cut 81 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 1).trans ((rank_le_cut 81 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 2).trans ((rank_le_cut 81 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 0).trans ((rank_le_cut 82 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 1).trans ((rank_le_cut 82 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 0).trans ((rank_le_cut 83 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 1).trans ((rank_le_cut 83 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 0).trans ((rank_le_cut 84 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 0).trans ((rank_le_cut 85 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 0).trans ((rank_le_cut 87 0 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 1).trans ((rank_le_cut 87 1 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 2).trans ((rank_le_cut 87 2 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (90 - q)
private def gradeTable : Fin 88 → ℕ := ![64, 189, 372, 610, 900, 1239, 1624, 2052, 2520, 3025, 3564, 4134, 4732, 5304, 5850, 6321, 6720, 7050, 7314, 7515, 7656, 7740, 7770, 7749, 7680, 7566, 7410, 7215, 7020, 6825, 6630, 6435, 6240, 6045, 5850, 5655, 5460, 5265, 5070, 4876, 4683, 4491, 4301, 4113, 3927, 3744, 3564, 3387, 3214, 3045, 2880, 2720, 2564, 2413, 2266, 2125, 1987, 1855, 1727, 1604, 1485, 1372, 1262, 1158, 1058, 963, 872, 787, 705, 629, 557, 490, 427, 370, 316, 268, 224, 185, 150, 120, 94, 72, 51, 36, 21, 12, 4, 0]
private theorem grade_0 : grade 0 = 64 := by decide +kernel
private theorem grade_1 : grade 1 = 189 := by decide +kernel
private theorem grade_2 : grade 2 = 372 := by decide +kernel
private theorem grade_3 : grade 3 = 610 := by decide +kernel
private theorem grade_4 : grade 4 = 900 := by decide +kernel
private theorem grade_5 : grade 5 = 1239 := by decide +kernel
private theorem grade_6 : grade 6 = 1624 := by decide +kernel
private theorem grade_7 : grade 7 = 2052 := by decide +kernel
private theorem grade_8 : grade 8 = 2520 := by decide +kernel
private theorem grade_9 : grade 9 = 3025 := by decide +kernel
private theorem grade_10 : grade 10 = 3564 := by decide +kernel
private theorem grade_11 : grade 11 = 4134 := by decide +kernel
private theorem grade_12 : grade 12 = 4732 := by decide +kernel
private theorem grade_13 : grade 13 = 5304 := by decide +kernel
private theorem grade_14 : grade 14 = 5850 := by decide +kernel
private theorem grade_15 : grade 15 = 6321 := by decide +kernel
private theorem grade_16 : grade 16 = 6720 := by decide +kernel
private theorem grade_17 : grade 17 = 7050 := by decide +kernel
private theorem grade_18 : grade 18 = 7314 := by decide +kernel
private theorem grade_19 : grade 19 = 7515 := by decide +kernel
private theorem grade_20 : grade 20 = 7656 := by decide +kernel
private theorem grade_21 : grade 21 = 7740 := by decide +kernel
private theorem grade_22 : grade 22 = 7770 := by decide +kernel
private theorem grade_23 : grade 23 = 7749 := by decide +kernel
private theorem grade_24 : grade 24 = 7680 := by decide +kernel
private theorem grade_25 : grade 25 = 7566 := by decide +kernel
private theorem grade_26 : grade 26 = 7410 := by decide +kernel
private theorem grade_27 : grade 27 = 7215 := by decide +kernel
private theorem grade_28 : grade 28 = 7020 := by decide +kernel
private theorem grade_29 : grade 29 = 6825 := by decide +kernel
private theorem grade_30 : grade 30 = 6630 := by decide +kernel
private theorem grade_31 : grade 31 = 6435 := by decide +kernel
private theorem grade_32 : grade 32 = 6240 := by decide +kernel
private theorem grade_33 : grade 33 = 6045 := by decide +kernel
private theorem grade_34 : grade 34 = 5850 := by decide +kernel
private theorem grade_35 : grade 35 = 5655 := by decide +kernel
private theorem grade_36 : grade 36 = 5460 := by decide +kernel
private theorem grade_37 : grade 37 = 5265 := by decide +kernel
private theorem grade_38 : grade 38 = 5070 := by decide +kernel
private theorem grade_39 : grade 39 = 4876 := by decide +kernel
private theorem grade_40 : grade 40 = 4683 := by decide +kernel
private theorem grade_41 : grade 41 = 4491 := by decide +kernel
private theorem grade_42 : grade 42 = 4301 := by decide +kernel
private theorem grade_43 : grade 43 = 4113 := by decide +kernel
private theorem grade_44 : grade 44 = 3927 := by decide +kernel
private theorem grade_45 : grade 45 = 3744 := by decide +kernel
private theorem grade_46 : grade 46 = 3564 := by decide +kernel
private theorem grade_47 : grade 47 = 3387 := by decide +kernel
private theorem grade_48 : grade 48 = 3214 := by decide +kernel
private theorem grade_49 : grade 49 = 3045 := by decide +kernel
private theorem grade_50 : grade 50 = 2880 := by decide +kernel
private theorem grade_51 : grade 51 = 2720 := by decide +kernel
private theorem grade_52 : grade 52 = 2564 := by decide +kernel
private theorem grade_53 : grade 53 = 2413 := by decide +kernel
private theorem grade_54 : grade 54 = 2266 := by decide +kernel
private theorem grade_55 : grade 55 = 2125 := by decide +kernel
private theorem grade_56 : grade 56 = 1987 := by decide +kernel
private theorem grade_57 : grade 57 = 1855 := by decide +kernel
private theorem grade_58 : grade 58 = 1727 := by decide +kernel
private theorem grade_59 : grade 59 = 1604 := by decide +kernel
private theorem grade_60 : grade 60 = 1485 := by decide +kernel
private theorem grade_61 : grade 61 = 1372 := by decide +kernel
private theorem grade_62 : grade 62 = 1262 := by decide +kernel
private theorem grade_63 : grade 63 = 1158 := by decide +kernel
private theorem grade_64 : grade 64 = 1058 := by decide +kernel
private theorem grade_65 : grade 65 = 963 := by decide +kernel
private theorem grade_66 : grade 66 = 872 := by decide +kernel
private theorem grade_67 : grade 67 = 787 := by decide +kernel
private theorem grade_68 : grade 68 = 705 := by decide +kernel
private theorem grade_69 : grade 69 = 629 := by decide +kernel
private theorem grade_70 : grade 70 = 557 := by decide +kernel
private theorem grade_71 : grade 71 = 490 := by decide +kernel
private theorem grade_72 : grade 72 = 427 := by decide +kernel
private theorem grade_73 : grade 73 = 370 := by decide +kernel
private theorem grade_74 : grade 74 = 316 := by decide +kernel
private theorem grade_75 : grade 75 = 268 := by decide +kernel
private theorem grade_76 : grade 76 = 224 := by decide +kernel
private theorem grade_77 : grade 77 = 185 := by decide +kernel
private theorem grade_78 : grade 78 = 150 := by decide +kernel
private theorem grade_79 : grade 79 = 120 := by decide +kernel
private theorem grade_80 : grade 80 = 94 := by decide +kernel
private theorem grade_81 : grade 81 = 72 := by decide +kernel
private theorem grade_82 : grade 82 = 51 := by decide +kernel
private theorem grade_83 : grade 83 = 36 := by decide +kernel
private theorem grade_84 : grade 84 = 21 := by decide +kernel
private theorem grade_85 : grade 85 = 12 := by decide +kernel
private theorem grade_86 : grade 86 = 4 := by decide +kernel
private theorem grade_87 : grade 87 = 0 := by decide +kernel
private theorem grade_table (q : Fin 88) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 88 ≤ 277554 := by
  change (∑ q ∈ range 88, ∑ u ∈ range (90 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 26)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 88, ∑ u ∈ range (90 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 88, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 88, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 277554 := by decide +kernel
end Koala6973.ScalarCore
