import ProximityPrize.SubmissionLower.Rank88E62_18
import ProximityPrize.SubmissionLower.Rank88E65_16
import ProximityPrize.SubmissionLower.Rank88E59_20
import ProximityPrize.SubmissionLower.Rank88E55_23
import ProximityPrize.SubmissionLower.Rank88E67_15
import ProximityPrize.SubmissionLower.Rank88E64_17
import ProximityPrize.SubmissionLower.Rank88E61_19
import ProximityPrize.SubmissionLower.ScalarCore6978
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

-- 85 Hall cuts save 374 rank units in the prefix.
private def allowance : ℕ → ℕ → ℕ
  | 62, 18 => 213
  | 65, 16 => 198
  | 59, 20 => 228
  | 55, 23 => 246
  | 67, 15 => 187
  | 64, 17 => 201
  | 61, 19 => 216
  | 76, 10 => 143
  | 78, 9 => 130
  | 79, 9 => 120
  | 80, 8 => 117
  | 81, 8 => 108
  | 82, 7 => 104
  | 82, 8 => 99
  | 83, 6 => 98
  | 83, 7 => 96
  | 84, 6 => 91
  | 84, 7 => 88
  | 85, 5 => 84
  | 85, 6 => 84
  | 85, 7 => 80
  | 86, 5 => 78
  | 86, 6 => 77
  | 87, 4 => 70
  | 87, 5 => 72
  | 87, 6 => 70
  | 88, 4 => 65
  | 88, 5 => 66
  | 88, 6 => 63
  | 89, 4 => 60
  | 89, 5 => 60
  | 90, 3 => 52
  | 90, 4 => 55
  | 90, 5 => 54
  | 91, 3 => 48
  | 91, 4 => 50
  | 91, 5 => 48
  | 92, 2 => 39
  | 92, 3 => 44
  | 92, 4 => 45
  | 93, 2 => 36
  | 93, 3 => 40
  | 93, 4 => 40
  | 94, 1 => 25
  | 94, 2 => 33
  | 94, 3 => 36
  | 94, 4 => 35
  | 95, 1 => 24
  | 95, 2 => 30
  | 95, 3 => 32
  | 96, 1 => 21
  | 96, 2 => 26
  | 96, 3 => 27
  | 96, 4 => 24
  | 97, 1 => 19
  | 97, 2 => 23
  | 97, 3 => 23
  | 98, 1 => 15
  | 98, 2 => 18
  | 98, 3 => 17
  | 98, 4 => 15
  | 99, 0 => 8
  | 99, 1 => 13
  | 99, 2 => 15
  | 99, 3 => 14
  | 100, 0 => 6
  | 100, 1 => 9
  | 100, 2 => 9
  | 100, 3 => 9
  | 100, 4 => 8
  | 101, 0 => 5
  | 101, 1 => 7
  | 101, 2 => 7
  | 101, 3 => 7
  | 102, 0 => 3
  | 102, 1 => 3
  | 102, 2 => 3
  | 102, 3 => 3
  | 102, 4 => 3
  | 103, 0 => 2
  | 103, 1 => 2
  | 103, 2 => 2
  | 103, 3 => 2
  | 104, 0 => 0
  | 104, 1 => 0
  | 104, 2 => 0
  | 104, 3 => 0
  | 104, 4 => 0
  | 105, 0 => 0
  | 105, 1 => 0
  | 105, 2 => 0
  | 105, 3 => 0
  | q, u => nominalCut q u
private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 32)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact (block_rank_le_cut 62 18).trans E62_18.upper
  · exact (block_rank_le_cut 65 16).trans E65_16.upper
  · exact (block_rank_le_cut 59 20).trans E59_20.upper
  · exact (block_rank_le_cut 55 23).trans E55_23.upper
  · exact (block_rank_le_cut 67 15).trans E67_15.upper
  · exact (block_rank_le_cut 64 17).trans E64_17.upper
  · exact (block_rank_le_cut 61 19).trans E61_19.upper
  · exact (block_rank_le_cut 76 10).trans ((rank_le_cut 76 10 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 9).trans ((rank_le_cut 78 9 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 9).trans ((rank_le_cut 79 9 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 8).trans ((rank_le_cut 80 8 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 8).trans ((rank_le_cut 81 8 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 7).trans ((rank_le_cut 82 7 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 8).trans ((rank_le_cut 82 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 6).trans ((rank_le_cut 83 6 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 7).trans ((rank_le_cut 83 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 6).trans ((rank_le_cut 84 6 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 7).trans ((rank_le_cut 84 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 5).trans ((rank_le_cut 85 5 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 6).trans ((rank_le_cut 85 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 7).trans ((rank_le_cut 85 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 5).trans ((rank_le_cut 86 5 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 6).trans ((rank_le_cut 86 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 4).trans ((rank_le_cut 87 4 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 5).trans ((rank_le_cut 87 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 6).trans ((rank_le_cut 87 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 4).trans ((rank_le_cut 88 4 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 5).trans ((rank_le_cut 88 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 6).trans ((rank_le_cut 88 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 4).trans ((rank_le_cut 89 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 5).trans ((rank_le_cut 89 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 4).trans ((rank_le_cut 90 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 5).trans ((rank_le_cut 90 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 3).trans ((rank_le_cut 91 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 4).trans ((rank_le_cut 91 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 5).trans ((rank_le_cut 91 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 2).trans ((rank_le_cut 92 2 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 3).trans ((rank_le_cut 92 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 4).trans ((rank_le_cut 92 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 2).trans ((rank_le_cut 93 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 3).trans ((rank_le_cut 93 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 4).trans ((rank_le_cut 93 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 1).trans ((rank_le_cut 94 1 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 2).trans ((rank_le_cut 94 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 3).trans ((rank_le_cut 94 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 4).trans ((rank_le_cut 94 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 1).trans ((rank_le_cut 95 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 2).trans ((rank_le_cut 95 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 3).trans ((rank_le_cut 95 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 1).trans ((rank_le_cut 96 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 2).trans ((rank_le_cut 96 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 3).trans ((rank_le_cut 96 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 4).trans ((rank_le_cut 96 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 1).trans ((rank_le_cut 97 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 2).trans ((rank_le_cut 97 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 3).trans ((rank_le_cut 97 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 1).trans ((rank_le_cut 98 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 2).trans ((rank_le_cut 98 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 3).trans ((rank_le_cut 98 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 4).trans ((rank_le_cut 98 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 0).trans ((rank_le_cut 99 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 1).trans ((rank_le_cut 99 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 2).trans ((rank_le_cut 99 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 3).trans ((rank_le_cut 99 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 0).trans ((rank_le_cut 100 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 1).trans ((rank_le_cut 100 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 2).trans ((rank_le_cut 100 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 3).trans ((rank_le_cut 100 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 4).trans ((rank_le_cut 100 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 0).trans ((rank_le_cut 101 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 1).trans ((rank_le_cut 101 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 2).trans ((rank_le_cut 101 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 3).trans ((rank_le_cut 101 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 0).trans ((rank_le_cut 102 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 1).trans ((rank_le_cut 102 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 2).trans ((rank_le_cut 102 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 3).trans ((rank_le_cut 102 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 4).trans ((rank_le_cut 102 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 0).trans ((rank_le_cut 103 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 1).trans ((rank_le_cut 103 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 2).trans ((rank_le_cut 103 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 3).trans ((rank_le_cut 103 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 0).trans ((rank_le_cut 104 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 1).trans ((rank_le_cut 104 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 2).trans ((rank_le_cut 104 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 3).trans ((rank_le_cut 104 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 4).trans ((rank_le_cut 104 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 0).trans ((rank_le_cut 105 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 1).trans ((rank_le_cut 105 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 2).trans ((rank_le_cut 105 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 3).trans ((rank_le_cut 105 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)
private def grade (q : ℕ) := total (allowance q) (109 - q)
private def gradeTable : Fin 106 → ℕ := ![77, 228, 450, 740, 1095, 1512, 1988, 2520, 3105, 3740, 4422, 5148, 5915, 6720, 7560, 8370, 9150, 9901, 10562, 11137, 11629, 12041, 12432, 12747, 12988, 13159, 13263, 13303, 13282, 13203, 13069, 12883, 12648, 12367, 12086, 11805, 11524, 11243, 10962, 10681, 10400, 10119, 9838, 9557, 9276, 8995, 8715, 8436, 8159, 7884, 7612, 7340, 7071, 6806, 6545, 6279, 6033, 5782, 5537, 5286, 5058, 4817, 4589, 4376, 4150, 3938, 3740, 3531, 3344, 3153, 2971, 2790, 2619, 2450, 2290, 2134, 1984, 1841, 1702, 1571, 1443, 1324, 1207, 1099, 994, 897, 804, 718, 636, 562, 491, 427, 368, 314, 265, 222, 178, 145, 108, 84, 54, 39, 18, 11, 0, 0]
private theorem grade_0 : grade 0 = 77 := by decide +kernel
private theorem grade_1 : grade 1 = 228 := by decide +kernel
private theorem grade_2 : grade 2 = 450 := by decide +kernel
private theorem grade_3 : grade 3 = 740 := by decide +kernel
private theorem grade_4 : grade 4 = 1095 := by decide +kernel
private theorem grade_5 : grade 5 = 1512 := by decide +kernel
private theorem grade_6 : grade 6 = 1988 := by decide +kernel
private theorem grade_7 : grade 7 = 2520 := by decide +kernel
private theorem grade_8 : grade 8 = 3105 := by decide +kernel
private theorem grade_9 : grade 9 = 3740 := by decide +kernel
private theorem grade_10 : grade 10 = 4422 := by decide +kernel
private theorem grade_11 : grade 11 = 5148 := by decide +kernel
private theorem grade_12 : grade 12 = 5915 := by decide +kernel
private theorem grade_13 : grade 13 = 6720 := by decide +kernel
private theorem grade_14 : grade 14 = 7560 := by decide +kernel
private theorem grade_15 : grade 15 = 8370 := by decide +kernel
private theorem grade_16 : grade 16 = 9150 := by decide +kernel
private theorem grade_17 : grade 17 = 9901 := by decide +kernel
private theorem grade_18 : grade 18 = 10562 := by decide +kernel
private theorem grade_19 : grade 19 = 11137 := by decide +kernel
private theorem grade_20 : grade 20 = 11629 := by decide +kernel
private theorem grade_21 : grade 21 = 12041 := by decide +kernel
private theorem grade_22 : grade 22 = 12432 := by decide +kernel
private theorem grade_23 : grade 23 = 12747 := by decide +kernel
private theorem grade_24 : grade 24 = 12988 := by decide +kernel
private theorem grade_25 : grade 25 = 13159 := by decide +kernel
private theorem grade_26 : grade 26 = 13263 := by decide +kernel
private theorem grade_27 : grade 27 = 13303 := by decide +kernel
private theorem grade_28 : grade 28 = 13282 := by decide +kernel
private theorem grade_29 : grade 29 = 13203 := by decide +kernel
private theorem grade_30 : grade 30 = 13069 := by decide +kernel
private theorem grade_31 : grade 31 = 12883 := by decide +kernel
private theorem grade_32 : grade 32 = 12648 := by decide +kernel
private theorem grade_33 : grade 33 = 12367 := by decide +kernel
private theorem grade_34 : grade 34 = 12086 := by decide +kernel
private theorem grade_35 : grade 35 = 11805 := by decide +kernel
private theorem grade_36 : grade 36 = 11524 := by decide +kernel
private theorem grade_37 : grade 37 = 11243 := by decide +kernel
private theorem grade_38 : grade 38 = 10962 := by decide +kernel
private theorem grade_39 : grade 39 = 10681 := by decide +kernel
private theorem grade_40 : grade 40 = 10400 := by decide +kernel
private theorem grade_41 : grade 41 = 10119 := by decide +kernel
private theorem grade_42 : grade 42 = 9838 := by decide +kernel
private theorem grade_43 : grade 43 = 9557 := by decide +kernel
private theorem grade_44 : grade 44 = 9276 := by decide +kernel
private theorem grade_45 : grade 45 = 8995 := by decide +kernel
private theorem grade_46 : grade 46 = 8715 := by decide +kernel
private theorem grade_47 : grade 47 = 8436 := by decide +kernel
private theorem grade_48 : grade 48 = 8159 := by decide +kernel
private theorem grade_49 : grade 49 = 7884 := by decide +kernel
private theorem grade_50 : grade 50 = 7612 := by decide +kernel
private theorem grade_51 : grade 51 = 7340 := by decide +kernel
private theorem grade_52 : grade 52 = 7071 := by decide +kernel
private theorem grade_53 : grade 53 = 6806 := by decide +kernel
private theorem grade_54 : grade 54 = 6545 := by decide +kernel
private theorem grade_55 : grade 55 = 6279 := by decide +kernel
private theorem grade_56 : grade 56 = 6033 := by decide +kernel
private theorem grade_57 : grade 57 = 5782 := by decide +kernel
private theorem grade_58 : grade 58 = 5537 := by decide +kernel
private theorem grade_59 : grade 59 = 5286 := by decide +kernel
private theorem grade_60 : grade 60 = 5058 := by decide +kernel
private theorem grade_61 : grade 61 = 4817 := by decide +kernel
private theorem grade_62 : grade 62 = 4589 := by decide +kernel
private theorem grade_63 : grade 63 = 4376 := by decide +kernel
private theorem grade_64 : grade 64 = 4150 := by decide +kernel
private theorem grade_65 : grade 65 = 3938 := by decide +kernel
private theorem grade_66 : grade 66 = 3740 := by decide +kernel
private theorem grade_67 : grade 67 = 3531 := by decide +kernel
private theorem grade_68 : grade 68 = 3344 := by decide +kernel
private theorem grade_69 : grade 69 = 3153 := by decide +kernel
private theorem grade_70 : grade 70 = 2971 := by decide +kernel
private theorem grade_71 : grade 71 = 2790 := by decide +kernel
private theorem grade_72 : grade 72 = 2619 := by decide +kernel
private theorem grade_73 : grade 73 = 2450 := by decide +kernel
private theorem grade_74 : grade 74 = 2290 := by decide +kernel
private theorem grade_75 : grade 75 = 2134 := by decide +kernel
private theorem grade_76 : grade 76 = 1984 := by decide +kernel
private theorem grade_77 : grade 77 = 1841 := by decide +kernel
private theorem grade_78 : grade 78 = 1702 := by decide +kernel
private theorem grade_79 : grade 79 = 1571 := by decide +kernel
private theorem grade_80 : grade 80 = 1443 := by decide +kernel
private theorem grade_81 : grade 81 = 1324 := by decide +kernel
private theorem grade_82 : grade 82 = 1207 := by decide +kernel
private theorem grade_83 : grade 83 = 1099 := by decide +kernel
private theorem grade_84 : grade 84 = 994 := by decide +kernel
private theorem grade_85 : grade 85 = 897 := by decide +kernel
private theorem grade_86 : grade 86 = 804 := by decide +kernel
private theorem grade_87 : grade 87 = 718 := by decide +kernel
private theorem grade_88 : grade 88 = 636 := by decide +kernel
private theorem grade_89 : grade 89 = 562 := by decide +kernel
private theorem grade_90 : grade 90 = 491 := by decide +kernel
private theorem grade_91 : grade 91 = 427 := by decide +kernel
private theorem grade_92 : grade 92 = 368 := by decide +kernel
private theorem grade_93 : grade 93 = 314 := by decide +kernel
private theorem grade_94 : grade 94 = 265 := by decide +kernel
private theorem grade_95 : grade 95 = 222 := by decide +kernel
private theorem grade_96 : grade 96 = 178 := by decide +kernel
private theorem grade_97 : grade 97 = 145 := by decide +kernel
private theorem grade_98 : grade 98 = 108 := by decide +kernel
private theorem grade_99 : grade 99 = 84 := by decide +kernel
private theorem grade_100 : grade 100 = 54 := by decide +kernel
private theorem grade_101 : grade 101 = 39 := by decide +kernel
private theorem grade_102 : grade 102 = 18 := by decide +kernel
private theorem grade_103 : grade 103 = 11 := by decide +kernel
private theorem grade_104 : grade 104 = 0 := by decide +kernel
private theorem grade_105 : grade 105 = 0 := by decide +kernel
private theorem grade_table (q : Fin 106) : grade q.val = gradeTable q := by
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
theorem prefix_bound : CJ0.prefixRank source 106 ≤ 572781 := by
  change (∑ q ∈ range 106, ∑ u ∈ range (109 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 32)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 106, ∑ u ∈ range (109 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 106, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 106, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 572781 := by decide +kernel
end Koala6978.ScalarCore
