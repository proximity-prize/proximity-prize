import ProximityPrize.SubmissionLower.ScalarCore7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

private def grade (q : ℕ) : ℕ := total (nominalCut q) (174 - q)

private def gradeTable : Fin 166 → ℕ
  | 0 => 121
  | 1 => 360
  | 2 => 714
  | 3 => 1180
  | 4 => 1755
  | 5 => 2436
  | 6 => 3220
  | 7 => 4104
  | 8 => 5085
  | 9 => 6160
  | 10 => 7326
  | 11 => 8580
  | 12 => 9919
  | 13 => 11340
  | 14 => 12840
  | 15 => 14416
  | 16 => 16065
  | 17 => 17784
  | 18 => 19570
  | 19 => 21420
  | 20 => 23331
  | 21 => 25300
  | 22 => 27324
  | 23 => 29400
  | 24 => 31525
  | 25 => 33600
  | 26 => 35625
  | 27 => 37601
  | 28 => 39527
  | 29 => 41404
  | 30 => 43139
  | 31 => 44736
  | 32 => 46198
  | 33 => 47527
  | 34 => 48727
  | 35 => 49801
  | 36 => 50752
  | 37 => 51583
  | 38 => 52297
  | 39 => 52897
  | 40 => 53386
  | 41 => 53767
  | 42 => 54043
  | 43 => 54217
  | 44 => 54292
  | 45 => 54271
  | 46 => 54157
  | 47 => 53953
  | 48 => 53662
  | 49 => 53287
  | 50 => 52831
  | 51 => 52297
  | 52 => 51688
  | 53 => 51007
  | 54 => 50257
  | 55 => 49507
  | 56 => 48757
  | 57 => 48007
  | 58 => 47257
  | 59 => 46507
  | 60 => 45757
  | 61 => 45007
  | 62 => 44257
  | 63 => 43507
  | 64 => 42757
  | 65 => 42007
  | 66 => 41257
  | 67 => 40507
  | 68 => 39757
  | 69 => 39008
  | 70 => 38260
  | 71 => 37514
  | 72 => 36770
  | 73 => 36029
  | 74 => 35291
  | 75 => 34557
  | 76 => 33827
  | 77 => 33098
  | 78 => 32373
  | 79 => 31653
  | 80 => 30939
  | 81 => 30231
  | 82 => 29529
  | 83 => 28828
  | 84 => 28134
  | 85 => 27448
  | 86 => 26770
  | 87 => 26094
  | 88 => 25425
  | 89 => 24765
  | 90 => 24115
  | 91 => 23465
  | 92 => 22825
  | 93 => 22196
  | 94 => 21571
  | 95 => 20953
  | 96 => 20347
  | 97 => 19747
  | 98 => 19153
  | 99 => 18572
  | 100 => 17996
  | 101 => 17428
  | 102 => 16874
  | 103 => 16322
  | 104 => 15782
  | 105 => 15253
  | 106 => 14728
  | 107 => 14218
  | 108 => 13712
  | 109 => 13218
  | 110 => 12734
  | 111 => 12256
  | 112 => 11794
  | 113 => 11333
  | 114 => 10889
  | 115 => 10448
  | 116 => 10022
  | 117 => 9602
  | 118 => 9194
  | 119 => 8794
  | 120 => 8405
  | 121 => 8025
  | 122 => 7655
  | 123 => 7294
  | 124 => 6944
  | 125 => 6602
  | 126 => 6272
  | 127 => 5948
  | 128 => 5639
  | 129 => 5333
  | 130 => 5044
  | 131 => 4756
  | 132 => 4484
  | 133 => 4218
  | 134 => 3962
  | 135 => 3718
  | 136 => 3478
  | 137 => 3253
  | 138 => 3032
  | 139 => 2822
  | 140 => 2624
  | 141 => 2428
  | 142 => 2246
  | 143 => 2072
  | 144 => 1903
  | 145 => 1747
  | 146 => 1597
  | 147 => 1453
  | 148 => 1321
  | 149 => 1196
  | 150 => 1075
  | 151 => 965
  | 152 => 865
  | 153 => 765
  | 154 => 675
  | 155 => 594
  | 156 => 519
  | 157 => 447
  | 158 => 383
  | 159 => 327
  | 160 => 277
  | 161 => 228
  | 162 => 186
  | 163 => 150
  | 164 => 120
  | 165 => 95
  | _ => 0

private theorem grade_0 : grade 0 = 121 := by decide +kernel
private theorem grade_1 : grade 1 = 360 := by decide +kernel
private theorem grade_2 : grade 2 = 714 := by decide +kernel
private theorem grade_3 : grade 3 = 1180 := by decide +kernel
private theorem grade_4 : grade 4 = 1755 := by decide +kernel
private theorem grade_5 : grade 5 = 2436 := by decide +kernel
private theorem grade_6 : grade 6 = 3220 := by decide +kernel
private theorem grade_7 : grade 7 = 4104 := by decide +kernel
private theorem grade_8 : grade 8 = 5085 := by decide +kernel
private theorem grade_9 : grade 9 = 6160 := by decide +kernel
private theorem grade_10 : grade 10 = 7326 := by decide +kernel
private theorem grade_11 : grade 11 = 8580 := by decide +kernel
private theorem grade_12 : grade 12 = 9919 := by decide +kernel
private theorem grade_13 : grade 13 = 11340 := by decide +kernel
private theorem grade_14 : grade 14 = 12840 := by decide +kernel
private theorem grade_15 : grade 15 = 14416 := by decide +kernel
private theorem grade_16 : grade 16 = 16065 := by decide +kernel
private theorem grade_17 : grade 17 = 17784 := by decide +kernel
private theorem grade_18 : grade 18 = 19570 := by decide +kernel
private theorem grade_19 : grade 19 = 21420 := by decide +kernel
private theorem grade_20 : grade 20 = 23331 := by decide +kernel
private theorem grade_21 : grade 21 = 25300 := by decide +kernel
private theorem grade_22 : grade 22 = 27324 := by decide +kernel
private theorem grade_23 : grade 23 = 29400 := by decide +kernel
private theorem grade_24 : grade 24 = 31525 := by decide +kernel
private theorem grade_25 : grade 25 = 33600 := by decide +kernel
private theorem grade_26 : grade 26 = 35625 := by decide +kernel
private theorem grade_27 : grade 27 = 37601 := by decide +kernel
private theorem grade_28 : grade 28 = 39527 := by decide +kernel
private theorem grade_29 : grade 29 = 41404 := by decide +kernel
private theorem grade_30 : grade 30 = 43139 := by decide +kernel
private theorem grade_31 : grade 31 = 44736 := by decide +kernel
private theorem grade_32 : grade 32 = 46198 := by decide +kernel
private theorem grade_33 : grade 33 = 47527 := by decide +kernel
private theorem grade_34 : grade 34 = 48727 := by decide +kernel
private theorem grade_35 : grade 35 = 49801 := by decide +kernel
private theorem grade_36 : grade 36 = 50752 := by decide +kernel
private theorem grade_37 : grade 37 = 51583 := by decide +kernel
private theorem grade_38 : grade 38 = 52297 := by decide +kernel
private theorem grade_39 : grade 39 = 52897 := by decide +kernel
private theorem grade_40 : grade 40 = 53386 := by decide +kernel
private theorem grade_41 : grade 41 = 53767 := by decide +kernel
private theorem grade_42 : grade 42 = 54043 := by decide +kernel
private theorem grade_43 : grade 43 = 54217 := by decide +kernel
private theorem grade_44 : grade 44 = 54292 := by decide +kernel
private theorem grade_45 : grade 45 = 54271 := by decide +kernel
private theorem grade_46 : grade 46 = 54157 := by decide +kernel
private theorem grade_47 : grade 47 = 53953 := by decide +kernel
private theorem grade_48 : grade 48 = 53662 := by decide +kernel
private theorem grade_49 : grade 49 = 53287 := by decide +kernel
private theorem grade_50 : grade 50 = 52831 := by decide +kernel
private theorem grade_51 : grade 51 = 52297 := by decide +kernel
private theorem grade_52 : grade 52 = 51688 := by decide +kernel
private theorem grade_53 : grade 53 = 51007 := by decide +kernel
private theorem grade_54 : grade 54 = 50257 := by decide +kernel
private theorem grade_55 : grade 55 = 49507 := by decide +kernel
private theorem grade_56 : grade 56 = 48757 := by decide +kernel
private theorem grade_57 : grade 57 = 48007 := by decide +kernel
private theorem grade_58 : grade 58 = 47257 := by decide +kernel
private theorem grade_59 : grade 59 = 46507 := by decide +kernel
private theorem grade_60 : grade 60 = 45757 := by decide +kernel
private theorem grade_61 : grade 61 = 45007 := by decide +kernel
private theorem grade_62 : grade 62 = 44257 := by decide +kernel
private theorem grade_63 : grade 63 = 43507 := by decide +kernel
private theorem grade_64 : grade 64 = 42757 := by decide +kernel
private theorem grade_65 : grade 65 = 42007 := by decide +kernel
private theorem grade_66 : grade 66 = 41257 := by decide +kernel
private theorem grade_67 : grade 67 = 40507 := by decide +kernel
private theorem grade_68 : grade 68 = 39757 := by decide +kernel
private theorem grade_69 : grade 69 = 39008 := by decide +kernel
private theorem grade_70 : grade 70 = 38260 := by decide +kernel
private theorem grade_71 : grade 71 = 37514 := by decide +kernel
private theorem grade_72 : grade 72 = 36770 := by decide +kernel
private theorem grade_73 : grade 73 = 36029 := by decide +kernel
private theorem grade_74 : grade 74 = 35291 := by decide +kernel
private theorem grade_75 : grade 75 = 34557 := by decide +kernel
private theorem grade_76 : grade 76 = 33827 := by decide +kernel
private theorem grade_77 : grade 77 = 33098 := by decide +kernel
private theorem grade_78 : grade 78 = 32373 := by decide +kernel
private theorem grade_79 : grade 79 = 31653 := by decide +kernel
private theorem grade_80 : grade 80 = 30939 := by decide +kernel
private theorem grade_81 : grade 81 = 30231 := by decide +kernel
private theorem grade_82 : grade 82 = 29529 := by decide +kernel
private theorem grade_83 : grade 83 = 28828 := by decide +kernel
private theorem grade_84 : grade 84 = 28134 := by decide +kernel
private theorem grade_85 : grade 85 = 27448 := by decide +kernel
private theorem grade_86 : grade 86 = 26770 := by decide +kernel
private theorem grade_87 : grade 87 = 26094 := by decide +kernel
private theorem grade_88 : grade 88 = 25425 := by decide +kernel
private theorem grade_89 : grade 89 = 24765 := by decide +kernel
private theorem grade_90 : grade 90 = 24115 := by decide +kernel
private theorem grade_91 : grade 91 = 23465 := by decide +kernel
private theorem grade_92 : grade 92 = 22825 := by decide +kernel
private theorem grade_93 : grade 93 = 22196 := by decide +kernel
private theorem grade_94 : grade 94 = 21571 := by decide +kernel
private theorem grade_95 : grade 95 = 20953 := by decide +kernel
private theorem grade_96 : grade 96 = 20347 := by decide +kernel
private theorem grade_97 : grade 97 = 19747 := by decide +kernel
private theorem grade_98 : grade 98 = 19153 := by decide +kernel
private theorem grade_99 : grade 99 = 18572 := by decide +kernel
private theorem grade_100 : grade 100 = 17996 := by decide +kernel
private theorem grade_101 : grade 101 = 17428 := by decide +kernel
private theorem grade_102 : grade 102 = 16874 := by decide +kernel
private theorem grade_103 : grade 103 = 16322 := by decide +kernel
private theorem grade_104 : grade 104 = 15782 := by decide +kernel
private theorem grade_105 : grade 105 = 15253 := by decide +kernel
private theorem grade_106 : grade 106 = 14728 := by decide +kernel
private theorem grade_107 : grade 107 = 14218 := by decide +kernel
private theorem grade_108 : grade 108 = 13712 := by decide +kernel
private theorem grade_109 : grade 109 = 13218 := by decide +kernel
private theorem grade_110 : grade 110 = 12734 := by decide +kernel
private theorem grade_111 : grade 111 = 12256 := by decide +kernel
private theorem grade_112 : grade 112 = 11794 := by decide +kernel
private theorem grade_113 : grade 113 = 11333 := by decide +kernel
private theorem grade_114 : grade 114 = 10889 := by decide +kernel
private theorem grade_115 : grade 115 = 10448 := by decide +kernel
private theorem grade_116 : grade 116 = 10022 := by decide +kernel
private theorem grade_117 : grade 117 = 9602 := by decide +kernel
private theorem grade_118 : grade 118 = 9194 := by decide +kernel
private theorem grade_119 : grade 119 = 8794 := by decide +kernel
private theorem grade_120 : grade 120 = 8405 := by decide +kernel
private theorem grade_121 : grade 121 = 8025 := by decide +kernel
private theorem grade_122 : grade 122 = 7655 := by decide +kernel
private theorem grade_123 : grade 123 = 7294 := by decide +kernel
private theorem grade_124 : grade 124 = 6944 := by decide +kernel
private theorem grade_125 : grade 125 = 6602 := by decide +kernel
private theorem grade_126 : grade 126 = 6272 := by decide +kernel
private theorem grade_127 : grade 127 = 5948 := by decide +kernel
private theorem grade_128 : grade 128 = 5639 := by decide +kernel
private theorem grade_129 : grade 129 = 5333 := by decide +kernel
private theorem grade_130 : grade 130 = 5044 := by decide +kernel
private theorem grade_131 : grade 131 = 4756 := by decide +kernel
private theorem grade_132 : grade 132 = 4484 := by decide +kernel
private theorem grade_133 : grade 133 = 4218 := by decide +kernel
private theorem grade_134 : grade 134 = 3962 := by decide +kernel
private theorem grade_135 : grade 135 = 3718 := by decide +kernel
private theorem grade_136 : grade 136 = 3478 := by decide +kernel
private theorem grade_137 : grade 137 = 3253 := by decide +kernel
private theorem grade_138 : grade 138 = 3032 := by decide +kernel
private theorem grade_139 : grade 139 = 2822 := by decide +kernel
private theorem grade_140 : grade 140 = 2624 := by decide +kernel
private theorem grade_141 : grade 141 = 2428 := by decide +kernel
private theorem grade_142 : grade 142 = 2246 := by decide +kernel
private theorem grade_143 : grade 143 = 2072 := by decide +kernel
private theorem grade_144 : grade 144 = 1903 := by decide +kernel
private theorem grade_145 : grade 145 = 1747 := by decide +kernel
private theorem grade_146 : grade 146 = 1597 := by decide +kernel
private theorem grade_147 : grade 147 = 1453 := by decide +kernel
private theorem grade_148 : grade 148 = 1321 := by decide +kernel
private theorem grade_149 : grade 149 = 1196 := by decide +kernel
private theorem grade_150 : grade 150 = 1075 := by decide +kernel
private theorem grade_151 : grade 151 = 965 := by decide +kernel
private theorem grade_152 : grade 152 = 865 := by decide +kernel
private theorem grade_153 : grade 153 = 765 := by decide +kernel
private theorem grade_154 : grade 154 = 675 := by decide +kernel
private theorem grade_155 : grade 155 = 594 := by decide +kernel
private theorem grade_156 : grade 156 = 519 := by decide +kernel
private theorem grade_157 : grade 157 = 447 := by decide +kernel
private theorem grade_158 : grade 158 = 383 := by decide +kernel
private theorem grade_159 : grade 159 = 327 := by decide +kernel
private theorem grade_160 : grade 160 = 277 := by decide +kernel
private theorem grade_161 : grade 161 = 228 := by decide +kernel
private theorem grade_162 : grade 162 = 186 := by decide +kernel
private theorem grade_163 : grade 163 = 150 := by decide +kernel
private theorem grade_164 : grade 164 = 120 := by decide +kernel
private theorem grade_165 : grade 165 = 95 := by decide +kernel

private theorem grade_table (q : Fin 166) : grade q.val = gradeTable q := by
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
  · exact grade_116
  · exact grade_117
  · exact grade_118
  · exact grade_119
  · exact grade_120
  · exact grade_121
  · exact grade_122
  · exact grade_123
  · exact grade_124
  · exact grade_125
  · exact grade_126
  · exact grade_127
  · exact grade_128
  · exact grade_129
  · exact grade_130
  · exact grade_131
  · exact grade_132
  · exact grade_133
  · exact grade_134
  · exact grade_135
  · exact grade_136
  · exact grade_137
  · exact grade_138
  · exact grade_139
  · exact grade_140
  · exact grade_141
  · exact grade_142
  · exact grade_143
  · exact grade_144
  · exact grade_145
  · exact grade_146
  · exact grade_147
  · exact grade_148
  · exact grade_149
  · exact grade_150
  · exact grade_151
  · exact grade_152
  · exact grade_153
  · exact grade_154
  · exact grade_155
  · exact grade_156
  · exact grade_157
  · exact grade_158
  · exact grade_159
  · exact grade_160
  · exact grade_161
  · exact grade_162
  · exact grade_163
  · exact grade_164
  · exact grade_165

theorem prefix_bound : CJ0.prefixRank source 166 ≤ 3673878 := by
  change (∑ q ∈ range 166, ∑ u ∈ range (174 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 53)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 166, ∑ u ∈ range (174 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 166, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 166, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 3673878 := by decide +kernel
end Koala7000.ScalarCore
