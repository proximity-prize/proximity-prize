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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (176 - q)

private def gradeTable : Fin 169 → ℕ
  | 0 => 123
  | 1 => 366
  | 2 => 726
  | 3 => 1200
  | 4 => 1785
  | 5 => 2478
  | 6 => 3276
  | 7 => 4176
  | 8 => 5175
  | 9 => 6270
  | 10 => 7458
  | 11 => 8736
  | 12 => 10101
  | 13 => 11550
  | 14 => 13080
  | 15 => 14688
  | 16 => 16371
  | 17 => 18126
  | 18 => 19950
  | 19 => 21840
  | 20 => 23793
  | 21 => 25806
  | 22 => 27876
  | 23 => 30000
  | 24 => 32175
  | 25 => 34300
  | 26 => 36375
  | 27 => 38401
  | 28 => 40377
  | 29 => 42304
  | 30 => 44087
  | 31 => 45730
  | 32 => 47236
  | 33 => 48607
  | 34 => 49847
  | 35 => 50959
  | 36 => 51946
  | 37 => 52811
  | 38 => 53557
  | 39 => 54187
  | 40 => 54704
  | 41 => 55111
  | 42 => 55411
  | 43 => 55607
  | 44 => 55702
  | 45 => 55699
  | 46 => 55601
  | 47 => 55411
  | 48 => 55132
  | 49 => 54767
  | 50 => 54319
  | 51 => 53791
  | 52 => 53186
  | 53 => 52507
  | 54 => 51757
  | 55 => 51007
  | 56 => 50257
  | 57 => 49507
  | 58 => 48757
  | 59 => 48007
  | 60 => 47257
  | 61 => 46507
  | 62 => 45757
  | 63 => 45007
  | 64 => 44257
  | 65 => 43507
  | 66 => 42757
  | 67 => 42007
  | 68 => 41257
  | 69 => 40507
  | 70 => 39757
  | 71 => 39008
  | 72 => 38260
  | 73 => 37514
  | 74 => 36770
  | 75 => 36029
  | 76 => 35291
  | 77 => 34557
  | 78 => 33827
  | 79 => 33098
  | 80 => 32373
  | 81 => 31653
  | 82 => 30939
  | 83 => 30231
  | 84 => 29529
  | 85 => 28828
  | 86 => 28134
  | 87 => 27448
  | 88 => 26770
  | 89 => 26094
  | 90 => 25425
  | 91 => 24765
  | 92 => 24115
  | 93 => 23465
  | 94 => 22825
  | 95 => 22196
  | 96 => 21571
  | 97 => 20953
  | 98 => 20347
  | 99 => 19747
  | 100 => 19153
  | 101 => 18572
  | 102 => 17996
  | 103 => 17428
  | 104 => 16874
  | 105 => 16322
  | 106 => 15782
  | 107 => 15253
  | 108 => 14728
  | 109 => 14218
  | 110 => 13712
  | 111 => 13218
  | 112 => 12734
  | 113 => 12256
  | 114 => 11794
  | 115 => 11333
  | 116 => 10889
  | 117 => 10448
  | 118 => 10022
  | 119 => 9602
  | 120 => 9194
  | 121 => 8794
  | 122 => 8405
  | 123 => 8025
  | 124 => 7655
  | 125 => 7294
  | 126 => 6944
  | 127 => 6602
  | 128 => 6272
  | 129 => 5948
  | 130 => 5639
  | 131 => 5333
  | 132 => 5044
  | 133 => 4756
  | 134 => 4484
  | 135 => 4218
  | 136 => 3962
  | 137 => 3718
  | 138 => 3478
  | 139 => 3253
  | 140 => 3032
  | 141 => 2822
  | 142 => 2624
  | 143 => 2428
  | 144 => 2246
  | 145 => 2072
  | 146 => 1903
  | 147 => 1747
  | 148 => 1597
  | 149 => 1453
  | 150 => 1321
  | 151 => 1196
  | 152 => 1075
  | 153 => 965
  | 154 => 865
  | 155 => 765
  | 156 => 675
  | 157 => 594
  | 158 => 519
  | 159 => 447
  | 160 => 383
  | 161 => 327
  | 162 => 277
  | 163 => 228
  | 164 => 186
  | 165 => 150
  | 166 => 120
  | 167 => 95
  | 168 => 70
  | _ => 0

private theorem grade_0 : grade 0 = 123 := by decide +kernel
private theorem grade_1 : grade 1 = 366 := by decide +kernel
private theorem grade_2 : grade 2 = 726 := by decide +kernel
private theorem grade_3 : grade 3 = 1200 := by decide +kernel
private theorem grade_4 : grade 4 = 1785 := by decide +kernel
private theorem grade_5 : grade 5 = 2478 := by decide +kernel
private theorem grade_6 : grade 6 = 3276 := by decide +kernel
private theorem grade_7 : grade 7 = 4176 := by decide +kernel
private theorem grade_8 : grade 8 = 5175 := by decide +kernel
private theorem grade_9 : grade 9 = 6270 := by decide +kernel
private theorem grade_10 : grade 10 = 7458 := by decide +kernel
private theorem grade_11 : grade 11 = 8736 := by decide +kernel
private theorem grade_12 : grade 12 = 10101 := by decide +kernel
private theorem grade_13 : grade 13 = 11550 := by decide +kernel
private theorem grade_14 : grade 14 = 13080 := by decide +kernel
private theorem grade_15 : grade 15 = 14688 := by decide +kernel
private theorem grade_16 : grade 16 = 16371 := by decide +kernel
private theorem grade_17 : grade 17 = 18126 := by decide +kernel
private theorem grade_18 : grade 18 = 19950 := by decide +kernel
private theorem grade_19 : grade 19 = 21840 := by decide +kernel
private theorem grade_20 : grade 20 = 23793 := by decide +kernel
private theorem grade_21 : grade 21 = 25806 := by decide +kernel
private theorem grade_22 : grade 22 = 27876 := by decide +kernel
private theorem grade_23 : grade 23 = 30000 := by decide +kernel
private theorem grade_24 : grade 24 = 32175 := by decide +kernel
private theorem grade_25 : grade 25 = 34300 := by decide +kernel
private theorem grade_26 : grade 26 = 36375 := by decide +kernel
private theorem grade_27 : grade 27 = 38401 := by decide +kernel
private theorem grade_28 : grade 28 = 40377 := by decide +kernel
private theorem grade_29 : grade 29 = 42304 := by decide +kernel
private theorem grade_30 : grade 30 = 44087 := by decide +kernel
private theorem grade_31 : grade 31 = 45730 := by decide +kernel
private theorem grade_32 : grade 32 = 47236 := by decide +kernel
private theorem grade_33 : grade 33 = 48607 := by decide +kernel
private theorem grade_34 : grade 34 = 49847 := by decide +kernel
private theorem grade_35 : grade 35 = 50959 := by decide +kernel
private theorem grade_36 : grade 36 = 51946 := by decide +kernel
private theorem grade_37 : grade 37 = 52811 := by decide +kernel
private theorem grade_38 : grade 38 = 53557 := by decide +kernel
private theorem grade_39 : grade 39 = 54187 := by decide +kernel
private theorem grade_40 : grade 40 = 54704 := by decide +kernel
private theorem grade_41 : grade 41 = 55111 := by decide +kernel
private theorem grade_42 : grade 42 = 55411 := by decide +kernel
private theorem grade_43 : grade 43 = 55607 := by decide +kernel
private theorem grade_44 : grade 44 = 55702 := by decide +kernel
private theorem grade_45 : grade 45 = 55699 := by decide +kernel
private theorem grade_46 : grade 46 = 55601 := by decide +kernel
private theorem grade_47 : grade 47 = 55411 := by decide +kernel
private theorem grade_48 : grade 48 = 55132 := by decide +kernel
private theorem grade_49 : grade 49 = 54767 := by decide +kernel
private theorem grade_50 : grade 50 = 54319 := by decide +kernel
private theorem grade_51 : grade 51 = 53791 := by decide +kernel
private theorem grade_52 : grade 52 = 53186 := by decide +kernel
private theorem grade_53 : grade 53 = 52507 := by decide +kernel
private theorem grade_54 : grade 54 = 51757 := by decide +kernel
private theorem grade_55 : grade 55 = 51007 := by decide +kernel
private theorem grade_56 : grade 56 = 50257 := by decide +kernel
private theorem grade_57 : grade 57 = 49507 := by decide +kernel
private theorem grade_58 : grade 58 = 48757 := by decide +kernel
private theorem grade_59 : grade 59 = 48007 := by decide +kernel
private theorem grade_60 : grade 60 = 47257 := by decide +kernel
private theorem grade_61 : grade 61 = 46507 := by decide +kernel
private theorem grade_62 : grade 62 = 45757 := by decide +kernel
private theorem grade_63 : grade 63 = 45007 := by decide +kernel
private theorem grade_64 : grade 64 = 44257 := by decide +kernel
private theorem grade_65 : grade 65 = 43507 := by decide +kernel
private theorem grade_66 : grade 66 = 42757 := by decide +kernel
private theorem grade_67 : grade 67 = 42007 := by decide +kernel
private theorem grade_68 : grade 68 = 41257 := by decide +kernel
private theorem grade_69 : grade 69 = 40507 := by decide +kernel
private theorem grade_70 : grade 70 = 39757 := by decide +kernel
private theorem grade_71 : grade 71 = 39008 := by decide +kernel
private theorem grade_72 : grade 72 = 38260 := by decide +kernel
private theorem grade_73 : grade 73 = 37514 := by decide +kernel
private theorem grade_74 : grade 74 = 36770 := by decide +kernel
private theorem grade_75 : grade 75 = 36029 := by decide +kernel
private theorem grade_76 : grade 76 = 35291 := by decide +kernel
private theorem grade_77 : grade 77 = 34557 := by decide +kernel
private theorem grade_78 : grade 78 = 33827 := by decide +kernel
private theorem grade_79 : grade 79 = 33098 := by decide +kernel
private theorem grade_80 : grade 80 = 32373 := by decide +kernel
private theorem grade_81 : grade 81 = 31653 := by decide +kernel
private theorem grade_82 : grade 82 = 30939 := by decide +kernel
private theorem grade_83 : grade 83 = 30231 := by decide +kernel
private theorem grade_84 : grade 84 = 29529 := by decide +kernel
private theorem grade_85 : grade 85 = 28828 := by decide +kernel
private theorem grade_86 : grade 86 = 28134 := by decide +kernel
private theorem grade_87 : grade 87 = 27448 := by decide +kernel
private theorem grade_88 : grade 88 = 26770 := by decide +kernel
private theorem grade_89 : grade 89 = 26094 := by decide +kernel
private theorem grade_90 : grade 90 = 25425 := by decide +kernel
private theorem grade_91 : grade 91 = 24765 := by decide +kernel
private theorem grade_92 : grade 92 = 24115 := by decide +kernel
private theorem grade_93 : grade 93 = 23465 := by decide +kernel
private theorem grade_94 : grade 94 = 22825 := by decide +kernel
private theorem grade_95 : grade 95 = 22196 := by decide +kernel
private theorem grade_96 : grade 96 = 21571 := by decide +kernel
private theorem grade_97 : grade 97 = 20953 := by decide +kernel
private theorem grade_98 : grade 98 = 20347 := by decide +kernel
private theorem grade_99 : grade 99 = 19747 := by decide +kernel
private theorem grade_100 : grade 100 = 19153 := by decide +kernel
private theorem grade_101 : grade 101 = 18572 := by decide +kernel
private theorem grade_102 : grade 102 = 17996 := by decide +kernel
private theorem grade_103 : grade 103 = 17428 := by decide +kernel
private theorem grade_104 : grade 104 = 16874 := by decide +kernel
private theorem grade_105 : grade 105 = 16322 := by decide +kernel
private theorem grade_106 : grade 106 = 15782 := by decide +kernel
private theorem grade_107 : grade 107 = 15253 := by decide +kernel
private theorem grade_108 : grade 108 = 14728 := by decide +kernel
private theorem grade_109 : grade 109 = 14218 := by decide +kernel
private theorem grade_110 : grade 110 = 13712 := by decide +kernel
private theorem grade_111 : grade 111 = 13218 := by decide +kernel
private theorem grade_112 : grade 112 = 12734 := by decide +kernel
private theorem grade_113 : grade 113 = 12256 := by decide +kernel
private theorem grade_114 : grade 114 = 11794 := by decide +kernel
private theorem grade_115 : grade 115 = 11333 := by decide +kernel
private theorem grade_116 : grade 116 = 10889 := by decide +kernel
private theorem grade_117 : grade 117 = 10448 := by decide +kernel
private theorem grade_118 : grade 118 = 10022 := by decide +kernel
private theorem grade_119 : grade 119 = 9602 := by decide +kernel
private theorem grade_120 : grade 120 = 9194 := by decide +kernel
private theorem grade_121 : grade 121 = 8794 := by decide +kernel
private theorem grade_122 : grade 122 = 8405 := by decide +kernel
private theorem grade_123 : grade 123 = 8025 := by decide +kernel
private theorem grade_124 : grade 124 = 7655 := by decide +kernel
private theorem grade_125 : grade 125 = 7294 := by decide +kernel
private theorem grade_126 : grade 126 = 6944 := by decide +kernel
private theorem grade_127 : grade 127 = 6602 := by decide +kernel
private theorem grade_128 : grade 128 = 6272 := by decide +kernel
private theorem grade_129 : grade 129 = 5948 := by decide +kernel
private theorem grade_130 : grade 130 = 5639 := by decide +kernel
private theorem grade_131 : grade 131 = 5333 := by decide +kernel
private theorem grade_132 : grade 132 = 5044 := by decide +kernel
private theorem grade_133 : grade 133 = 4756 := by decide +kernel
private theorem grade_134 : grade 134 = 4484 := by decide +kernel
private theorem grade_135 : grade 135 = 4218 := by decide +kernel
private theorem grade_136 : grade 136 = 3962 := by decide +kernel
private theorem grade_137 : grade 137 = 3718 := by decide +kernel
private theorem grade_138 : grade 138 = 3478 := by decide +kernel
private theorem grade_139 : grade 139 = 3253 := by decide +kernel
private theorem grade_140 : grade 140 = 3032 := by decide +kernel
private theorem grade_141 : grade 141 = 2822 := by decide +kernel
private theorem grade_142 : grade 142 = 2624 := by decide +kernel
private theorem grade_143 : grade 143 = 2428 := by decide +kernel
private theorem grade_144 : grade 144 = 2246 := by decide +kernel
private theorem grade_145 : grade 145 = 2072 := by decide +kernel
private theorem grade_146 : grade 146 = 1903 := by decide +kernel
private theorem grade_147 : grade 147 = 1747 := by decide +kernel
private theorem grade_148 : grade 148 = 1597 := by decide +kernel
private theorem grade_149 : grade 149 = 1453 := by decide +kernel
private theorem grade_150 : grade 150 = 1321 := by decide +kernel
private theorem grade_151 : grade 151 = 1196 := by decide +kernel
private theorem grade_152 : grade 152 = 1075 := by decide +kernel
private theorem grade_153 : grade 153 = 965 := by decide +kernel
private theorem grade_154 : grade 154 = 865 := by decide +kernel
private theorem grade_155 : grade 155 = 765 := by decide +kernel
private theorem grade_156 : grade 156 = 675 := by decide +kernel
private theorem grade_157 : grade 157 = 594 := by decide +kernel
private theorem grade_158 : grade 158 = 519 := by decide +kernel
private theorem grade_159 : grade 159 = 447 := by decide +kernel
private theorem grade_160 : grade 160 = 383 := by decide +kernel
private theorem grade_161 : grade 161 = 327 := by decide +kernel
private theorem grade_162 : grade 162 = 277 := by decide +kernel
private theorem grade_163 : grade 163 = 228 := by decide +kernel
private theorem grade_164 : grade 164 = 186 := by decide +kernel
private theorem grade_165 : grade 165 = 150 := by decide +kernel
private theorem grade_166 : grade 166 = 120 := by decide +kernel
private theorem grade_167 : grade 167 = 95 := by decide +kernel
private theorem grade_168 : grade 168 = 70 := by decide +kernel

private theorem grade_table (q : Fin 169) : grade q.val = gradeTable q := by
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
  · exact grade_166
  · exact grade_167
  · exact grade_168

theorem prefix_bound : CJ0.prefixRank source 169 ≤ 3817962 := by
  change (∑ q ∈ range 169, ∑ u ∈ range (176 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 53)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 169, ∑ u ∈ range (176 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 169, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 169, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 3817962 := by decide +kernel
end Koala7000.ScalarCore
