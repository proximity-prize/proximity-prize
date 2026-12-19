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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (193 - q)

private def gradeTable (q : Fin 185) : ℕ :=
  match q.val with
  | 0 => 135
  | 1 => 402
  | 2 => 798
  | 3 => 1320
  | 4 => 1965
  | 5 => 2730
  | 6 => 3612
  | 7 => 4608
  | 8 => 5715
  | 9 => 6930
  | 10 => 8250
  | 11 => 9672
  | 12 => 11193
  | 13 => 12810
  | 14 => 14520
  | 15 => 16320
  | 16 => 18207
  | 17 => 20178
  | 18 => 22230
  | 19 => 24360
  | 20 => 26565
  | 21 => 28842
  | 22 => 31188
  | 23 => 33600
  | 24 => 36075
  | 25 => 38610
  | 26 => 41202
  | 27 => 43740
  | 28 => 46224
  | 29 => 48655
  | 30 => 51032
  | 31 => 53356
  | 32 => 55627
  | 33 => 57741
  | 34 => 59701
  | 35 => 61511
  | 36 => 63174
  | 37 => 64693
  | 38 => 66070
  | 39 => 67309
  | 40 => 68413
  | 41 => 69385
  | 42 => 70228
  | 43 => 70945
  | 44 => 71539
  | 45 => 72013
  | 46 => 72370
  | 47 => 72613
  | 48 => 72745
  | 49 => 72769
  | 50 => 72688
  | 51 => 72505
  | 52 => 72223
  | 53 => 71845
  | 54 => 71374
  | 55 => 70813
  | 56 => 70165
  | 57 => 69433
  | 58 => 68620
  | 59 => 67729
  | 60 => 66838
  | 61 => 65947
  | 62 => 65056
  | 63 => 64165
  | 64 => 63274
  | 65 => 62383
  | 66 => 61492
  | 67 => 60601
  | 68 => 59710
  | 69 => 58819
  | 70 => 57928
  | 71 => 57037
  | 72 => 56146
  | 73 => 55255
  | 74 => 54364
  | 75 => 53473
  | 76 => 52582
  | 77 => 51691
  | 78 => 50801
  | 79 => 49912
  | 80 => 49025
  | 81 => 48140
  | 82 => 47258
  | 83 => 46379
  | 84 => 45504
  | 85 => 44633
  | 86 => 43763
  | 87 => 42897
  | 88 => 42036
  | 89 => 41181
  | 90 => 40332
  | 91 => 39490
  | 92 => 38649
  | 93 => 37814
  | 94 => 36987
  | 95 => 36168
  | 96 => 35356
  | 97 => 34546
  | 98 => 33745
  | 99 => 32954
  | 100 => 32170
  | 101 => 31389
  | 102 => 30619
  | 103 => 29860
  | 104 => 29104
  | 105 => 28357
  | 106 => 27622
  | 107 => 26893
  | 108 => 26171
  | 109 => 25462
  | 110 => 24760
  | 111 => 24065
  | 112 => 23384
  | 113 => 22708
  | 114 => 22042
  | 115 => 21391
  | 116 => 20741
  | 117 => 20106
  | 118 => 19481
  | 119 => 18862
  | 120 => 18260
  | 121 => 17660
  | 122 => 17075
  | 123 => 16499
  | 124 => 15932
  | 125 => 15380
  | 126 => 14831
  | 127 => 14301
  | 128 => 13772
  | 129 => 13261
  | 130 => 12755
  | 131 => 12264
  | 132 => 11780
  | 133 => 11309
  | 134 => 10847
  | 135 => 10397
  | 136 => 9956
  | 137 => 9527
  | 138 => 9107
  | 139 => 8700
  | 140 => 8300
  | 141 => 7915
  | 142 => 7535
  | 143 => 7173
  | 144 => 6812
  | 145 => 6470
  | 146 => 6131
  | 147 => 5807
  | 148 => 5492
  | 149 => 5186
  | 150 => 4895
  | 151 => 4606
  | 152 => 4334
  | 153 => 4068
  | 154 => 3812
  | 155 => 3571
  | 156 => 3331
  | 157 => 3106
  | 158 => 2891
  | 159 => 2681
  | 160 => 2485
  | 161 => 2296
  | 162 => 2114
  | 163 => 1945
  | 164 => 1783
  | 165 => 1627
  | 166 => 1483
  | 167 => 1348
  | 168 => 1216
  | 169 => 1095
  | 170 => 985
  | 171 => 877
  | 172 => 777
  | 173 => 687
  | 174 => 606
  | 175 => 525
  | 176 => 453
  | 177 => 389
  | 178 => 333
  | 179 => 279
  | 180 => 230
  | 181 => 188
  | 182 => 152
  | 183 => 122
  | 184 => 95
  | _ => 0

private theorem grade_0 : grade 0 = 135 := by decide +kernel
private theorem grade_1 : grade 1 = 402 := by decide +kernel
private theorem grade_2 : grade 2 = 798 := by decide +kernel
private theorem grade_3 : grade 3 = 1320 := by decide +kernel
private theorem grade_4 : grade 4 = 1965 := by decide +kernel
private theorem grade_5 : grade 5 = 2730 := by decide +kernel
private theorem grade_6 : grade 6 = 3612 := by decide +kernel
private theorem grade_7 : grade 7 = 4608 := by decide +kernel
private theorem grade_8 : grade 8 = 5715 := by decide +kernel
private theorem grade_9 : grade 9 = 6930 := by decide +kernel
private theorem grade_10 : grade 10 = 8250 := by decide +kernel
private theorem grade_11 : grade 11 = 9672 := by decide +kernel
private theorem grade_12 : grade 12 = 11193 := by decide +kernel
private theorem grade_13 : grade 13 = 12810 := by decide +kernel
private theorem grade_14 : grade 14 = 14520 := by decide +kernel
private theorem grade_15 : grade 15 = 16320 := by decide +kernel
private theorem grade_16 : grade 16 = 18207 := by decide +kernel
private theorem grade_17 : grade 17 = 20178 := by decide +kernel
private theorem grade_18 : grade 18 = 22230 := by decide +kernel
private theorem grade_19 : grade 19 = 24360 := by decide +kernel
private theorem grade_20 : grade 20 = 26565 := by decide +kernel
private theorem grade_21 : grade 21 = 28842 := by decide +kernel
private theorem grade_22 : grade 22 = 31188 := by decide +kernel
private theorem grade_23 : grade 23 = 33600 := by decide +kernel
private theorem grade_24 : grade 24 = 36075 := by decide +kernel
private theorem grade_25 : grade 25 = 38610 := by decide +kernel
private theorem grade_26 : grade 26 = 41202 := by decide +kernel
private theorem grade_27 : grade 27 = 43740 := by decide +kernel
private theorem grade_28 : grade 28 = 46224 := by decide +kernel
private theorem grade_29 : grade 29 = 48655 := by decide +kernel
private theorem grade_30 : grade 30 = 51032 := by decide +kernel
private theorem grade_31 : grade 31 = 53356 := by decide +kernel
private theorem grade_32 : grade 32 = 55627 := by decide +kernel
private theorem grade_33 : grade 33 = 57741 := by decide +kernel
private theorem grade_34 : grade 34 = 59701 := by decide +kernel
private theorem grade_35 : grade 35 = 61511 := by decide +kernel
private theorem grade_36 : grade 36 = 63174 := by decide +kernel
private theorem grade_37 : grade 37 = 64693 := by decide +kernel
private theorem grade_38 : grade 38 = 66070 := by decide +kernel
private theorem grade_39 : grade 39 = 67309 := by decide +kernel
private theorem grade_40 : grade 40 = 68413 := by decide +kernel
private theorem grade_41 : grade 41 = 69385 := by decide +kernel
private theorem grade_42 : grade 42 = 70228 := by decide +kernel
private theorem grade_43 : grade 43 = 70945 := by decide +kernel
private theorem grade_44 : grade 44 = 71539 := by decide +kernel
private theorem grade_45 : grade 45 = 72013 := by decide +kernel
private theorem grade_46 : grade 46 = 72370 := by decide +kernel
private theorem grade_47 : grade 47 = 72613 := by decide +kernel
private theorem grade_48 : grade 48 = 72745 := by decide +kernel
private theorem grade_49 : grade 49 = 72769 := by decide +kernel
private theorem grade_50 : grade 50 = 72688 := by decide +kernel
private theorem grade_51 : grade 51 = 72505 := by decide +kernel
private theorem grade_52 : grade 52 = 72223 := by decide +kernel
private theorem grade_53 : grade 53 = 71845 := by decide +kernel
private theorem grade_54 : grade 54 = 71374 := by decide +kernel
private theorem grade_55 : grade 55 = 70813 := by decide +kernel
private theorem grade_56 : grade 56 = 70165 := by decide +kernel
private theorem grade_57 : grade 57 = 69433 := by decide +kernel
private theorem grade_58 : grade 58 = 68620 := by decide +kernel
private theorem grade_59 : grade 59 = 67729 := by decide +kernel
private theorem grade_60 : grade 60 = 66838 := by decide +kernel
private theorem grade_61 : grade 61 = 65947 := by decide +kernel
private theorem grade_62 : grade 62 = 65056 := by decide +kernel
private theorem grade_63 : grade 63 = 64165 := by decide +kernel
private theorem grade_64 : grade 64 = 63274 := by decide +kernel
private theorem grade_65 : grade 65 = 62383 := by decide +kernel
private theorem grade_66 : grade 66 = 61492 := by decide +kernel
private theorem grade_67 : grade 67 = 60601 := by decide +kernel
private theorem grade_68 : grade 68 = 59710 := by decide +kernel
private theorem grade_69 : grade 69 = 58819 := by decide +kernel
private theorem grade_70 : grade 70 = 57928 := by decide +kernel
private theorem grade_71 : grade 71 = 57037 := by decide +kernel
private theorem grade_72 : grade 72 = 56146 := by decide +kernel
private theorem grade_73 : grade 73 = 55255 := by decide +kernel
private theorem grade_74 : grade 74 = 54364 := by decide +kernel
private theorem grade_75 : grade 75 = 53473 := by decide +kernel
private theorem grade_76 : grade 76 = 52582 := by decide +kernel
private theorem grade_77 : grade 77 = 51691 := by decide +kernel
private theorem grade_78 : grade 78 = 50801 := by decide +kernel
private theorem grade_79 : grade 79 = 49912 := by decide +kernel
private theorem grade_80 : grade 80 = 49025 := by decide +kernel
private theorem grade_81 : grade 81 = 48140 := by decide +kernel
private theorem grade_82 : grade 82 = 47258 := by decide +kernel
private theorem grade_83 : grade 83 = 46379 := by decide +kernel
private theorem grade_84 : grade 84 = 45504 := by decide +kernel
private theorem grade_85 : grade 85 = 44633 := by decide +kernel
private theorem grade_86 : grade 86 = 43763 := by decide +kernel
private theorem grade_87 : grade 87 = 42897 := by decide +kernel
private theorem grade_88 : grade 88 = 42036 := by decide +kernel
private theorem grade_89 : grade 89 = 41181 := by decide +kernel
private theorem grade_90 : grade 90 = 40332 := by decide +kernel
private theorem grade_91 : grade 91 = 39490 := by decide +kernel
private theorem grade_92 : grade 92 = 38649 := by decide +kernel
private theorem grade_93 : grade 93 = 37814 := by decide +kernel
private theorem grade_94 : grade 94 = 36987 := by decide +kernel
private theorem grade_95 : grade 95 = 36168 := by decide +kernel
private theorem grade_96 : grade 96 = 35356 := by decide +kernel
private theorem grade_97 : grade 97 = 34546 := by decide +kernel
private theorem grade_98 : grade 98 = 33745 := by decide +kernel
private theorem grade_99 : grade 99 = 32954 := by decide +kernel
private theorem grade_100 : grade 100 = 32170 := by decide +kernel
private theorem grade_101 : grade 101 = 31389 := by decide +kernel
private theorem grade_102 : grade 102 = 30619 := by decide +kernel
private theorem grade_103 : grade 103 = 29860 := by decide +kernel
private theorem grade_104 : grade 104 = 29104 := by decide +kernel
private theorem grade_105 : grade 105 = 28357 := by decide +kernel
private theorem grade_106 : grade 106 = 27622 := by decide +kernel
private theorem grade_107 : grade 107 = 26893 := by decide +kernel
private theorem grade_108 : grade 108 = 26171 := by decide +kernel
private theorem grade_109 : grade 109 = 25462 := by decide +kernel
private theorem grade_110 : grade 110 = 24760 := by decide +kernel
private theorem grade_111 : grade 111 = 24065 := by decide +kernel
private theorem grade_112 : grade 112 = 23384 := by decide +kernel
private theorem grade_113 : grade 113 = 22708 := by decide +kernel
private theorem grade_114 : grade 114 = 22042 := by decide +kernel
private theorem grade_115 : grade 115 = 21391 := by decide +kernel
private theorem grade_116 : grade 116 = 20741 := by decide +kernel
private theorem grade_117 : grade 117 = 20106 := by decide +kernel
private theorem grade_118 : grade 118 = 19481 := by decide +kernel
private theorem grade_119 : grade 119 = 18862 := by decide +kernel
private theorem grade_120 : grade 120 = 18260 := by decide +kernel
private theorem grade_121 : grade 121 = 17660 := by decide +kernel
private theorem grade_122 : grade 122 = 17075 := by decide +kernel
private theorem grade_123 : grade 123 = 16499 := by decide +kernel
private theorem grade_124 : grade 124 = 15932 := by decide +kernel
private theorem grade_125 : grade 125 = 15380 := by decide +kernel
private theorem grade_126 : grade 126 = 14831 := by decide +kernel
private theorem grade_127 : grade 127 = 14301 := by decide +kernel
private theorem grade_128 : grade 128 = 13772 := by decide +kernel
private theorem grade_129 : grade 129 = 13261 := by decide +kernel
private theorem grade_130 : grade 130 = 12755 := by decide +kernel
private theorem grade_131 : grade 131 = 12264 := by decide +kernel
private theorem grade_132 : grade 132 = 11780 := by decide +kernel
private theorem grade_133 : grade 133 = 11309 := by decide +kernel
private theorem grade_134 : grade 134 = 10847 := by decide +kernel
private theorem grade_135 : grade 135 = 10397 := by decide +kernel
private theorem grade_136 : grade 136 = 9956 := by decide +kernel
private theorem grade_137 : grade 137 = 9527 := by decide +kernel
private theorem grade_138 : grade 138 = 9107 := by decide +kernel
private theorem grade_139 : grade 139 = 8700 := by decide +kernel
private theorem grade_140 : grade 140 = 8300 := by decide +kernel
private theorem grade_141 : grade 141 = 7915 := by decide +kernel
private theorem grade_142 : grade 142 = 7535 := by decide +kernel
private theorem grade_143 : grade 143 = 7173 := by decide +kernel
private theorem grade_144 : grade 144 = 6812 := by decide +kernel
private theorem grade_145 : grade 145 = 6470 := by decide +kernel
private theorem grade_146 : grade 146 = 6131 := by decide +kernel
private theorem grade_147 : grade 147 = 5807 := by decide +kernel
private theorem grade_148 : grade 148 = 5492 := by decide +kernel
private theorem grade_149 : grade 149 = 5186 := by decide +kernel
private theorem grade_150 : grade 150 = 4895 := by decide +kernel
private theorem grade_151 : grade 151 = 4606 := by decide +kernel
private theorem grade_152 : grade 152 = 4334 := by decide +kernel
private theorem grade_153 : grade 153 = 4068 := by decide +kernel
private theorem grade_154 : grade 154 = 3812 := by decide +kernel
private theorem grade_155 : grade 155 = 3571 := by decide +kernel
private theorem grade_156 : grade 156 = 3331 := by decide +kernel
private theorem grade_157 : grade 157 = 3106 := by decide +kernel
private theorem grade_158 : grade 158 = 2891 := by decide +kernel
private theorem grade_159 : grade 159 = 2681 := by decide +kernel
private theorem grade_160 : grade 160 = 2485 := by decide +kernel
private theorem grade_161 : grade 161 = 2296 := by decide +kernel
private theorem grade_162 : grade 162 = 2114 := by decide +kernel
private theorem grade_163 : grade 163 = 1945 := by decide +kernel
private theorem grade_164 : grade 164 = 1783 := by decide +kernel
private theorem grade_165 : grade 165 = 1627 := by decide +kernel
private theorem grade_166 : grade 166 = 1483 := by decide +kernel
private theorem grade_167 : grade 167 = 1348 := by decide +kernel
private theorem grade_168 : grade 168 = 1216 := by decide +kernel
private theorem grade_169 : grade 169 = 1095 := by decide +kernel
private theorem grade_170 : grade 170 = 985 := by decide +kernel
private theorem grade_171 : grade 171 = 877 := by decide +kernel
private theorem grade_172 : grade 172 = 777 := by decide +kernel
private theorem grade_173 : grade 173 = 687 := by decide +kernel
private theorem grade_174 : grade 174 = 606 := by decide +kernel
private theorem grade_175 : grade 175 = 525 := by decide +kernel
private theorem grade_176 : grade 176 = 453 := by decide +kernel
private theorem grade_177 : grade 177 = 389 := by decide +kernel
private theorem grade_178 : grade 178 = 333 := by decide +kernel
private theorem grade_179 : grade 179 = 279 := by decide +kernel
private theorem grade_180 : grade 180 = 230 := by decide +kernel
private theorem grade_181 : grade 181 = 188 := by decide +kernel
private theorem grade_182 : grade 182 = 152 := by decide +kernel
private theorem grade_183 : grade 183 = 122 := by decide +kernel
private theorem grade_184 : grade 184 = 95 := by decide +kernel

private theorem grade_table (q : Fin 185) : grade q.val = gradeTable q := by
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
  · exact grade_169
  · exact grade_170
  · exact grade_171
  · exact grade_172
  · exact grade_173
  · exact grade_174
  · exact grade_175
  · exact grade_176
  · exact grade_177
  · exact grade_178
  · exact grade_179
  · exact grade_180
  · exact grade_181
  · exact grade_182
  · exact grade_183
  · exact grade_184

theorem prefix_bound : CJ0.prefixRank source 185 ≤ 5462622 := by
  change (∑ q ∈ range 185, ∑ u ∈ range (193 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 58)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 185, ∑ u ∈ range (193 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 185, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 185, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 5462622 := by decide +kernel
end Koala7000.ScalarCore
