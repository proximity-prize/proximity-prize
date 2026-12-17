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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (201 - q)

private def gradeTable (q : Fin 193) : ℕ :=
  match q.val with
  | 0 => 141
  | 1 => 420
  | 2 => 834
  | 3 => 1380
  | 4 => 2055
  | 5 => 2856
  | 6 => 3780
  | 7 => 4824
  | 8 => 5985
  | 9 => 7260
  | 10 => 8646
  | 11 => 10140
  | 12 => 11739
  | 13 => 13440
  | 14 => 15240
  | 15 => 17136
  | 16 => 19125
  | 17 => 21204
  | 18 => 23370
  | 19 => 25620
  | 20 => 27951
  | 21 => 30360
  | 22 => 32844
  | 23 => 35400
  | 24 => 38025
  | 25 => 40716
  | 26 => 43470
  | 27 => 46284
  | 28 => 49042
  | 29 => 51744
  | 30 => 54391
  | 31 => 56982
  | 32 => 59518
  | 33 => 61999
  | 34 => 64316
  | 35 => 66472
  | 36 => 68471
  | 37 => 70316
  | 38 => 72010
  | 39 => 73555
  | 40 => 74955
  | 41 => 76213
  | 42 => 77332
  | 43 => 78315
  | 44 => 79165
  | 45 => 79885
  | 46 => 80478
  | 47 => 80947
  | 48 => 81295
  | 49 => 81525
  | 50 => 81640
  | 51 => 81643
  | 52 => 81537
  | 53 => 81325
  | 54 => 81010
  | 55 => 80595
  | 56 => 80083
  | 57 => 79477
  | 58 => 78780
  | 59 => 77995
  | 60 => 77125
  | 61 => 76173
  | 62 => 75221
  | 63 => 74269
  | 64 => 73317
  | 65 => 72365
  | 66 => 71413
  | 67 => 70461
  | 68 => 69509
  | 69 => 68557
  | 70 => 67605
  | 71 => 66653
  | 72 => 65701
  | 73 => 64749
  | 74 => 63797
  | 75 => 62845
  | 76 => 61893
  | 77 => 60941
  | 78 => 59989
  | 79 => 59037
  | 80 => 58085
  | 81 => 57133
  | 82 => 56182
  | 83 => 55232
  | 84 => 54284
  | 85 => 53338
  | 86 => 52395
  | 87 => 51455
  | 88 => 50519
  | 89 => 49587
  | 90 => 48657
  | 91 => 47730
  | 92 => 46808
  | 93 => 45892
  | 94 => 44982
  | 95 => 44079
  | 96 => 43179
  | 97 => 42283
  | 98 => 41395
  | 99 => 40515
  | 100 => 39644
  | 101 => 38774
  | 102 => 37912
  | 103 => 37060
  | 104 => 36218
  | 105 => 35377
  | 106 => 34546
  | 107 => 33726
  | 108 => 32914
  | 109 => 32106
  | 110 => 31310
  | 111 => 30526
  | 112 => 29743
  | 113 => 28973
  | 114 => 28217
  | 115 => 27461
  | 116 => 26719
  | 117 => 25990
  | 118 => 25263
  | 119 => 24551
  | 120 => 23849
  | 121 => 23153
  | 122 => 22473
  | 123 => 21797
  | 124 => 21134
  | 125 => 20484
  | 126 => 19838
  | 127 => 19210
  | 128 => 18585
  | 129 => 17975
  | 130 => 17375
  | 131 => 16784
  | 132 => 16208
  | 133 => 15636
  | 134 => 15084
  | 135 => 14532
  | 136 => 14000
  | 137 => 13471
  | 138 => 12960
  | 139 => 12454
  | 140 => 11964
  | 141 => 11480
  | 142 => 11012
  | 143 => 10550
  | 144 => 10104
  | 145 => 9663
  | 146 => 9240
  | 147 => 8820
  | 148 => 8420
  | 149 => 8020
  | 150 => 7640
  | 151 => 7264
  | 152 => 6903
  | 153 => 6551
  | 154 => 6209
  | 155 => 5882
  | 156 => 5558
  | 157 => 5252
  | 158 => 4950
  | 159 => 4661
  | 160 => 4385
  | 161 => 4113
  | 162 => 3857
  | 163 => 3607
  | 164 => 3367
  | 165 => 3142
  | 166 => 2919
  | 167 => 2709
  | 168 => 2513
  | 169 => 2317
  | 170 => 2135
  | 171 => 1966
  | 172 => 1798
  | 173 => 1642
  | 174 => 1498
  | 175 => 1358
  | 176 => 1226
  | 177 => 1105
  | 178 => 993
  | 179 => 883
  | 180 => 783
  | 181 => 693
  | 182 => 609
  | 183 => 528
  | 184 => 456
  | 185 => 392
  | 186 => 336
  | 187 => 280
  | 188 => 231
  | 189 => 189
  | 190 => 153
  | 191 => 123
  | 192 => 95
  | _ => 0

private theorem grade_0 : grade 0 = 141 := by decide +kernel
private theorem grade_1 : grade 1 = 420 := by decide +kernel
private theorem grade_2 : grade 2 = 834 := by decide +kernel
private theorem grade_3 : grade 3 = 1380 := by decide +kernel
private theorem grade_4 : grade 4 = 2055 := by decide +kernel
private theorem grade_5 : grade 5 = 2856 := by decide +kernel
private theorem grade_6 : grade 6 = 3780 := by decide +kernel
private theorem grade_7 : grade 7 = 4824 := by decide +kernel
private theorem grade_8 : grade 8 = 5985 := by decide +kernel
private theorem grade_9 : grade 9 = 7260 := by decide +kernel
private theorem grade_10 : grade 10 = 8646 := by decide +kernel
private theorem grade_11 : grade 11 = 10140 := by decide +kernel
private theorem grade_12 : grade 12 = 11739 := by decide +kernel
private theorem grade_13 : grade 13 = 13440 := by decide +kernel
private theorem grade_14 : grade 14 = 15240 := by decide +kernel
private theorem grade_15 : grade 15 = 17136 := by decide +kernel
private theorem grade_16 : grade 16 = 19125 := by decide +kernel
private theorem grade_17 : grade 17 = 21204 := by decide +kernel
private theorem grade_18 : grade 18 = 23370 := by decide +kernel
private theorem grade_19 : grade 19 = 25620 := by decide +kernel
private theorem grade_20 : grade 20 = 27951 := by decide +kernel
private theorem grade_21 : grade 21 = 30360 := by decide +kernel
private theorem grade_22 : grade 22 = 32844 := by decide +kernel
private theorem grade_23 : grade 23 = 35400 := by decide +kernel
private theorem grade_24 : grade 24 = 38025 := by decide +kernel
private theorem grade_25 : grade 25 = 40716 := by decide +kernel
private theorem grade_26 : grade 26 = 43470 := by decide +kernel
private theorem grade_27 : grade 27 = 46284 := by decide +kernel
private theorem grade_28 : grade 28 = 49042 := by decide +kernel
private theorem grade_29 : grade 29 = 51744 := by decide +kernel
private theorem grade_30 : grade 30 = 54391 := by decide +kernel
private theorem grade_31 : grade 31 = 56982 := by decide +kernel
private theorem grade_32 : grade 32 = 59518 := by decide +kernel
private theorem grade_33 : grade 33 = 61999 := by decide +kernel
private theorem grade_34 : grade 34 = 64316 := by decide +kernel
private theorem grade_35 : grade 35 = 66472 := by decide +kernel
private theorem grade_36 : grade 36 = 68471 := by decide +kernel
private theorem grade_37 : grade 37 = 70316 := by decide +kernel
private theorem grade_38 : grade 38 = 72010 := by decide +kernel
private theorem grade_39 : grade 39 = 73555 := by decide +kernel
private theorem grade_40 : grade 40 = 74955 := by decide +kernel
private theorem grade_41 : grade 41 = 76213 := by decide +kernel
private theorem grade_42 : grade 42 = 77332 := by decide +kernel
private theorem grade_43 : grade 43 = 78315 := by decide +kernel
private theorem grade_44 : grade 44 = 79165 := by decide +kernel
private theorem grade_45 : grade 45 = 79885 := by decide +kernel
private theorem grade_46 : grade 46 = 80478 := by decide +kernel
private theorem grade_47 : grade 47 = 80947 := by decide +kernel
private theorem grade_48 : grade 48 = 81295 := by decide +kernel
private theorem grade_49 : grade 49 = 81525 := by decide +kernel
private theorem grade_50 : grade 50 = 81640 := by decide +kernel
private theorem grade_51 : grade 51 = 81643 := by decide +kernel
private theorem grade_52 : grade 52 = 81537 := by decide +kernel
private theorem grade_53 : grade 53 = 81325 := by decide +kernel
private theorem grade_54 : grade 54 = 81010 := by decide +kernel
private theorem grade_55 : grade 55 = 80595 := by decide +kernel
private theorem grade_56 : grade 56 = 80083 := by decide +kernel
private theorem grade_57 : grade 57 = 79477 := by decide +kernel
private theorem grade_58 : grade 58 = 78780 := by decide +kernel
private theorem grade_59 : grade 59 = 77995 := by decide +kernel
private theorem grade_60 : grade 60 = 77125 := by decide +kernel
private theorem grade_61 : grade 61 = 76173 := by decide +kernel
private theorem grade_62 : grade 62 = 75221 := by decide +kernel
private theorem grade_63 : grade 63 = 74269 := by decide +kernel
private theorem grade_64 : grade 64 = 73317 := by decide +kernel
private theorem grade_65 : grade 65 = 72365 := by decide +kernel
private theorem grade_66 : grade 66 = 71413 := by decide +kernel
private theorem grade_67 : grade 67 = 70461 := by decide +kernel
private theorem grade_68 : grade 68 = 69509 := by decide +kernel
private theorem grade_69 : grade 69 = 68557 := by decide +kernel
private theorem grade_70 : grade 70 = 67605 := by decide +kernel
private theorem grade_71 : grade 71 = 66653 := by decide +kernel
private theorem grade_72 : grade 72 = 65701 := by decide +kernel
private theorem grade_73 : grade 73 = 64749 := by decide +kernel
private theorem grade_74 : grade 74 = 63797 := by decide +kernel
private theorem grade_75 : grade 75 = 62845 := by decide +kernel
private theorem grade_76 : grade 76 = 61893 := by decide +kernel
private theorem grade_77 : grade 77 = 60941 := by decide +kernel
private theorem grade_78 : grade 78 = 59989 := by decide +kernel
private theorem grade_79 : grade 79 = 59037 := by decide +kernel
private theorem grade_80 : grade 80 = 58085 := by decide +kernel
private theorem grade_81 : grade 81 = 57133 := by decide +kernel
private theorem grade_82 : grade 82 = 56182 := by decide +kernel
private theorem grade_83 : grade 83 = 55232 := by decide +kernel
private theorem grade_84 : grade 84 = 54284 := by decide +kernel
private theorem grade_85 : grade 85 = 53338 := by decide +kernel
private theorem grade_86 : grade 86 = 52395 := by decide +kernel
private theorem grade_87 : grade 87 = 51455 := by decide +kernel
private theorem grade_88 : grade 88 = 50519 := by decide +kernel
private theorem grade_89 : grade 89 = 49587 := by decide +kernel
private theorem grade_90 : grade 90 = 48657 := by decide +kernel
private theorem grade_91 : grade 91 = 47730 := by decide +kernel
private theorem grade_92 : grade 92 = 46808 := by decide +kernel
private theorem grade_93 : grade 93 = 45892 := by decide +kernel
private theorem grade_94 : grade 94 = 44982 := by decide +kernel
private theorem grade_95 : grade 95 = 44079 := by decide +kernel
private theorem grade_96 : grade 96 = 43179 := by decide +kernel
private theorem grade_97 : grade 97 = 42283 := by decide +kernel
private theorem grade_98 : grade 98 = 41395 := by decide +kernel
private theorem grade_99 : grade 99 = 40515 := by decide +kernel
private theorem grade_100 : grade 100 = 39644 := by decide +kernel
private theorem grade_101 : grade 101 = 38774 := by decide +kernel
private theorem grade_102 : grade 102 = 37912 := by decide +kernel
private theorem grade_103 : grade 103 = 37060 := by decide +kernel
private theorem grade_104 : grade 104 = 36218 := by decide +kernel
private theorem grade_105 : grade 105 = 35377 := by decide +kernel
private theorem grade_106 : grade 106 = 34546 := by decide +kernel
private theorem grade_107 : grade 107 = 33726 := by decide +kernel
private theorem grade_108 : grade 108 = 32914 := by decide +kernel
private theorem grade_109 : grade 109 = 32106 := by decide +kernel
private theorem grade_110 : grade 110 = 31310 := by decide +kernel
private theorem grade_111 : grade 111 = 30526 := by decide +kernel
private theorem grade_112 : grade 112 = 29743 := by decide +kernel
private theorem grade_113 : grade 113 = 28973 := by decide +kernel
private theorem grade_114 : grade 114 = 28217 := by decide +kernel
private theorem grade_115 : grade 115 = 27461 := by decide +kernel
private theorem grade_116 : grade 116 = 26719 := by decide +kernel
private theorem grade_117 : grade 117 = 25990 := by decide +kernel
private theorem grade_118 : grade 118 = 25263 := by decide +kernel
private theorem grade_119 : grade 119 = 24551 := by decide +kernel
private theorem grade_120 : grade 120 = 23849 := by decide +kernel
private theorem grade_121 : grade 121 = 23153 := by decide +kernel
private theorem grade_122 : grade 122 = 22473 := by decide +kernel
private theorem grade_123 : grade 123 = 21797 := by decide +kernel
private theorem grade_124 : grade 124 = 21134 := by decide +kernel
private theorem grade_125 : grade 125 = 20484 := by decide +kernel
private theorem grade_126 : grade 126 = 19838 := by decide +kernel
private theorem grade_127 : grade 127 = 19210 := by decide +kernel
private theorem grade_128 : grade 128 = 18585 := by decide +kernel
private theorem grade_129 : grade 129 = 17975 := by decide +kernel
private theorem grade_130 : grade 130 = 17375 := by decide +kernel
private theorem grade_131 : grade 131 = 16784 := by decide +kernel
private theorem grade_132 : grade 132 = 16208 := by decide +kernel
private theorem grade_133 : grade 133 = 15636 := by decide +kernel
private theorem grade_134 : grade 134 = 15084 := by decide +kernel
private theorem grade_135 : grade 135 = 14532 := by decide +kernel
private theorem grade_136 : grade 136 = 14000 := by decide +kernel
private theorem grade_137 : grade 137 = 13471 := by decide +kernel
private theorem grade_138 : grade 138 = 12960 := by decide +kernel
private theorem grade_139 : grade 139 = 12454 := by decide +kernel
private theorem grade_140 : grade 140 = 11964 := by decide +kernel
private theorem grade_141 : grade 141 = 11480 := by decide +kernel
private theorem grade_142 : grade 142 = 11012 := by decide +kernel
private theorem grade_143 : grade 143 = 10550 := by decide +kernel
private theorem grade_144 : grade 144 = 10104 := by decide +kernel
private theorem grade_145 : grade 145 = 9663 := by decide +kernel
private theorem grade_146 : grade 146 = 9240 := by decide +kernel
private theorem grade_147 : grade 147 = 8820 := by decide +kernel
private theorem grade_148 : grade 148 = 8420 := by decide +kernel
private theorem grade_149 : grade 149 = 8020 := by decide +kernel
private theorem grade_150 : grade 150 = 7640 := by decide +kernel
private theorem grade_151 : grade 151 = 7264 := by decide +kernel
private theorem grade_152 : grade 152 = 6903 := by decide +kernel
private theorem grade_153 : grade 153 = 6551 := by decide +kernel
private theorem grade_154 : grade 154 = 6209 := by decide +kernel
private theorem grade_155 : grade 155 = 5882 := by decide +kernel
private theorem grade_156 : grade 156 = 5558 := by decide +kernel
private theorem grade_157 : grade 157 = 5252 := by decide +kernel
private theorem grade_158 : grade 158 = 4950 := by decide +kernel
private theorem grade_159 : grade 159 = 4661 := by decide +kernel
private theorem grade_160 : grade 160 = 4385 := by decide +kernel
private theorem grade_161 : grade 161 = 4113 := by decide +kernel
private theorem grade_162 : grade 162 = 3857 := by decide +kernel
private theorem grade_163 : grade 163 = 3607 := by decide +kernel
private theorem grade_164 : grade 164 = 3367 := by decide +kernel
private theorem grade_165 : grade 165 = 3142 := by decide +kernel
private theorem grade_166 : grade 166 = 2919 := by decide +kernel
private theorem grade_167 : grade 167 = 2709 := by decide +kernel
private theorem grade_168 : grade 168 = 2513 := by decide +kernel
private theorem grade_169 : grade 169 = 2317 := by decide +kernel
private theorem grade_170 : grade 170 = 2135 := by decide +kernel
private theorem grade_171 : grade 171 = 1966 := by decide +kernel
private theorem grade_172 : grade 172 = 1798 := by decide +kernel
private theorem grade_173 : grade 173 = 1642 := by decide +kernel
private theorem grade_174 : grade 174 = 1498 := by decide +kernel
private theorem grade_175 : grade 175 = 1358 := by decide +kernel
private theorem grade_176 : grade 176 = 1226 := by decide +kernel
private theorem grade_177 : grade 177 = 1105 := by decide +kernel
private theorem grade_178 : grade 178 = 993 := by decide +kernel
private theorem grade_179 : grade 179 = 883 := by decide +kernel
private theorem grade_180 : grade 180 = 783 := by decide +kernel
private theorem grade_181 : grade 181 = 693 := by decide +kernel
private theorem grade_182 : grade 182 = 609 := by decide +kernel
private theorem grade_183 : grade 183 = 528 := by decide +kernel
private theorem grade_184 : grade 184 = 456 := by decide +kernel
private theorem grade_185 : grade 185 = 392 := by decide +kernel
private theorem grade_186 : grade 186 = 336 := by decide +kernel
private theorem grade_187 : grade 187 = 280 := by decide +kernel
private theorem grade_188 : grade 188 = 231 := by decide +kernel
private theorem grade_189 : grade 189 = 189 := by decide +kernel
private theorem grade_190 : grade 190 = 153 := by decide +kernel
private theorem grade_191 : grade 191 = 123 := by decide +kernel
private theorem grade_192 : grade 192 = 95 := by decide +kernel

private theorem grade_table (q : Fin 193) : grade q.val = gradeTable q := by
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
  · exact grade_185
  · exact grade_186
  · exact grade_187
  · exact grade_188
  · exact grade_189
  · exact grade_190
  · exact grade_191
  · exact grade_192

theorem prefix_bound : CJ0.prefixRank source 193 ≤ 6385182 := by
  change (∑ q ∈ range 193, ∑ u ∈ range (201 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 60)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 193, ∑ u ∈ range (201 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 193, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 193, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 6385182 := by decide +kernel
end Koala7000.ScalarCore
