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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (210 - q)

private def gradeTable : Fin 201 → ℕ
  | 0 => 147
  | 1 => 438
  | 2 => 870
  | 3 => 1440
  | 4 => 2145
  | 5 => 2982
  | 6 => 3948
  | 7 => 5040
  | 8 => 6255
  | 9 => 7590
  | 10 => 9042
  | 11 => 10608
  | 12 => 12285
  | 13 => 14070
  | 14 => 15960
  | 15 => 17952
  | 16 => 20043
  | 17 => 22230
  | 18 => 24510
  | 19 => 26880
  | 20 => 29337
  | 21 => 31878
  | 22 => 34500
  | 23 => 37200
  | 24 => 39975
  | 25 => 42822
  | 26 => 45738
  | 27 => 48720
  | 28 => 51765
  | 29 => 54752
  | 30 => 57681
  | 31 => 60553
  | 32 => 63367
  | 33 => 66124
  | 34 => 68824
  | 35 => 71467
  | 36 => 73940
  | 37 => 76246
  | 38 => 78388
  | 39 => 80370
  | 40 => 82195
  | 41 => 83866
  | 42 => 85386
  | 43 => 86758
  | 44 => 87984
  | 45 => 89068
  | 46 => 90013
  | 47 => 90822
  | 48 => 91498
  | 49 => 92044
  | 50 => 92463
  | 51 => 92758
  | 52 => 92932
  | 53 => 92988
  | 54 => 92929
  | 55 => 92758
  | 56 => 92478
  | 57 => 92092
  | 58 => 91603
  | 59 => 91014
  | 60 => 90328
  | 61 => 89548
  | 62 => 88677
  | 63 => 87718
  | 64 => 86674
  | 65 => 85630
  | 66 => 84586
  | 67 => 83542
  | 68 => 82498
  | 69 => 81454
  | 70 => 80410
  | 71 => 79366
  | 72 => 78322
  | 73 => 77278
  | 74 => 76234
  | 75 => 75190
  | 76 => 74146
  | 77 => 73102
  | 78 => 72058
  | 79 => 71014
  | 80 => 69970
  | 81 => 68926
  | 82 => 67882
  | 83 => 66838
  | 84 => 65794
  | 85 => 64751
  | 86 => 63709
  | 87 => 62669
  | 88 => 61631
  | 89 => 60596
  | 90 => 59564
  | 91 => 58536
  | 92 => 57512
  | 93 => 56488
  | 94 => 55469
  | 95 => 54455
  | 96 => 53447
  | 97 => 52445
  | 98 => 51450
  | 99 => 50458
  | 100 => 49470
  | 101 => 48490
  | 102 => 47518
  | 103 => 46555
  | 104 => 45594
  | 105 => 44640
  | 106 => 43696
  | 107 => 42762
  | 108 => 41832
  | 109 => 40909
  | 110 => 39997
  | 111 => 39097
  | 112 => 38197
  | 113 => 37309
  | 114 => 36434
  | 115 => 35564
  | 116 => 34702
  | 117 => 33854
  | 118 => 33013
  | 119 => 32179
  | 120 => 31360
  | 121 => 30548
  | 122 => 29744
  | 123 => 28956
  | 124 => 28172
  | 125 => 27400
  | 126 => 26644
  | 127 => 25889
  | 128 => 25151
  | 129 => 24422
  | 130 => 23702
  | 131 => 23000
  | 132 => 22298
  | 133 => 21615
  | 134 => 20939
  | 135 => 20275
  | 136 => 19625
  | 137 => 18981
  | 138 => 18356
  | 139 => 17732
  | 140 => 17129
  | 141 => 16529
  | 142 => 15947
  | 143 => 15371
  | 144 => 14811
  | 145 => 14259
  | 146 => 13721
  | 147 => 13192
  | 148 => 12677
  | 149 => 12171
  | 150 => 11679
  | 151 => 11195
  | 152 => 10727
  | 153 => 10265
  | 154 => 9821
  | 155 => 9380
  | 156 => 8960
  | 157 => 8541
  | 158 => 8141
  | 159 => 7747
  | 160 => 7367
  | 161 => 6999
  | 162 => 6638
  | 163 => 6296
  | 164 => 5954
  | 165 => 5630
  | 166 => 5315
  | 167 => 5009
  | 168 => 4720
  | 169 => 4432
  | 170 => 4160
  | 171 => 3900
  | 172 => 3644
  | 173 => 3404
  | 174 => 3172
  | 175 => 2947
  | 176 => 2737
  | 177 => 2534
  | 178 => 2338
  | 179 => 2156
  | 180 => 1982
  | 181 => 1813
  | 182 => 1657
  | 183 => 1512
  | 184 => 1368
  | 185 => 1236
  | 186 => 1115
  | 187 => 999
  | 188 => 889
  | 189 => 789
  | 190 => 699
  | 191 => 612
  | 192 => 531
  | 193 => 459
  | 194 => 395
  | 195 => 337
  | 196 => 281
  | 197 => 232
  | 198 => 190
  | 199 => 154
  | _ => 124

private theorem grade_0 : grade 0 = 147 := by decide +kernel
private theorem grade_1 : grade 1 = 438 := by decide +kernel
private theorem grade_2 : grade 2 = 870 := by decide +kernel
private theorem grade_3 : grade 3 = 1440 := by decide +kernel
private theorem grade_4 : grade 4 = 2145 := by decide +kernel
private theorem grade_5 : grade 5 = 2982 := by decide +kernel
private theorem grade_6 : grade 6 = 3948 := by decide +kernel
private theorem grade_7 : grade 7 = 5040 := by decide +kernel
private theorem grade_8 : grade 8 = 6255 := by decide +kernel
private theorem grade_9 : grade 9 = 7590 := by decide +kernel
private theorem grade_10 : grade 10 = 9042 := by decide +kernel
private theorem grade_11 : grade 11 = 10608 := by decide +kernel
private theorem grade_12 : grade 12 = 12285 := by decide +kernel
private theorem grade_13 : grade 13 = 14070 := by decide +kernel
private theorem grade_14 : grade 14 = 15960 := by decide +kernel
private theorem grade_15 : grade 15 = 17952 := by decide +kernel
private theorem grade_16 : grade 16 = 20043 := by decide +kernel
private theorem grade_17 : grade 17 = 22230 := by decide +kernel
private theorem grade_18 : grade 18 = 24510 := by decide +kernel
private theorem grade_19 : grade 19 = 26880 := by decide +kernel
private theorem grade_20 : grade 20 = 29337 := by decide +kernel
private theorem grade_21 : grade 21 = 31878 := by decide +kernel
private theorem grade_22 : grade 22 = 34500 := by decide +kernel
private theorem grade_23 : grade 23 = 37200 := by decide +kernel
private theorem grade_24 : grade 24 = 39975 := by decide +kernel
private theorem grade_25 : grade 25 = 42822 := by decide +kernel
private theorem grade_26 : grade 26 = 45738 := by decide +kernel
private theorem grade_27 : grade 27 = 48720 := by decide +kernel
private theorem grade_28 : grade 28 = 51765 := by decide +kernel
private theorem grade_29 : grade 29 = 54752 := by decide +kernel
private theorem grade_30 : grade 30 = 57681 := by decide +kernel
private theorem grade_31 : grade 31 = 60553 := by decide +kernel
private theorem grade_32 : grade 32 = 63367 := by decide +kernel
private theorem grade_33 : grade 33 = 66124 := by decide +kernel
private theorem grade_34 : grade 34 = 68824 := by decide +kernel
private theorem grade_35 : grade 35 = 71467 := by decide +kernel
private theorem grade_36 : grade 36 = 73940 := by decide +kernel
private theorem grade_37 : grade 37 = 76246 := by decide +kernel
private theorem grade_38 : grade 38 = 78388 := by decide +kernel
private theorem grade_39 : grade 39 = 80370 := by decide +kernel
private theorem grade_40 : grade 40 = 82195 := by decide +kernel
private theorem grade_41 : grade 41 = 83866 := by decide +kernel
private theorem grade_42 : grade 42 = 85386 := by decide +kernel
private theorem grade_43 : grade 43 = 86758 := by decide +kernel
private theorem grade_44 : grade 44 = 87984 := by decide +kernel
private theorem grade_45 : grade 45 = 89068 := by decide +kernel
private theorem grade_46 : grade 46 = 90013 := by decide +kernel
private theorem grade_47 : grade 47 = 90822 := by decide +kernel
private theorem grade_48 : grade 48 = 91498 := by decide +kernel
private theorem grade_49 : grade 49 = 92044 := by decide +kernel
private theorem grade_50 : grade 50 = 92463 := by decide +kernel
private theorem grade_51 : grade 51 = 92758 := by decide +kernel
private theorem grade_52 : grade 52 = 92932 := by decide +kernel
private theorem grade_53 : grade 53 = 92988 := by decide +kernel
private theorem grade_54 : grade 54 = 92929 := by decide +kernel
private theorem grade_55 : grade 55 = 92758 := by decide +kernel
private theorem grade_56 : grade 56 = 92478 := by decide +kernel
private theorem grade_57 : grade 57 = 92092 := by decide +kernel
private theorem grade_58 : grade 58 = 91603 := by decide +kernel
private theorem grade_59 : grade 59 = 91014 := by decide +kernel
private theorem grade_60 : grade 60 = 90328 := by decide +kernel
private theorem grade_61 : grade 61 = 89548 := by decide +kernel
private theorem grade_62 : grade 62 = 88677 := by decide +kernel
private theorem grade_63 : grade 63 = 87718 := by decide +kernel
private theorem grade_64 : grade 64 = 86674 := by decide +kernel
private theorem grade_65 : grade 65 = 85630 := by decide +kernel
private theorem grade_66 : grade 66 = 84586 := by decide +kernel
private theorem grade_67 : grade 67 = 83542 := by decide +kernel
private theorem grade_68 : grade 68 = 82498 := by decide +kernel
private theorem grade_69 : grade 69 = 81454 := by decide +kernel
private theorem grade_70 : grade 70 = 80410 := by decide +kernel
private theorem grade_71 : grade 71 = 79366 := by decide +kernel
private theorem grade_72 : grade 72 = 78322 := by decide +kernel
private theorem grade_73 : grade 73 = 77278 := by decide +kernel
private theorem grade_74 : grade 74 = 76234 := by decide +kernel
private theorem grade_75 : grade 75 = 75190 := by decide +kernel
private theorem grade_76 : grade 76 = 74146 := by decide +kernel
private theorem grade_77 : grade 77 = 73102 := by decide +kernel
private theorem grade_78 : grade 78 = 72058 := by decide +kernel
private theorem grade_79 : grade 79 = 71014 := by decide +kernel
private theorem grade_80 : grade 80 = 69970 := by decide +kernel
private theorem grade_81 : grade 81 = 68926 := by decide +kernel
private theorem grade_82 : grade 82 = 67882 := by decide +kernel
private theorem grade_83 : grade 83 = 66838 := by decide +kernel
private theorem grade_84 : grade 84 = 65794 := by decide +kernel
private theorem grade_85 : grade 85 = 64751 := by decide +kernel
private theorem grade_86 : grade 86 = 63709 := by decide +kernel
private theorem grade_87 : grade 87 = 62669 := by decide +kernel
private theorem grade_88 : grade 88 = 61631 := by decide +kernel
private theorem grade_89 : grade 89 = 60596 := by decide +kernel
private theorem grade_90 : grade 90 = 59564 := by decide +kernel
private theorem grade_91 : grade 91 = 58536 := by decide +kernel
private theorem grade_92 : grade 92 = 57512 := by decide +kernel
private theorem grade_93 : grade 93 = 56488 := by decide +kernel
private theorem grade_94 : grade 94 = 55469 := by decide +kernel
private theorem grade_95 : grade 95 = 54455 := by decide +kernel
private theorem grade_96 : grade 96 = 53447 := by decide +kernel
private theorem grade_97 : grade 97 = 52445 := by decide +kernel
private theorem grade_98 : grade 98 = 51450 := by decide +kernel
private theorem grade_99 : grade 99 = 50458 := by decide +kernel
private theorem grade_100 : grade 100 = 49470 := by decide +kernel
private theorem grade_101 : grade 101 = 48490 := by decide +kernel
private theorem grade_102 : grade 102 = 47518 := by decide +kernel
private theorem grade_103 : grade 103 = 46555 := by decide +kernel
private theorem grade_104 : grade 104 = 45594 := by decide +kernel
private theorem grade_105 : grade 105 = 44640 := by decide +kernel
private theorem grade_106 : grade 106 = 43696 := by decide +kernel
private theorem grade_107 : grade 107 = 42762 := by decide +kernel
private theorem grade_108 : grade 108 = 41832 := by decide +kernel
private theorem grade_109 : grade 109 = 40909 := by decide +kernel
private theorem grade_110 : grade 110 = 39997 := by decide +kernel
private theorem grade_111 : grade 111 = 39097 := by decide +kernel
private theorem grade_112 : grade 112 = 38197 := by decide +kernel
private theorem grade_113 : grade 113 = 37309 := by decide +kernel
private theorem grade_114 : grade 114 = 36434 := by decide +kernel
private theorem grade_115 : grade 115 = 35564 := by decide +kernel
private theorem grade_116 : grade 116 = 34702 := by decide +kernel
private theorem grade_117 : grade 117 = 33854 := by decide +kernel
private theorem grade_118 : grade 118 = 33013 := by decide +kernel
private theorem grade_119 : grade 119 = 32179 := by decide +kernel
private theorem grade_120 : grade 120 = 31360 := by decide +kernel
private theorem grade_121 : grade 121 = 30548 := by decide +kernel
private theorem grade_122 : grade 122 = 29744 := by decide +kernel
private theorem grade_123 : grade 123 = 28956 := by decide +kernel
private theorem grade_124 : grade 124 = 28172 := by decide +kernel
private theorem grade_125 : grade 125 = 27400 := by decide +kernel
private theorem grade_126 : grade 126 = 26644 := by decide +kernel
private theorem grade_127 : grade 127 = 25889 := by decide +kernel
private theorem grade_128 : grade 128 = 25151 := by decide +kernel
private theorem grade_129 : grade 129 = 24422 := by decide +kernel
private theorem grade_130 : grade 130 = 23702 := by decide +kernel
private theorem grade_131 : grade 131 = 23000 := by decide +kernel
private theorem grade_132 : grade 132 = 22298 := by decide +kernel
private theorem grade_133 : grade 133 = 21615 := by decide +kernel
private theorem grade_134 : grade 134 = 20939 := by decide +kernel
private theorem grade_135 : grade 135 = 20275 := by decide +kernel
private theorem grade_136 : grade 136 = 19625 := by decide +kernel
private theorem grade_137 : grade 137 = 18981 := by decide +kernel
private theorem grade_138 : grade 138 = 18356 := by decide +kernel
private theorem grade_139 : grade 139 = 17732 := by decide +kernel
private theorem grade_140 : grade 140 = 17129 := by decide +kernel
private theorem grade_141 : grade 141 = 16529 := by decide +kernel
private theorem grade_142 : grade 142 = 15947 := by decide +kernel
private theorem grade_143 : grade 143 = 15371 := by decide +kernel
private theorem grade_144 : grade 144 = 14811 := by decide +kernel
private theorem grade_145 : grade 145 = 14259 := by decide +kernel
private theorem grade_146 : grade 146 = 13721 := by decide +kernel
private theorem grade_147 : grade 147 = 13192 := by decide +kernel
private theorem grade_148 : grade 148 = 12677 := by decide +kernel
private theorem grade_149 : grade 149 = 12171 := by decide +kernel
private theorem grade_150 : grade 150 = 11679 := by decide +kernel
private theorem grade_151 : grade 151 = 11195 := by decide +kernel
private theorem grade_152 : grade 152 = 10727 := by decide +kernel
private theorem grade_153 : grade 153 = 10265 := by decide +kernel
private theorem grade_154 : grade 154 = 9821 := by decide +kernel
private theorem grade_155 : grade 155 = 9380 := by decide +kernel
private theorem grade_156 : grade 156 = 8960 := by decide +kernel
private theorem grade_157 : grade 157 = 8541 := by decide +kernel
private theorem grade_158 : grade 158 = 8141 := by decide +kernel
private theorem grade_159 : grade 159 = 7747 := by decide +kernel
private theorem grade_160 : grade 160 = 7367 := by decide +kernel
private theorem grade_161 : grade 161 = 6999 := by decide +kernel
private theorem grade_162 : grade 162 = 6638 := by decide +kernel
private theorem grade_163 : grade 163 = 6296 := by decide +kernel
private theorem grade_164 : grade 164 = 5954 := by decide +kernel
private theorem grade_165 : grade 165 = 5630 := by decide +kernel
private theorem grade_166 : grade 166 = 5315 := by decide +kernel
private theorem grade_167 : grade 167 = 5009 := by decide +kernel
private theorem grade_168 : grade 168 = 4720 := by decide +kernel
private theorem grade_169 : grade 169 = 4432 := by decide +kernel
private theorem grade_170 : grade 170 = 4160 := by decide +kernel
private theorem grade_171 : grade 171 = 3900 := by decide +kernel
private theorem grade_172 : grade 172 = 3644 := by decide +kernel
private theorem grade_173 : grade 173 = 3404 := by decide +kernel
private theorem grade_174 : grade 174 = 3172 := by decide +kernel
private theorem grade_175 : grade 175 = 2947 := by decide +kernel
private theorem grade_176 : grade 176 = 2737 := by decide +kernel
private theorem grade_177 : grade 177 = 2534 := by decide +kernel
private theorem grade_178 : grade 178 = 2338 := by decide +kernel
private theorem grade_179 : grade 179 = 2156 := by decide +kernel
private theorem grade_180 : grade 180 = 1982 := by decide +kernel
private theorem grade_181 : grade 181 = 1813 := by decide +kernel
private theorem grade_182 : grade 182 = 1657 := by decide +kernel
private theorem grade_183 : grade 183 = 1512 := by decide +kernel
private theorem grade_184 : grade 184 = 1368 := by decide +kernel
private theorem grade_185 : grade 185 = 1236 := by decide +kernel
private theorem grade_186 : grade 186 = 1115 := by decide +kernel
private theorem grade_187 : grade 187 = 999 := by decide +kernel
private theorem grade_188 : grade 188 = 889 := by decide +kernel
private theorem grade_189 : grade 189 = 789 := by decide +kernel
private theorem grade_190 : grade 190 = 699 := by decide +kernel
private theorem grade_191 : grade 191 = 612 := by decide +kernel
private theorem grade_192 : grade 192 = 531 := by decide +kernel
private theorem grade_193 : grade 193 = 459 := by decide +kernel
private theorem grade_194 : grade 194 = 395 := by decide +kernel
private theorem grade_195 : grade 195 = 337 := by decide +kernel
private theorem grade_196 : grade 196 = 281 := by decide +kernel
private theorem grade_197 : grade 197 = 232 := by decide +kernel
private theorem grade_198 : grade 198 = 190 := by decide +kernel
private theorem grade_199 : grade 199 = 154 := by decide +kernel
private theorem grade_200 : grade 200 = 124 := by decide +kernel

private theorem grade_table (q : Fin 201) : grade q.val = gradeTable q := by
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
  · exact grade_193
  · exact grade_194
  · exact grade_195
  · exact grade_196
  · exact grade_197
  · exact grade_198
  · exact grade_199
  · exact grade_200

theorem prefix_bound : CJ0.prefixRank source 201 ≤ 7587706 := by
  change (∑ q ∈ range 201, ∑ u ∈ range (210 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 63)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 201, ∑ u ∈ range (210 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 201, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 201, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 7587706 := by decide +kernel
end Koala7000.ScalarCore
