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


private def threshold (q u : ℕ) : ℕ := max 1 (207 - q - 3*u)

private def allowance (q u : ℕ) : ℕ :=
  if q < 137 then nominalCut q u
  else min (nominalCut q u) (coverPrice q u (threshold q u))

private theorem rank_le_allowance (q u : ℕ) : (packetCut q u).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact rank_le_nominal_cut q u
  · exact le_min (rank_le_nominal_cut q u) (rank_le_coverPrice q u _ (by unfold threshold; omega))

private def grade (q : ℕ) : ℕ := total (allowance q) (209 - q)

private def gradeTable : Fin 199 → ℕ
  | 0 => 146
  | 1 => 435
  | 2 => 864
  | 3 => 1430
  | 4 => 2130
  | 5 => 2961
  | 6 => 3920
  | 7 => 5004
  | 8 => 6210
  | 9 => 7535
  | 10 => 8976
  | 11 => 10530
  | 12 => 12194
  | 13 => 13965
  | 14 => 15840
  | 15 => 17816
  | 16 => 19890
  | 17 => 22059
  | 18 => 24320
  | 19 => 26670
  | 20 => 29106
  | 21 => 31625
  | 22 => 34224
  | 23 => 36900
  | 24 => 39650
  | 25 => 42471
  | 26 => 45360
  | 27 => 48314
  | 28 => 51330
  | 29 => 54405
  | 30 => 57420
  | 31 => 60375
  | 32 => 63271
  | 33 => 66107
  | 34 => 68884
  | 35 => 71489
  | 36 => 73926
  | 37 => 76198
  | 38 => 78307
  | 39 => 80257
  | 40 => 82051
  | 41 => 83692
  | 42 => 85183
  | 43 => 86527
  | 44 => 87727
  | 45 => 88786
  | 46 => 89707
  | 47 => 90493
  | 48 => 91147
  | 49 => 91672
  | 50 => 92071
  | 51 => 92347
  | 52 => 92503
  | 53 => 92542
  | 54 => 92467
  | 55 => 92281
  | 56 => 91987
  | 57 => 91588
  | 58 => 91087
  | 59 => 90487
  | 60 => 89791
  | 61 => 89002
  | 62 => 88123
  | 63 => 87157
  | 64 => 86107
  | 65 => 85057
  | 66 => 84007
  | 67 => 82957
  | 68 => 81907
  | 69 => 80857
  | 70 => 79807
  | 71 => 78757
  | 72 => 77707
  | 73 => 76657
  | 74 => 75607
  | 75 => 74557
  | 76 => 73507
  | 77 => 72457
  | 78 => 71407
  | 79 => 70357
  | 80 => 69307
  | 81 => 68257
  | 82 => 67207
  | 83 => 66157
  | 84 => 65108
  | 85 => 64060
  | 86 => 63014
  | 87 => 61970
  | 88 => 60929
  | 89 => 59891
  | 90 => 58857
  | 91 => 57827
  | 92 => 56802
  | 93 => 55778
  | 94 => 54758
  | 95 => 53744
  | 96 => 52736
  | 97 => 51735
  | 98 => 50741
  | 99 => 49749
  | 100 => 48763
  | 101 => 47785
  | 102 => 46816
  | 103 => 45855
  | 104 => 44895
  | 105 => 43945
  | 106 => 43005
  | 107 => 42075
  | 108 => 41146
  | 109 => 40228
  | 110 => 39322
  | 111 => 38422
  | 112 => 37528
  | 113 => 36647
  | 114 => 35777
  | 115 => 34909
  | 116 => 34055
  | 117 => 33214
  | 118 => 32374
  | 119 => 31549
  | 120 => 30737
  | 121 => 29927
  | 122 => 29133
  | 123 => 28349
  | 124 => 27571
  | 125 => 26810
  | 126 => 26054
  | 127 => 25310
  | 128 => 24581
  | 129 => 23855
  | 130 => 23147
  | 131 => 22445
  | 132 => 21756
  | 133 => 21080
  | 134 => 20410
  | 135 => 19760
  | 136 => 19110
  | 137 => 18479
  | 138 => 17855
  | 139 => 17244
  | 140 => 16645
  | 141 => 16054
  | 142 => 15480
  | 143 => 14909
  | 144 => 14356
  | 145 => 13809
  | 146 => 13276
  | 147 => 12754
  | 148 => 12241
  | 149 => 11743
  | 150 => 11251
  | 151 => 10775
  | 152 => 10305
  | 153 => 9850
  | 154 => 9404
  | 155 => 8969
  | 156 => 8547
  | 157 => 8133
  | 158 => 7734
  | 159 => 7341
  | 160 => 6963
  | 161 => 6593
  | 162 => 6236
  | 163 => 5889
  | 164 => 5553
  | 165 => 5229
  | 166 => 4914
  | 167 => 4612
  | 168 => 4319
  | 169 => 4039
  | 170 => 3767
  | 171 => 3509
  | 172 => 3259
  | 173 => 3022
  | 174 => 2794
  | 175 => 2578
  | 176 => 2371
  | 177 => 2176
  | 178 => 1990
  | 179 => 1815
  | 180 => 1650
  | 181 => 1495
  | 182 => 1350
  | 183 => 1215
  | 184 => 1089
  | 185 => 972
  | 186 => 864
  | 187 => 764
  | 188 => 672
  | 189 => 588
  | 190 => 511
  | 191 => 441
  | 192 => 378
  | 193 => 321
  | 194 => 270
  | 195 => 225
  | 196 => 185
  | 197 => 150
  | _ => 120

private theorem grade_0 : grade 0 = 146 := by decide +kernel
private theorem grade_1 : grade 1 = 435 := by decide +kernel
private theorem grade_2 : grade 2 = 864 := by decide +kernel
private theorem grade_3 : grade 3 = 1430 := by decide +kernel
private theorem grade_4 : grade 4 = 2130 := by decide +kernel
private theorem grade_5 : grade 5 = 2961 := by decide +kernel
private theorem grade_6 : grade 6 = 3920 := by decide +kernel
private theorem grade_7 : grade 7 = 5004 := by decide +kernel
private theorem grade_8 : grade 8 = 6210 := by decide +kernel
private theorem grade_9 : grade 9 = 7535 := by decide +kernel
private theorem grade_10 : grade 10 = 8976 := by decide +kernel
private theorem grade_11 : grade 11 = 10530 := by decide +kernel
private theorem grade_12 : grade 12 = 12194 := by decide +kernel
private theorem grade_13 : grade 13 = 13965 := by decide +kernel
private theorem grade_14 : grade 14 = 15840 := by decide +kernel
private theorem grade_15 : grade 15 = 17816 := by decide +kernel
private theorem grade_16 : grade 16 = 19890 := by decide +kernel
private theorem grade_17 : grade 17 = 22059 := by decide +kernel
private theorem grade_18 : grade 18 = 24320 := by decide +kernel
private theorem grade_19 : grade 19 = 26670 := by decide +kernel
private theorem grade_20 : grade 20 = 29106 := by decide +kernel
private theorem grade_21 : grade 21 = 31625 := by decide +kernel
private theorem grade_22 : grade 22 = 34224 := by decide +kernel
private theorem grade_23 : grade 23 = 36900 := by decide +kernel
private theorem grade_24 : grade 24 = 39650 := by decide +kernel
private theorem grade_25 : grade 25 = 42471 := by decide +kernel
private theorem grade_26 : grade 26 = 45360 := by decide +kernel
private theorem grade_27 : grade 27 = 48314 := by decide +kernel
private theorem grade_28 : grade 28 = 51330 := by decide +kernel
private theorem grade_29 : grade 29 = 54405 := by decide +kernel
private theorem grade_30 : grade 30 = 57420 := by decide +kernel
private theorem grade_31 : grade 31 = 60375 := by decide +kernel
private theorem grade_32 : grade 32 = 63271 := by decide +kernel
private theorem grade_33 : grade 33 = 66107 := by decide +kernel
private theorem grade_34 : grade 34 = 68884 := by decide +kernel
private theorem grade_35 : grade 35 = 71489 := by decide +kernel
private theorem grade_36 : grade 36 = 73926 := by decide +kernel
private theorem grade_37 : grade 37 = 76198 := by decide +kernel
private theorem grade_38 : grade 38 = 78307 := by decide +kernel
private theorem grade_39 : grade 39 = 80257 := by decide +kernel
private theorem grade_40 : grade 40 = 82051 := by decide +kernel
private theorem grade_41 : grade 41 = 83692 := by decide +kernel
private theorem grade_42 : grade 42 = 85183 := by decide +kernel
private theorem grade_43 : grade 43 = 86527 := by decide +kernel
private theorem grade_44 : grade 44 = 87727 := by decide +kernel
private theorem grade_45 : grade 45 = 88786 := by decide +kernel
private theorem grade_46 : grade 46 = 89707 := by decide +kernel
private theorem grade_47 : grade 47 = 90493 := by decide +kernel
private theorem grade_48 : grade 48 = 91147 := by decide +kernel
private theorem grade_49 : grade 49 = 91672 := by decide +kernel
private theorem grade_50 : grade 50 = 92071 := by decide +kernel
private theorem grade_51 : grade 51 = 92347 := by decide +kernel
private theorem grade_52 : grade 52 = 92503 := by decide +kernel
private theorem grade_53 : grade 53 = 92542 := by decide +kernel
private theorem grade_54 : grade 54 = 92467 := by decide +kernel
private theorem grade_55 : grade 55 = 92281 := by decide +kernel
private theorem grade_56 : grade 56 = 91987 := by decide +kernel
private theorem grade_57 : grade 57 = 91588 := by decide +kernel
private theorem grade_58 : grade 58 = 91087 := by decide +kernel
private theorem grade_59 : grade 59 = 90487 := by decide +kernel
private theorem grade_60 : grade 60 = 89791 := by decide +kernel
private theorem grade_61 : grade 61 = 89002 := by decide +kernel
private theorem grade_62 : grade 62 = 88123 := by decide +kernel
private theorem grade_63 : grade 63 = 87157 := by decide +kernel
private theorem grade_64 : grade 64 = 86107 := by decide +kernel
private theorem grade_65 : grade 65 = 85057 := by decide +kernel
private theorem grade_66 : grade 66 = 84007 := by decide +kernel
private theorem grade_67 : grade 67 = 82957 := by decide +kernel
private theorem grade_68 : grade 68 = 81907 := by decide +kernel
private theorem grade_69 : grade 69 = 80857 := by decide +kernel
private theorem grade_70 : grade 70 = 79807 := by decide +kernel
private theorem grade_71 : grade 71 = 78757 := by decide +kernel
private theorem grade_72 : grade 72 = 77707 := by decide +kernel
private theorem grade_73 : grade 73 = 76657 := by decide +kernel
private theorem grade_74 : grade 74 = 75607 := by decide +kernel
private theorem grade_75 : grade 75 = 74557 := by decide +kernel
private theorem grade_76 : grade 76 = 73507 := by decide +kernel
private theorem grade_77 : grade 77 = 72457 := by decide +kernel
private theorem grade_78 : grade 78 = 71407 := by decide +kernel
private theorem grade_79 : grade 79 = 70357 := by decide +kernel
private theorem grade_80 : grade 80 = 69307 := by decide +kernel
private theorem grade_81 : grade 81 = 68257 := by decide +kernel
private theorem grade_82 : grade 82 = 67207 := by decide +kernel
private theorem grade_83 : grade 83 = 66157 := by decide +kernel
private theorem grade_84 : grade 84 = 65108 := by decide +kernel
private theorem grade_85 : grade 85 = 64060 := by decide +kernel
private theorem grade_86 : grade 86 = 63014 := by decide +kernel
private theorem grade_87 : grade 87 = 61970 := by decide +kernel
private theorem grade_88 : grade 88 = 60929 := by decide +kernel
private theorem grade_89 : grade 89 = 59891 := by decide +kernel
private theorem grade_90 : grade 90 = 58857 := by decide +kernel
private theorem grade_91 : grade 91 = 57827 := by decide +kernel
private theorem grade_92 : grade 92 = 56802 := by decide +kernel
private theorem grade_93 : grade 93 = 55778 := by decide +kernel
private theorem grade_94 : grade 94 = 54758 := by decide +kernel
private theorem grade_95 : grade 95 = 53744 := by decide +kernel
private theorem grade_96 : grade 96 = 52736 := by decide +kernel
private theorem grade_97 : grade 97 = 51735 := by decide +kernel
private theorem grade_98 : grade 98 = 50741 := by decide +kernel
private theorem grade_99 : grade 99 = 49749 := by decide +kernel
private theorem grade_100 : grade 100 = 48763 := by decide +kernel
private theorem grade_101 : grade 101 = 47785 := by decide +kernel
private theorem grade_102 : grade 102 = 46816 := by decide +kernel
private theorem grade_103 : grade 103 = 45855 := by decide +kernel
private theorem grade_104 : grade 104 = 44895 := by decide +kernel
private theorem grade_105 : grade 105 = 43945 := by decide +kernel
private theorem grade_106 : grade 106 = 43005 := by decide +kernel
private theorem grade_107 : grade 107 = 42075 := by decide +kernel
private theorem grade_108 : grade 108 = 41146 := by decide +kernel
private theorem grade_109 : grade 109 = 40228 := by decide +kernel
private theorem grade_110 : grade 110 = 39322 := by decide +kernel
private theorem grade_111 : grade 111 = 38422 := by decide +kernel
private theorem grade_112 : grade 112 = 37528 := by decide +kernel
private theorem grade_113 : grade 113 = 36647 := by decide +kernel
private theorem grade_114 : grade 114 = 35777 := by decide +kernel
private theorem grade_115 : grade 115 = 34909 := by decide +kernel
private theorem grade_116 : grade 116 = 34055 := by decide +kernel
private theorem grade_117 : grade 117 = 33214 := by decide +kernel
private theorem grade_118 : grade 118 = 32374 := by decide +kernel
private theorem grade_119 : grade 119 = 31549 := by decide +kernel
private theorem grade_120 : grade 120 = 30737 := by decide +kernel
private theorem grade_121 : grade 121 = 29927 := by decide +kernel
private theorem grade_122 : grade 122 = 29133 := by decide +kernel
private theorem grade_123 : grade 123 = 28349 := by decide +kernel
private theorem grade_124 : grade 124 = 27571 := by decide +kernel
private theorem grade_125 : grade 125 = 26810 := by decide +kernel
private theorem grade_126 : grade 126 = 26054 := by decide +kernel
private theorem grade_127 : grade 127 = 25310 := by decide +kernel
private theorem grade_128 : grade 128 = 24581 := by decide +kernel
private theorem grade_129 : grade 129 = 23855 := by decide +kernel
private theorem grade_130 : grade 130 = 23147 := by decide +kernel
private theorem grade_131 : grade 131 = 22445 := by decide +kernel
private theorem grade_132 : grade 132 = 21756 := by decide +kernel
private theorem grade_133 : grade 133 = 21080 := by decide +kernel
private theorem grade_134 : grade 134 = 20410 := by decide +kernel
private theorem grade_135 : grade 135 = 19760 := by decide +kernel
private theorem grade_136 : grade 136 = 19110 := by decide +kernel
private theorem grade_137 : grade 137 = 18479 := by decide +kernel
private theorem grade_138 : grade 138 = 17855 := by decide +kernel
private theorem grade_139 : grade 139 = 17244 := by decide +kernel
private theorem grade_140 : grade 140 = 16645 := by decide +kernel
private theorem grade_141 : grade 141 = 16054 := by decide +kernel
private theorem grade_142 : grade 142 = 15480 := by decide +kernel
private theorem grade_143 : grade 143 = 14909 := by decide +kernel
private theorem grade_144 : grade 144 = 14356 := by decide +kernel
private theorem grade_145 : grade 145 = 13809 := by decide +kernel
private theorem grade_146 : grade 146 = 13276 := by decide +kernel
private theorem grade_147 : grade 147 = 12754 := by decide +kernel
private theorem grade_148 : grade 148 = 12241 := by decide +kernel
private theorem grade_149 : grade 149 = 11743 := by decide +kernel
private theorem grade_150 : grade 150 = 11251 := by decide +kernel
private theorem grade_151 : grade 151 = 10775 := by decide +kernel
private theorem grade_152 : grade 152 = 10305 := by decide +kernel
private theorem grade_153 : grade 153 = 9850 := by decide +kernel
private theorem grade_154 : grade 154 = 9404 := by decide +kernel
private theorem grade_155 : grade 155 = 8969 := by decide +kernel
private theorem grade_156 : grade 156 = 8547 := by decide +kernel
private theorem grade_157 : grade 157 = 8133 := by decide +kernel
private theorem grade_158 : grade 158 = 7734 := by decide +kernel
private theorem grade_159 : grade 159 = 7341 := by decide +kernel
private theorem grade_160 : grade 160 = 6963 := by decide +kernel
private theorem grade_161 : grade 161 = 6593 := by decide +kernel
private theorem grade_162 : grade 162 = 6236 := by decide +kernel
private theorem grade_163 : grade 163 = 5889 := by decide +kernel
private theorem grade_164 : grade 164 = 5553 := by decide +kernel
private theorem grade_165 : grade 165 = 5229 := by decide +kernel
private theorem grade_166 : grade 166 = 4914 := by decide +kernel
private theorem grade_167 : grade 167 = 4612 := by decide +kernel
private theorem grade_168 : grade 168 = 4319 := by decide +kernel
private theorem grade_169 : grade 169 = 4039 := by decide +kernel
private theorem grade_170 : grade 170 = 3767 := by decide +kernel
private theorem grade_171 : grade 171 = 3509 := by decide +kernel
private theorem grade_172 : grade 172 = 3259 := by decide +kernel
private theorem grade_173 : grade 173 = 3022 := by decide +kernel
private theorem grade_174 : grade 174 = 2794 := by decide +kernel
private theorem grade_175 : grade 175 = 2578 := by decide +kernel
private theorem grade_176 : grade 176 = 2371 := by decide +kernel
private theorem grade_177 : grade 177 = 2176 := by decide +kernel
private theorem grade_178 : grade 178 = 1990 := by decide +kernel
private theorem grade_179 : grade 179 = 1815 := by decide +kernel
private theorem grade_180 : grade 180 = 1650 := by decide +kernel
private theorem grade_181 : grade 181 = 1495 := by decide +kernel
private theorem grade_182 : grade 182 = 1350 := by decide +kernel
private theorem grade_183 : grade 183 = 1215 := by decide +kernel
private theorem grade_184 : grade 184 = 1089 := by decide +kernel
private theorem grade_185 : grade 185 = 972 := by decide +kernel
private theorem grade_186 : grade 186 = 864 := by decide +kernel
private theorem grade_187 : grade 187 = 764 := by decide +kernel
private theorem grade_188 : grade 188 = 672 := by decide +kernel
private theorem grade_189 : grade 189 = 588 := by decide +kernel
private theorem grade_190 : grade 190 = 511 := by decide +kernel
private theorem grade_191 : grade 191 = 441 := by decide +kernel
private theorem grade_192 : grade 192 = 378 := by decide +kernel
private theorem grade_193 : grade 193 = 321 := by decide +kernel
private theorem grade_194 : grade 194 = 270 := by decide +kernel
private theorem grade_195 : grade 195 = 225 := by decide +kernel
private theorem grade_196 : grade 196 = 185 := by decide +kernel
private theorem grade_197 : grade 197 = 150 := by decide +kernel
private theorem grade_198 : grade 198 = 120 := by decide +kernel

private theorem grade_table (q : Fin 199) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 199 ≤ 7503658 := by
  change (∑ q ∈ range 199, ∑ u ∈ range (209 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 63)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 199, ∑ u ∈ range (209 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_allowance q u)
    _ = ∑ q : Fin 199, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 199, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 7503658 := by decide +kernel
end Koala7000.ScalarCore
