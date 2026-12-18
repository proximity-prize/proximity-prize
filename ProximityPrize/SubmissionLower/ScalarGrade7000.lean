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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (208 - q)

private def gradeTable : Fin 200 → ℕ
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
  | 28 => 51212
  | 29 => 54054
  | 30 => 56841
  | 31 => 59572
  | 32 => 62248
  | 33 => 64869
  | 34 => 67435
  | 35 => 69947
  | 36 => 72290
  | 37 => 74470
  | 38 => 76490
  | 39 => 78351
  | 40 => 80058
  | 41 => 81614
  | 42 => 83022
  | 43 => 84285
  | 44 => 85406
  | 45 => 86388
  | 46 => 87234
  | 47 => 87946
  | 48 => 88528
  | 49 => 88983
  | 50 => 89314
  | 51 => 89524
  | 52 => 89616
  | 53 => 89593
  | 54 => 89458
  | 55 => 89214
  | 56 => 88864
  | 57 => 88411
  | 58 => 87858
  | 59 => 87208
  | 60 => 86464
  | 61 => 85629
  | 62 => 84706
  | 63 => 83698
  | 64 => 82690
  | 65 => 81682
  | 66 => 80674
  | 67 => 79666
  | 68 => 78658
  | 69 => 77650
  | 70 => 76642
  | 71 => 75634
  | 72 => 74626
  | 73 => 73618
  | 74 => 72610
  | 75 => 71602
  | 76 => 70594
  | 77 => 69586
  | 78 => 68578
  | 79 => 67570
  | 80 => 66562
  | 81 => 65554
  | 82 => 64546
  | 83 => 63538
  | 84 => 62530
  | 85 => 61523
  | 86 => 60517
  | 87 => 59513
  | 88 => 58511
  | 89 => 57512
  | 90 => 56516
  | 91 => 55524
  | 92 => 54532
  | 93 => 53544
  | 94 => 52561
  | 95 => 51583
  | 96 => 50611
  | 97 => 49645
  | 98 => 48684
  | 99 => 47725
  | 100 => 46773
  | 101 => 45829
  | 102 => 44893
  | 103 => 43963
  | 104 => 43036
  | 105 => 42118
  | 106 => 41210
  | 107 => 40310
  | 108 => 39412
  | 109 => 38525
  | 110 => 37649
  | 111 => 36779
  | 112 => 35915
  | 113 => 35063
  | 114 => 34222
  | 115 => 33383
  | 116 => 32557
  | 117 => 31745
  | 118 => 30933
  | 119 => 30135
  | 120 => 29351
  | 121 => 28568
  | 122 => 27800
  | 123 => 27044
  | 124 => 26292
  | 125 => 25556
  | 126 => 24827
  | 127 => 24108
  | 128 => 23406
  | 129 => 22704
  | 130 => 22020
  | 131 => 21344
  | 132 => 20678
  | 133 => 20028
  | 134 => 19381
  | 135 => 18753
  | 136 => 18128
  | 137 => 17520
  | 138 => 16920
  | 139 => 16332
  | 140 => 15756
  | 141 => 15189
  | 142 => 14637
  | 143 => 14091
  | 144 => 13562
  | 145 => 13038
  | 146 => 12532
  | 147 => 12030
  | 148 => 11546
  | 149 => 11067
  | 150 => 10605
  | 151 => 10149
  | 152 => 9708
  | 153 => 9276
  | 154 => 8856
  | 155 => 8448
  | 156 => 8048
  | 157 => 7665
  | 158 => 7285
  | 159 => 6924
  | 160 => 6566
  | 161 => 6224
  | 162 => 5892
  | 163 => 5568
  | 164 => 5262
  | 165 => 4956
  | 166 => 4667
  | 167 => 4388
  | 168 => 4116
  | 169 => 3860
  | 170 => 3608
  | 171 => 3368
  | 172 => 3143
  | 173 => 2919
  | 174 => 2709
  | 175 => 2513
  | 176 => 2317
  | 177 => 2135
  | 178 => 1966
  | 179 => 1798
  | 180 => 1642
  | 181 => 1498
  | 182 => 1358
  | 183 => 1226
  | 184 => 1105
  | 185 => 993
  | 186 => 883
  | 187 => 783
  | 188 => 693
  | 189 => 609
  | 190 => 528
  | 191 => 456
  | 192 => 392
  | 193 => 336
  | 194 => 280
  | 195 => 231
  | 196 => 189
  | 197 => 153
  | 198 => 123
  | 199 => 95
  | _ => 0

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
private theorem grade_28 : grade 28 = 51212 := by decide +kernel
private theorem grade_29 : grade 29 = 54054 := by decide +kernel
private theorem grade_30 : grade 30 = 56841 := by decide +kernel
private theorem grade_31 : grade 31 = 59572 := by decide +kernel
private theorem grade_32 : grade 32 = 62248 := by decide +kernel
private theorem grade_33 : grade 33 = 64869 := by decide +kernel
private theorem grade_34 : grade 34 = 67435 := by decide +kernel
private theorem grade_35 : grade 35 = 69947 := by decide +kernel
private theorem grade_36 : grade 36 = 72290 := by decide +kernel
private theorem grade_37 : grade 37 = 74470 := by decide +kernel
private theorem grade_38 : grade 38 = 76490 := by decide +kernel
private theorem grade_39 : grade 39 = 78351 := by decide +kernel
private theorem grade_40 : grade 40 = 80058 := by decide +kernel
private theorem grade_41 : grade 41 = 81614 := by decide +kernel
private theorem grade_42 : grade 42 = 83022 := by decide +kernel
private theorem grade_43 : grade 43 = 84285 := by decide +kernel
private theorem grade_44 : grade 44 = 85406 := by decide +kernel
private theorem grade_45 : grade 45 = 86388 := by decide +kernel
private theorem grade_46 : grade 46 = 87234 := by decide +kernel
private theorem grade_47 : grade 47 = 87946 := by decide +kernel
private theorem grade_48 : grade 48 = 88528 := by decide +kernel
private theorem grade_49 : grade 49 = 88983 := by decide +kernel
private theorem grade_50 : grade 50 = 89314 := by decide +kernel
private theorem grade_51 : grade 51 = 89524 := by decide +kernel
private theorem grade_52 : grade 52 = 89616 := by decide +kernel
private theorem grade_53 : grade 53 = 89593 := by decide +kernel
private theorem grade_54 : grade 54 = 89458 := by decide +kernel
private theorem grade_55 : grade 55 = 89214 := by decide +kernel
private theorem grade_56 : grade 56 = 88864 := by decide +kernel
private theorem grade_57 : grade 57 = 88411 := by decide +kernel
private theorem grade_58 : grade 58 = 87858 := by decide +kernel
private theorem grade_59 : grade 59 = 87208 := by decide +kernel
private theorem grade_60 : grade 60 = 86464 := by decide +kernel
private theorem grade_61 : grade 61 = 85629 := by decide +kernel
private theorem grade_62 : grade 62 = 84706 := by decide +kernel
private theorem grade_63 : grade 63 = 83698 := by decide +kernel
private theorem grade_64 : grade 64 = 82690 := by decide +kernel
private theorem grade_65 : grade 65 = 81682 := by decide +kernel
private theorem grade_66 : grade 66 = 80674 := by decide +kernel
private theorem grade_67 : grade 67 = 79666 := by decide +kernel
private theorem grade_68 : grade 68 = 78658 := by decide +kernel
private theorem grade_69 : grade 69 = 77650 := by decide +kernel
private theorem grade_70 : grade 70 = 76642 := by decide +kernel
private theorem grade_71 : grade 71 = 75634 := by decide +kernel
private theorem grade_72 : grade 72 = 74626 := by decide +kernel
private theorem grade_73 : grade 73 = 73618 := by decide +kernel
private theorem grade_74 : grade 74 = 72610 := by decide +kernel
private theorem grade_75 : grade 75 = 71602 := by decide +kernel
private theorem grade_76 : grade 76 = 70594 := by decide +kernel
private theorem grade_77 : grade 77 = 69586 := by decide +kernel
private theorem grade_78 : grade 78 = 68578 := by decide +kernel
private theorem grade_79 : grade 79 = 67570 := by decide +kernel
private theorem grade_80 : grade 80 = 66562 := by decide +kernel
private theorem grade_81 : grade 81 = 65554 := by decide +kernel
private theorem grade_82 : grade 82 = 64546 := by decide +kernel
private theorem grade_83 : grade 83 = 63538 := by decide +kernel
private theorem grade_84 : grade 84 = 62530 := by decide +kernel
private theorem grade_85 : grade 85 = 61523 := by decide +kernel
private theorem grade_86 : grade 86 = 60517 := by decide +kernel
private theorem grade_87 : grade 87 = 59513 := by decide +kernel
private theorem grade_88 : grade 88 = 58511 := by decide +kernel
private theorem grade_89 : grade 89 = 57512 := by decide +kernel
private theorem grade_90 : grade 90 = 56516 := by decide +kernel
private theorem grade_91 : grade 91 = 55524 := by decide +kernel
private theorem grade_92 : grade 92 = 54532 := by decide +kernel
private theorem grade_93 : grade 93 = 53544 := by decide +kernel
private theorem grade_94 : grade 94 = 52561 := by decide +kernel
private theorem grade_95 : grade 95 = 51583 := by decide +kernel
private theorem grade_96 : grade 96 = 50611 := by decide +kernel
private theorem grade_97 : grade 97 = 49645 := by decide +kernel
private theorem grade_98 : grade 98 = 48684 := by decide +kernel
private theorem grade_99 : grade 99 = 47725 := by decide +kernel
private theorem grade_100 : grade 100 = 46773 := by decide +kernel
private theorem grade_101 : grade 101 = 45829 := by decide +kernel
private theorem grade_102 : grade 102 = 44893 := by decide +kernel
private theorem grade_103 : grade 103 = 43963 := by decide +kernel
private theorem grade_104 : grade 104 = 43036 := by decide +kernel
private theorem grade_105 : grade 105 = 42118 := by decide +kernel
private theorem grade_106 : grade 106 = 41210 := by decide +kernel
private theorem grade_107 : grade 107 = 40310 := by decide +kernel
private theorem grade_108 : grade 108 = 39412 := by decide +kernel
private theorem grade_109 : grade 109 = 38525 := by decide +kernel
private theorem grade_110 : grade 110 = 37649 := by decide +kernel
private theorem grade_111 : grade 111 = 36779 := by decide +kernel
private theorem grade_112 : grade 112 = 35915 := by decide +kernel
private theorem grade_113 : grade 113 = 35063 := by decide +kernel
private theorem grade_114 : grade 114 = 34222 := by decide +kernel
private theorem grade_115 : grade 115 = 33383 := by decide +kernel
private theorem grade_116 : grade 116 = 32557 := by decide +kernel
private theorem grade_117 : grade 117 = 31745 := by decide +kernel
private theorem grade_118 : grade 118 = 30933 := by decide +kernel
private theorem grade_119 : grade 119 = 30135 := by decide +kernel
private theorem grade_120 : grade 120 = 29351 := by decide +kernel
private theorem grade_121 : grade 121 = 28568 := by decide +kernel
private theorem grade_122 : grade 122 = 27800 := by decide +kernel
private theorem grade_123 : grade 123 = 27044 := by decide +kernel
private theorem grade_124 : grade 124 = 26292 := by decide +kernel
private theorem grade_125 : grade 125 = 25556 := by decide +kernel
private theorem grade_126 : grade 126 = 24827 := by decide +kernel
private theorem grade_127 : grade 127 = 24108 := by decide +kernel
private theorem grade_128 : grade 128 = 23406 := by decide +kernel
private theorem grade_129 : grade 129 = 22704 := by decide +kernel
private theorem grade_130 : grade 130 = 22020 := by decide +kernel
private theorem grade_131 : grade 131 = 21344 := by decide +kernel
private theorem grade_132 : grade 132 = 20678 := by decide +kernel
private theorem grade_133 : grade 133 = 20028 := by decide +kernel
private theorem grade_134 : grade 134 = 19381 := by decide +kernel
private theorem grade_135 : grade 135 = 18753 := by decide +kernel
private theorem grade_136 : grade 136 = 18128 := by decide +kernel
private theorem grade_137 : grade 137 = 17520 := by decide +kernel
private theorem grade_138 : grade 138 = 16920 := by decide +kernel
private theorem grade_139 : grade 139 = 16332 := by decide +kernel
private theorem grade_140 : grade 140 = 15756 := by decide +kernel
private theorem grade_141 : grade 141 = 15189 := by decide +kernel
private theorem grade_142 : grade 142 = 14637 := by decide +kernel
private theorem grade_143 : grade 143 = 14091 := by decide +kernel
private theorem grade_144 : grade 144 = 13562 := by decide +kernel
private theorem grade_145 : grade 145 = 13038 := by decide +kernel
private theorem grade_146 : grade 146 = 12532 := by decide +kernel
private theorem grade_147 : grade 147 = 12030 := by decide +kernel
private theorem grade_148 : grade 148 = 11546 := by decide +kernel
private theorem grade_149 : grade 149 = 11067 := by decide +kernel
private theorem grade_150 : grade 150 = 10605 := by decide +kernel
private theorem grade_151 : grade 151 = 10149 := by decide +kernel
private theorem grade_152 : grade 152 = 9708 := by decide +kernel
private theorem grade_153 : grade 153 = 9276 := by decide +kernel
private theorem grade_154 : grade 154 = 8856 := by decide +kernel
private theorem grade_155 : grade 155 = 8448 := by decide +kernel
private theorem grade_156 : grade 156 = 8048 := by decide +kernel
private theorem grade_157 : grade 157 = 7665 := by decide +kernel
private theorem grade_158 : grade 158 = 7285 := by decide +kernel
private theorem grade_159 : grade 159 = 6924 := by decide +kernel
private theorem grade_160 : grade 160 = 6566 := by decide +kernel
private theorem grade_161 : grade 161 = 6224 := by decide +kernel
private theorem grade_162 : grade 162 = 5892 := by decide +kernel
private theorem grade_163 : grade 163 = 5568 := by decide +kernel
private theorem grade_164 : grade 164 = 5262 := by decide +kernel
private theorem grade_165 : grade 165 = 4956 := by decide +kernel
private theorem grade_166 : grade 166 = 4667 := by decide +kernel
private theorem grade_167 : grade 167 = 4388 := by decide +kernel
private theorem grade_168 : grade 168 = 4116 := by decide +kernel
private theorem grade_169 : grade 169 = 3860 := by decide +kernel
private theorem grade_170 : grade 170 = 3608 := by decide +kernel
private theorem grade_171 : grade 171 = 3368 := by decide +kernel
private theorem grade_172 : grade 172 = 3143 := by decide +kernel
private theorem grade_173 : grade 173 = 2919 := by decide +kernel
private theorem grade_174 : grade 174 = 2709 := by decide +kernel
private theorem grade_175 : grade 175 = 2513 := by decide +kernel
private theorem grade_176 : grade 176 = 2317 := by decide +kernel
private theorem grade_177 : grade 177 = 2135 := by decide +kernel
private theorem grade_178 : grade 178 = 1966 := by decide +kernel
private theorem grade_179 : grade 179 = 1798 := by decide +kernel
private theorem grade_180 : grade 180 = 1642 := by decide +kernel
private theorem grade_181 : grade 181 = 1498 := by decide +kernel
private theorem grade_182 : grade 182 = 1358 := by decide +kernel
private theorem grade_183 : grade 183 = 1226 := by decide +kernel
private theorem grade_184 : grade 184 = 1105 := by decide +kernel
private theorem grade_185 : grade 185 = 993 := by decide +kernel
private theorem grade_186 : grade 186 = 883 := by decide +kernel
private theorem grade_187 : grade 187 = 783 := by decide +kernel
private theorem grade_188 : grade 188 = 693 := by decide +kernel
private theorem grade_189 : grade 189 = 609 := by decide +kernel
private theorem grade_190 : grade 190 = 528 := by decide +kernel
private theorem grade_191 : grade 191 = 456 := by decide +kernel
private theorem grade_192 : grade 192 = 392 := by decide +kernel
private theorem grade_193 : grade 193 = 336 := by decide +kernel
private theorem grade_194 : grade 194 = 280 := by decide +kernel
private theorem grade_195 : grade 195 = 231 := by decide +kernel
private theorem grade_196 : grade 196 = 189 := by decide +kernel
private theorem grade_197 : grade 197 = 153 := by decide +kernel
private theorem grade_198 : grade 198 = 123 := by decide +kernel
private theorem grade_199 : grade 199 = 95 := by decide +kernel

private theorem grade_table (q : Fin 200) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 200 ≤ 7251826 := by
  change (∑ q ∈ range 200, ∑ u ∈ range (208 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 62)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 200, ∑ u ∈ range (208 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 200, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 200, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 7251826 := by decide +kernel
end Koala7000.ScalarCore
