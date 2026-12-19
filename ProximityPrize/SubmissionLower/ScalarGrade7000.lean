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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (197 - q)

private def gradeTable : Fin 189 → ℕ
  | 0 => 138
  | 1 => 411
  | 2 => 816
  | 3 => 1350
  | 4 => 2010
  | 5 => 2793
  | 6 => 3696
  | 7 => 4716
  | 8 => 5850
  | 9 => 7095
  | 10 => 8448
  | 11 => 9906
  | 12 => 11466
  | 13 => 13125
  | 14 => 14880
  | 15 => 16728
  | 16 => 18666
  | 17 => 20691
  | 18 => 22800
  | 19 => 24990
  | 20 => 27258
  | 21 => 29601
  | 22 => 32016
  | 23 => 34500
  | 24 => 37050
  | 25 => 39663
  | 26 => 42336
  | 27 => 45066
  | 28 => 47740
  | 29 => 50358
  | 30 => 52921
  | 31 => 55428
  | 32 => 57880
  | 33 => 60170
  | 34 => 62302
  | 35 => 64279
  | 36 => 66103
  | 37 => 67778
  | 38 => 69307
  | 39 => 70693
  | 40 => 71939
  | 41 => 73048
  | 42 => 74023
  | 43 => 74867
  | 44 => 75583
  | 45 => 76174
  | 46 => 76643
  | 47 => 76993
  | 48 => 77227
  | 49 => 77348
  | 50 => 77359
  | 51 => 77263
  | 52 => 77063
  | 53 => 76762
  | 54 => 76363
  | 55 => 75869
  | 56 => 75283
  | 57 => 74608
  | 58 => 73847
  | 59 => 73003
  | 60 => 72079
  | 61 => 71155
  | 62 => 70231
  | 63 => 69307
  | 64 => 68383
  | 65 => 67459
  | 66 => 66535
  | 67 => 65611
  | 68 => 64687
  | 69 => 63763
  | 70 => 62839
  | 71 => 61915
  | 72 => 60991
  | 73 => 60067
  | 74 => 59143
  | 75 => 58219
  | 76 => 57295
  | 77 => 56371
  | 78 => 55447
  | 79 => 54523
  | 80 => 53600
  | 81 => 52678
  | 82 => 51758
  | 83 => 50840
  | 84 => 49925
  | 85 => 49013
  | 86 => 48105
  | 87 => 47201
  | 88 => 46301
  | 89 => 45402
  | 90 => 44508
  | 91 => 43620
  | 92 => 42738
  | 93 => 41863
  | 94 => 40993
  | 95 => 40125
  | 96 => 39265
  | 97 => 38413
  | 98 => 37570
  | 99 => 36729
  | 100 => 35895
  | 101 => 35071
  | 102 => 34257
  | 103 => 33445
  | 104 => 32642
  | 105 => 31850
  | 106 => 31066
  | 107 => 30286
  | 108 => 29518
  | 109 => 28762
  | 110 => 28007
  | 111 => 27265
  | 112 => 26536
  | 113 => 25808
  | 114 => 25094
  | 115 => 24392
  | 116 => 23693
  | 117 => 23009
  | 118 => 22333
  | 119 => 21665
  | 120 => 21013
  | 121 => 20363
  | 122 => 19728
  | 123 => 19103
  | 124 => 18485
  | 125 => 17885
  | 126 => 17285
  | 127 => 16703
  | 128 => 16127
  | 129 => 15564
  | 130 => 15012
  | 131 => 14468
  | 132 => 13939
  | 133 => 13415
  | 134 => 12909
  | 135 => 12405
  | 136 => 11921
  | 137 => 11438
  | 138 => 10976
  | 139 => 10514
  | 140 => 10073
  | 141 => 9633
  | 142 => 9213
  | 143 => 8795
  | 144 => 8395
  | 145 => 8000
  | 146 => 7620
  | 147 => 7248
  | 148 => 6887
  | 149 => 6539
  | 150 => 6197
  | 151 => 5873
  | 152 => 5549
  | 153 => 5243
  | 154 => 4944
  | 155 => 4655
  | 156 => 4381
  | 157 => 4109
  | 158 => 3853
  | 159 => 3605
  | 160 => 3365
  | 161 => 3140
  | 162 => 2918
  | 163 => 2708
  | 164 => 2512
  | 165 => 2317
  | 166 => 2135
  | 167 => 1966
  | 168 => 1798
  | 169 => 1642
  | 170 => 1498
  | 171 => 1358
  | 172 => 1226
  | 173 => 1105
  | 174 => 993
  | 175 => 883
  | 176 => 783
  | 177 => 693
  | 178 => 609
  | 179 => 528
  | 180 => 456
  | 181 => 392
  | 182 => 336
  | 183 => 280
  | 184 => 231
  | 185 => 189
  | 186 => 153
  | 187 => 123
  | 188 => 95
  | _ => 0

private theorem grade_0 : grade 0 = 138 := by decide +kernel
private theorem grade_1 : grade 1 = 411 := by decide +kernel
private theorem grade_2 : grade 2 = 816 := by decide +kernel
private theorem grade_3 : grade 3 = 1350 := by decide +kernel
private theorem grade_4 : grade 4 = 2010 := by decide +kernel
private theorem grade_5 : grade 5 = 2793 := by decide +kernel
private theorem grade_6 : grade 6 = 3696 := by decide +kernel
private theorem grade_7 : grade 7 = 4716 := by decide +kernel
private theorem grade_8 : grade 8 = 5850 := by decide +kernel
private theorem grade_9 : grade 9 = 7095 := by decide +kernel
private theorem grade_10 : grade 10 = 8448 := by decide +kernel
private theorem grade_11 : grade 11 = 9906 := by decide +kernel
private theorem grade_12 : grade 12 = 11466 := by decide +kernel
private theorem grade_13 : grade 13 = 13125 := by decide +kernel
private theorem grade_14 : grade 14 = 14880 := by decide +kernel
private theorem grade_15 : grade 15 = 16728 := by decide +kernel
private theorem grade_16 : grade 16 = 18666 := by decide +kernel
private theorem grade_17 : grade 17 = 20691 := by decide +kernel
private theorem grade_18 : grade 18 = 22800 := by decide +kernel
private theorem grade_19 : grade 19 = 24990 := by decide +kernel
private theorem grade_20 : grade 20 = 27258 := by decide +kernel
private theorem grade_21 : grade 21 = 29601 := by decide +kernel
private theorem grade_22 : grade 22 = 32016 := by decide +kernel
private theorem grade_23 : grade 23 = 34500 := by decide +kernel
private theorem grade_24 : grade 24 = 37050 := by decide +kernel
private theorem grade_25 : grade 25 = 39663 := by decide +kernel
private theorem grade_26 : grade 26 = 42336 := by decide +kernel
private theorem grade_27 : grade 27 = 45066 := by decide +kernel
private theorem grade_28 : grade 28 = 47740 := by decide +kernel
private theorem grade_29 : grade 29 = 50358 := by decide +kernel
private theorem grade_30 : grade 30 = 52921 := by decide +kernel
private theorem grade_31 : grade 31 = 55428 := by decide +kernel
private theorem grade_32 : grade 32 = 57880 := by decide +kernel
private theorem grade_33 : grade 33 = 60170 := by decide +kernel
private theorem grade_34 : grade 34 = 62302 := by decide +kernel
private theorem grade_35 : grade 35 = 64279 := by decide +kernel
private theorem grade_36 : grade 36 = 66103 := by decide +kernel
private theorem grade_37 : grade 37 = 67778 := by decide +kernel
private theorem grade_38 : grade 38 = 69307 := by decide +kernel
private theorem grade_39 : grade 39 = 70693 := by decide +kernel
private theorem grade_40 : grade 40 = 71939 := by decide +kernel
private theorem grade_41 : grade 41 = 73048 := by decide +kernel
private theorem grade_42 : grade 42 = 74023 := by decide +kernel
private theorem grade_43 : grade 43 = 74867 := by decide +kernel
private theorem grade_44 : grade 44 = 75583 := by decide +kernel
private theorem grade_45 : grade 45 = 76174 := by decide +kernel
private theorem grade_46 : grade 46 = 76643 := by decide +kernel
private theorem grade_47 : grade 47 = 76993 := by decide +kernel
private theorem grade_48 : grade 48 = 77227 := by decide +kernel
private theorem grade_49 : grade 49 = 77348 := by decide +kernel
private theorem grade_50 : grade 50 = 77359 := by decide +kernel
private theorem grade_51 : grade 51 = 77263 := by decide +kernel
private theorem grade_52 : grade 52 = 77063 := by decide +kernel
private theorem grade_53 : grade 53 = 76762 := by decide +kernel
private theorem grade_54 : grade 54 = 76363 := by decide +kernel
private theorem grade_55 : grade 55 = 75869 := by decide +kernel
private theorem grade_56 : grade 56 = 75283 := by decide +kernel
private theorem grade_57 : grade 57 = 74608 := by decide +kernel
private theorem grade_58 : grade 58 = 73847 := by decide +kernel
private theorem grade_59 : grade 59 = 73003 := by decide +kernel
private theorem grade_60 : grade 60 = 72079 := by decide +kernel
private theorem grade_61 : grade 61 = 71155 := by decide +kernel
private theorem grade_62 : grade 62 = 70231 := by decide +kernel
private theorem grade_63 : grade 63 = 69307 := by decide +kernel
private theorem grade_64 : grade 64 = 68383 := by decide +kernel
private theorem grade_65 : grade 65 = 67459 := by decide +kernel
private theorem grade_66 : grade 66 = 66535 := by decide +kernel
private theorem grade_67 : grade 67 = 65611 := by decide +kernel
private theorem grade_68 : grade 68 = 64687 := by decide +kernel
private theorem grade_69 : grade 69 = 63763 := by decide +kernel
private theorem grade_70 : grade 70 = 62839 := by decide +kernel
private theorem grade_71 : grade 71 = 61915 := by decide +kernel
private theorem grade_72 : grade 72 = 60991 := by decide +kernel
private theorem grade_73 : grade 73 = 60067 := by decide +kernel
private theorem grade_74 : grade 74 = 59143 := by decide +kernel
private theorem grade_75 : grade 75 = 58219 := by decide +kernel
private theorem grade_76 : grade 76 = 57295 := by decide +kernel
private theorem grade_77 : grade 77 = 56371 := by decide +kernel
private theorem grade_78 : grade 78 = 55447 := by decide +kernel
private theorem grade_79 : grade 79 = 54523 := by decide +kernel
private theorem grade_80 : grade 80 = 53600 := by decide +kernel
private theorem grade_81 : grade 81 = 52678 := by decide +kernel
private theorem grade_82 : grade 82 = 51758 := by decide +kernel
private theorem grade_83 : grade 83 = 50840 := by decide +kernel
private theorem grade_84 : grade 84 = 49925 := by decide +kernel
private theorem grade_85 : grade 85 = 49013 := by decide +kernel
private theorem grade_86 : grade 86 = 48105 := by decide +kernel
private theorem grade_87 : grade 87 = 47201 := by decide +kernel
private theorem grade_88 : grade 88 = 46301 := by decide +kernel
private theorem grade_89 : grade 89 = 45402 := by decide +kernel
private theorem grade_90 : grade 90 = 44508 := by decide +kernel
private theorem grade_91 : grade 91 = 43620 := by decide +kernel
private theorem grade_92 : grade 92 = 42738 := by decide +kernel
private theorem grade_93 : grade 93 = 41863 := by decide +kernel
private theorem grade_94 : grade 94 = 40993 := by decide +kernel
private theorem grade_95 : grade 95 = 40125 := by decide +kernel
private theorem grade_96 : grade 96 = 39265 := by decide +kernel
private theorem grade_97 : grade 97 = 38413 := by decide +kernel
private theorem grade_98 : grade 98 = 37570 := by decide +kernel
private theorem grade_99 : grade 99 = 36729 := by decide +kernel
private theorem grade_100 : grade 100 = 35895 := by decide +kernel
private theorem grade_101 : grade 101 = 35071 := by decide +kernel
private theorem grade_102 : grade 102 = 34257 := by decide +kernel
private theorem grade_103 : grade 103 = 33445 := by decide +kernel
private theorem grade_104 : grade 104 = 32642 := by decide +kernel
private theorem grade_105 : grade 105 = 31850 := by decide +kernel
private theorem grade_106 : grade 106 = 31066 := by decide +kernel
private theorem grade_107 : grade 107 = 30286 := by decide +kernel
private theorem grade_108 : grade 108 = 29518 := by decide +kernel
private theorem grade_109 : grade 109 = 28762 := by decide +kernel
private theorem grade_110 : grade 110 = 28007 := by decide +kernel
private theorem grade_111 : grade 111 = 27265 := by decide +kernel
private theorem grade_112 : grade 112 = 26536 := by decide +kernel
private theorem grade_113 : grade 113 = 25808 := by decide +kernel
private theorem grade_114 : grade 114 = 25094 := by decide +kernel
private theorem grade_115 : grade 115 = 24392 := by decide +kernel
private theorem grade_116 : grade 116 = 23693 := by decide +kernel
private theorem grade_117 : grade 117 = 23009 := by decide +kernel
private theorem grade_118 : grade 118 = 22333 := by decide +kernel
private theorem grade_119 : grade 119 = 21665 := by decide +kernel
private theorem grade_120 : grade 120 = 21013 := by decide +kernel
private theorem grade_121 : grade 121 = 20363 := by decide +kernel
private theorem grade_122 : grade 122 = 19728 := by decide +kernel
private theorem grade_123 : grade 123 = 19103 := by decide +kernel
private theorem grade_124 : grade 124 = 18485 := by decide +kernel
private theorem grade_125 : grade 125 = 17885 := by decide +kernel
private theorem grade_126 : grade 126 = 17285 := by decide +kernel
private theorem grade_127 : grade 127 = 16703 := by decide +kernel
private theorem grade_128 : grade 128 = 16127 := by decide +kernel
private theorem grade_129 : grade 129 = 15564 := by decide +kernel
private theorem grade_130 : grade 130 = 15012 := by decide +kernel
private theorem grade_131 : grade 131 = 14468 := by decide +kernel
private theorem grade_132 : grade 132 = 13939 := by decide +kernel
private theorem grade_133 : grade 133 = 13415 := by decide +kernel
private theorem grade_134 : grade 134 = 12909 := by decide +kernel
private theorem grade_135 : grade 135 = 12405 := by decide +kernel
private theorem grade_136 : grade 136 = 11921 := by decide +kernel
private theorem grade_137 : grade 137 = 11438 := by decide +kernel
private theorem grade_138 : grade 138 = 10976 := by decide +kernel
private theorem grade_139 : grade 139 = 10514 := by decide +kernel
private theorem grade_140 : grade 140 = 10073 := by decide +kernel
private theorem grade_141 : grade 141 = 9633 := by decide +kernel
private theorem grade_142 : grade 142 = 9213 := by decide +kernel
private theorem grade_143 : grade 143 = 8795 := by decide +kernel
private theorem grade_144 : grade 144 = 8395 := by decide +kernel
private theorem grade_145 : grade 145 = 8000 := by decide +kernel
private theorem grade_146 : grade 146 = 7620 := by decide +kernel
private theorem grade_147 : grade 147 = 7248 := by decide +kernel
private theorem grade_148 : grade 148 = 6887 := by decide +kernel
private theorem grade_149 : grade 149 = 6539 := by decide +kernel
private theorem grade_150 : grade 150 = 6197 := by decide +kernel
private theorem grade_151 : grade 151 = 5873 := by decide +kernel
private theorem grade_152 : grade 152 = 5549 := by decide +kernel
private theorem grade_153 : grade 153 = 5243 := by decide +kernel
private theorem grade_154 : grade 154 = 4944 := by decide +kernel
private theorem grade_155 : grade 155 = 4655 := by decide +kernel
private theorem grade_156 : grade 156 = 4381 := by decide +kernel
private theorem grade_157 : grade 157 = 4109 := by decide +kernel
private theorem grade_158 : grade 158 = 3853 := by decide +kernel
private theorem grade_159 : grade 159 = 3605 := by decide +kernel
private theorem grade_160 : grade 160 = 3365 := by decide +kernel
private theorem grade_161 : grade 161 = 3140 := by decide +kernel
private theorem grade_162 : grade 162 = 2918 := by decide +kernel
private theorem grade_163 : grade 163 = 2708 := by decide +kernel
private theorem grade_164 : grade 164 = 2512 := by decide +kernel
private theorem grade_165 : grade 165 = 2317 := by decide +kernel
private theorem grade_166 : grade 166 = 2135 := by decide +kernel
private theorem grade_167 : grade 167 = 1966 := by decide +kernel
private theorem grade_168 : grade 168 = 1798 := by decide +kernel
private theorem grade_169 : grade 169 = 1642 := by decide +kernel
private theorem grade_170 : grade 170 = 1498 := by decide +kernel
private theorem grade_171 : grade 171 = 1358 := by decide +kernel
private theorem grade_172 : grade 172 = 1226 := by decide +kernel
private theorem grade_173 : grade 173 = 1105 := by decide +kernel
private theorem grade_174 : grade 174 = 993 := by decide +kernel
private theorem grade_175 : grade 175 = 883 := by decide +kernel
private theorem grade_176 : grade 176 = 783 := by decide +kernel
private theorem grade_177 : grade 177 = 693 := by decide +kernel
private theorem grade_178 : grade 178 = 609 := by decide +kernel
private theorem grade_179 : grade 179 = 528 := by decide +kernel
private theorem grade_180 : grade 180 = 456 := by decide +kernel
private theorem grade_181 : grade 181 = 392 := by decide +kernel
private theorem grade_182 : grade 182 = 336 := by decide +kernel
private theorem grade_183 : grade 183 = 280 := by decide +kernel
private theorem grade_184 : grade 184 = 231 := by decide +kernel
private theorem grade_185 : grade 185 = 189 := by decide +kernel
private theorem grade_186 : grade 186 = 153 := by decide +kernel
private theorem grade_187 : grade 187 = 123 := by decide +kernel
private theorem grade_188 : grade 188 = 95 := by decide +kernel

private theorem grade_table (q : Fin 189) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 189 ≤ 5928047 := by
  change (∑ q ∈ range 189, ∑ u ∈ range (197 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 59)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 189, ∑ u ∈ range (197 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 189, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 189, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 5928047 := by decide +kernel
end Koala7000.ScalarCore
