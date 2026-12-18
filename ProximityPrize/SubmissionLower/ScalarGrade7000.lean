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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (186 - q)

private def gradeTable : Fin 178 → ℕ
  | 0 => 130
  | 1 => 387
  | 2 => 768
  | 3 => 1270
  | 4 => 1890
  | 5 => 2625
  | 6 => 3472
  | 7 => 4428
  | 8 => 5490
  | 9 => 6655
  | 10 => 7920
  | 11 => 9282
  | 12 => 10738
  | 13 => 12285
  | 14 => 13920
  | 15 => 15640
  | 16 => 17442
  | 17 => 19323
  | 18 => 21280
  | 19 => 23310
  | 20 => 25410
  | 21 => 27577
  | 22 => 29808
  | 23 => 32100
  | 24 => 34450
  | 25 => 36855
  | 26 => 39208
  | 27 => 41509
  | 28 => 43759
  | 29 => 45957
  | 30 => 48104
  | 31 => 50200
  | 32 => 52145
  | 33 => 53942
  | 34 => 55595
  | 35 => 57107
  | 36 => 58481
  | 37 => 59719
  | 38 => 60825
  | 39 => 61802
  | 40 => 62653
  | 41 => 63381
  | 42 => 63989
  | 43 => 64480
  | 44 => 64857
  | 45 => 65123
  | 46 => 65281
  | 47 => 65334
  | 48 => 65285
  | 49 => 65137
  | 50 => 64893
  | 51 => 64556
  | 52 => 64129
  | 53 => 63615
  | 54 => 63017
  | 55 => 62338
  | 56 => 61581
  | 57 => 60749
  | 58 => 59917
  | 59 => 59085
  | 60 => 58253
  | 61 => 57421
  | 62 => 56589
  | 63 => 55757
  | 64 => 54925
  | 65 => 54093
  | 66 => 53261
  | 67 => 52429
  | 68 => 51597
  | 69 => 50765
  | 70 => 49933
  | 71 => 49101
  | 72 => 48269
  | 73 => 47437
  | 74 => 46605
  | 75 => 45774
  | 76 => 44944
  | 77 => 44116
  | 78 => 43290
  | 79 => 42467
  | 80 => 41647
  | 81 => 40831
  | 82 => 40019
  | 83 => 39207
  | 84 => 38400
  | 85 => 37598
  | 86 => 36802
  | 87 => 36012
  | 88 => 35228
  | 89 => 34445
  | 90 => 33669
  | 91 => 32901
  | 92 => 32141
  | 93 => 31385
  | 94 => 30634
  | 95 => 29892
  | 96 => 29160
  | 97 => 28431
  | 98 => 27709
  | 99 => 26998
  | 100 => 26296
  | 101 => 25596
  | 102 => 24908
  | 103 => 24232
  | 104 => 23556
  | 105 => 22893
  | 106 => 22243
  | 107 => 21593
  | 108 => 20957
  | 109 => 20332
  | 110 => 19710
  | 111 => 19103
  | 112 => 18503
  | 113 => 17911
  | 114 => 17335
  | 115 => 16759
  | 116 => 16199
  | 117 => 15647
  | 118 => 15104
  | 119 => 14575
  | 120 => 14049
  | 121 => 13541
  | 122 => 13035
  | 123 => 12545
  | 124 => 12061
  | 125 => 11590
  | 126 => 11128
  | 127 => 10676
  | 128 => 10235
  | 129 => 9803
  | 130 => 9383
  | 131 => 8971
  | 132 => 8571
  | 133 => 8180
  | 134 => 7800
  | 135 => 7430
  | 136 => 7069
  | 137 => 6721
  | 138 => 6379
  | 139 => 6053
  | 140 => 5729
  | 141 => 5423
  | 142 => 5120
  | 143 => 4831
  | 144 => 4551
  | 145 => 4279
  | 146 => 4023
  | 147 => 3767
  | 148 => 3527
  | 149 => 3295
  | 150 => 3070
  | 151 => 2860
  | 152 => 2653
  | 153 => 2457
  | 154 => 2275
  | 155 => 2093
  | 156 => 1924
  | 157 => 1768
  | 158 => 1612
  | 159 => 1468
  | 160 => 1336
  | 161 => 1206
  | 162 => 1085
  | 163 => 975
  | 164 => 871
  | 165 => 771
  | 166 => 681
  | 167 => 600
  | 168 => 522
  | 169 => 450
  | 170 => 386
  | 171 => 330
  | 172 => 278
  | 173 => 229
  | 174 => 187
  | 175 => 151
  | 176 => 121
  | 177 => 95
  | _ => 0

private theorem grade_0 : grade 0 = 130 := by decide +kernel
private theorem grade_1 : grade 1 = 387 := by decide +kernel
private theorem grade_2 : grade 2 = 768 := by decide +kernel
private theorem grade_3 : grade 3 = 1270 := by decide +kernel
private theorem grade_4 : grade 4 = 1890 := by decide +kernel
private theorem grade_5 : grade 5 = 2625 := by decide +kernel
private theorem grade_6 : grade 6 = 3472 := by decide +kernel
private theorem grade_7 : grade 7 = 4428 := by decide +kernel
private theorem grade_8 : grade 8 = 5490 := by decide +kernel
private theorem grade_9 : grade 9 = 6655 := by decide +kernel
private theorem grade_10 : grade 10 = 7920 := by decide +kernel
private theorem grade_11 : grade 11 = 9282 := by decide +kernel
private theorem grade_12 : grade 12 = 10738 := by decide +kernel
private theorem grade_13 : grade 13 = 12285 := by decide +kernel
private theorem grade_14 : grade 14 = 13920 := by decide +kernel
private theorem grade_15 : grade 15 = 15640 := by decide +kernel
private theorem grade_16 : grade 16 = 17442 := by decide +kernel
private theorem grade_17 : grade 17 = 19323 := by decide +kernel
private theorem grade_18 : grade 18 = 21280 := by decide +kernel
private theorem grade_19 : grade 19 = 23310 := by decide +kernel
private theorem grade_20 : grade 20 = 25410 := by decide +kernel
private theorem grade_21 : grade 21 = 27577 := by decide +kernel
private theorem grade_22 : grade 22 = 29808 := by decide +kernel
private theorem grade_23 : grade 23 = 32100 := by decide +kernel
private theorem grade_24 : grade 24 = 34450 := by decide +kernel
private theorem grade_25 : grade 25 = 36855 := by decide +kernel
private theorem grade_26 : grade 26 = 39208 := by decide +kernel
private theorem grade_27 : grade 27 = 41509 := by decide +kernel
private theorem grade_28 : grade 28 = 43759 := by decide +kernel
private theorem grade_29 : grade 29 = 45957 := by decide +kernel
private theorem grade_30 : grade 30 = 48104 := by decide +kernel
private theorem grade_31 : grade 31 = 50200 := by decide +kernel
private theorem grade_32 : grade 32 = 52145 := by decide +kernel
private theorem grade_33 : grade 33 = 53942 := by decide +kernel
private theorem grade_34 : grade 34 = 55595 := by decide +kernel
private theorem grade_35 : grade 35 = 57107 := by decide +kernel
private theorem grade_36 : grade 36 = 58481 := by decide +kernel
private theorem grade_37 : grade 37 = 59719 := by decide +kernel
private theorem grade_38 : grade 38 = 60825 := by decide +kernel
private theorem grade_39 : grade 39 = 61802 := by decide +kernel
private theorem grade_40 : grade 40 = 62653 := by decide +kernel
private theorem grade_41 : grade 41 = 63381 := by decide +kernel
private theorem grade_42 : grade 42 = 63989 := by decide +kernel
private theorem grade_43 : grade 43 = 64480 := by decide +kernel
private theorem grade_44 : grade 44 = 64857 := by decide +kernel
private theorem grade_45 : grade 45 = 65123 := by decide +kernel
private theorem grade_46 : grade 46 = 65281 := by decide +kernel
private theorem grade_47 : grade 47 = 65334 := by decide +kernel
private theorem grade_48 : grade 48 = 65285 := by decide +kernel
private theorem grade_49 : grade 49 = 65137 := by decide +kernel
private theorem grade_50 : grade 50 = 64893 := by decide +kernel
private theorem grade_51 : grade 51 = 64556 := by decide +kernel
private theorem grade_52 : grade 52 = 64129 := by decide +kernel
private theorem grade_53 : grade 53 = 63615 := by decide +kernel
private theorem grade_54 : grade 54 = 63017 := by decide +kernel
private theorem grade_55 : grade 55 = 62338 := by decide +kernel
private theorem grade_56 : grade 56 = 61581 := by decide +kernel
private theorem grade_57 : grade 57 = 60749 := by decide +kernel
private theorem grade_58 : grade 58 = 59917 := by decide +kernel
private theorem grade_59 : grade 59 = 59085 := by decide +kernel
private theorem grade_60 : grade 60 = 58253 := by decide +kernel
private theorem grade_61 : grade 61 = 57421 := by decide +kernel
private theorem grade_62 : grade 62 = 56589 := by decide +kernel
private theorem grade_63 : grade 63 = 55757 := by decide +kernel
private theorem grade_64 : grade 64 = 54925 := by decide +kernel
private theorem grade_65 : grade 65 = 54093 := by decide +kernel
private theorem grade_66 : grade 66 = 53261 := by decide +kernel
private theorem grade_67 : grade 67 = 52429 := by decide +kernel
private theorem grade_68 : grade 68 = 51597 := by decide +kernel
private theorem grade_69 : grade 69 = 50765 := by decide +kernel
private theorem grade_70 : grade 70 = 49933 := by decide +kernel
private theorem grade_71 : grade 71 = 49101 := by decide +kernel
private theorem grade_72 : grade 72 = 48269 := by decide +kernel
private theorem grade_73 : grade 73 = 47437 := by decide +kernel
private theorem grade_74 : grade 74 = 46605 := by decide +kernel
private theorem grade_75 : grade 75 = 45774 := by decide +kernel
private theorem grade_76 : grade 76 = 44944 := by decide +kernel
private theorem grade_77 : grade 77 = 44116 := by decide +kernel
private theorem grade_78 : grade 78 = 43290 := by decide +kernel
private theorem grade_79 : grade 79 = 42467 := by decide +kernel
private theorem grade_80 : grade 80 = 41647 := by decide +kernel
private theorem grade_81 : grade 81 = 40831 := by decide +kernel
private theorem grade_82 : grade 82 = 40019 := by decide +kernel
private theorem grade_83 : grade 83 = 39207 := by decide +kernel
private theorem grade_84 : grade 84 = 38400 := by decide +kernel
private theorem grade_85 : grade 85 = 37598 := by decide +kernel
private theorem grade_86 : grade 86 = 36802 := by decide +kernel
private theorem grade_87 : grade 87 = 36012 := by decide +kernel
private theorem grade_88 : grade 88 = 35228 := by decide +kernel
private theorem grade_89 : grade 89 = 34445 := by decide +kernel
private theorem grade_90 : grade 90 = 33669 := by decide +kernel
private theorem grade_91 : grade 91 = 32901 := by decide +kernel
private theorem grade_92 : grade 92 = 32141 := by decide +kernel
private theorem grade_93 : grade 93 = 31385 := by decide +kernel
private theorem grade_94 : grade 94 = 30634 := by decide +kernel
private theorem grade_95 : grade 95 = 29892 := by decide +kernel
private theorem grade_96 : grade 96 = 29160 := by decide +kernel
private theorem grade_97 : grade 97 = 28431 := by decide +kernel
private theorem grade_98 : grade 98 = 27709 := by decide +kernel
private theorem grade_99 : grade 99 = 26998 := by decide +kernel
private theorem grade_100 : grade 100 = 26296 := by decide +kernel
private theorem grade_101 : grade 101 = 25596 := by decide +kernel
private theorem grade_102 : grade 102 = 24908 := by decide +kernel
private theorem grade_103 : grade 103 = 24232 := by decide +kernel
private theorem grade_104 : grade 104 = 23556 := by decide +kernel
private theorem grade_105 : grade 105 = 22893 := by decide +kernel
private theorem grade_106 : grade 106 = 22243 := by decide +kernel
private theorem grade_107 : grade 107 = 21593 := by decide +kernel
private theorem grade_108 : grade 108 = 20957 := by decide +kernel
private theorem grade_109 : grade 109 = 20332 := by decide +kernel
private theorem grade_110 : grade 110 = 19710 := by decide +kernel
private theorem grade_111 : grade 111 = 19103 := by decide +kernel
private theorem grade_112 : grade 112 = 18503 := by decide +kernel
private theorem grade_113 : grade 113 = 17911 := by decide +kernel
private theorem grade_114 : grade 114 = 17335 := by decide +kernel
private theorem grade_115 : grade 115 = 16759 := by decide +kernel
private theorem grade_116 : grade 116 = 16199 := by decide +kernel
private theorem grade_117 : grade 117 = 15647 := by decide +kernel
private theorem grade_118 : grade 118 = 15104 := by decide +kernel
private theorem grade_119 : grade 119 = 14575 := by decide +kernel
private theorem grade_120 : grade 120 = 14049 := by decide +kernel
private theorem grade_121 : grade 121 = 13541 := by decide +kernel
private theorem grade_122 : grade 122 = 13035 := by decide +kernel
private theorem grade_123 : grade 123 = 12545 := by decide +kernel
private theorem grade_124 : grade 124 = 12061 := by decide +kernel
private theorem grade_125 : grade 125 = 11590 := by decide +kernel
private theorem grade_126 : grade 126 = 11128 := by decide +kernel
private theorem grade_127 : grade 127 = 10676 := by decide +kernel
private theorem grade_128 : grade 128 = 10235 := by decide +kernel
private theorem grade_129 : grade 129 = 9803 := by decide +kernel
private theorem grade_130 : grade 130 = 9383 := by decide +kernel
private theorem grade_131 : grade 131 = 8971 := by decide +kernel
private theorem grade_132 : grade 132 = 8571 := by decide +kernel
private theorem grade_133 : grade 133 = 8180 := by decide +kernel
private theorem grade_134 : grade 134 = 7800 := by decide +kernel
private theorem grade_135 : grade 135 = 7430 := by decide +kernel
private theorem grade_136 : grade 136 = 7069 := by decide +kernel
private theorem grade_137 : grade 137 = 6721 := by decide +kernel
private theorem grade_138 : grade 138 = 6379 := by decide +kernel
private theorem grade_139 : grade 139 = 6053 := by decide +kernel
private theorem grade_140 : grade 140 = 5729 := by decide +kernel
private theorem grade_141 : grade 141 = 5423 := by decide +kernel
private theorem grade_142 : grade 142 = 5120 := by decide +kernel
private theorem grade_143 : grade 143 = 4831 := by decide +kernel
private theorem grade_144 : grade 144 = 4551 := by decide +kernel
private theorem grade_145 : grade 145 = 4279 := by decide +kernel
private theorem grade_146 : grade 146 = 4023 := by decide +kernel
private theorem grade_147 : grade 147 = 3767 := by decide +kernel
private theorem grade_148 : grade 148 = 3527 := by decide +kernel
private theorem grade_149 : grade 149 = 3295 := by decide +kernel
private theorem grade_150 : grade 150 = 3070 := by decide +kernel
private theorem grade_151 : grade 151 = 2860 := by decide +kernel
private theorem grade_152 : grade 152 = 2653 := by decide +kernel
private theorem grade_153 : grade 153 = 2457 := by decide +kernel
private theorem grade_154 : grade 154 = 2275 := by decide +kernel
private theorem grade_155 : grade 155 = 2093 := by decide +kernel
private theorem grade_156 : grade 156 = 1924 := by decide +kernel
private theorem grade_157 : grade 157 = 1768 := by decide +kernel
private theorem grade_158 : grade 158 = 1612 := by decide +kernel
private theorem grade_159 : grade 159 = 1468 := by decide +kernel
private theorem grade_160 : grade 160 = 1336 := by decide +kernel
private theorem grade_161 : grade 161 = 1206 := by decide +kernel
private theorem grade_162 : grade 162 = 1085 := by decide +kernel
private theorem grade_163 : grade 163 = 975 := by decide +kernel
private theorem grade_164 : grade 164 = 871 := by decide +kernel
private theorem grade_165 : grade 165 = 771 := by decide +kernel
private theorem grade_166 : grade 166 = 681 := by decide +kernel
private theorem grade_167 : grade 167 = 600 := by decide +kernel
private theorem grade_168 : grade 168 = 522 := by decide +kernel
private theorem grade_169 : grade 169 = 450 := by decide +kernel
private theorem grade_170 : grade 170 = 386 := by decide +kernel
private theorem grade_171 : grade 171 = 330 := by decide +kernel
private theorem grade_172 : grade 172 = 278 := by decide +kernel
private theorem grade_173 : grade 173 = 229 := by decide +kernel
private theorem grade_174 : grade 174 = 187 := by decide +kernel
private theorem grade_175 : grade 175 = 151 := by decide +kernel
private theorem grade_176 : grade 176 = 121 := by decide +kernel
private theorem grade_177 : grade 177 = 95 := by decide +kernel

private theorem grade_table (q : Fin 178) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 178 ≤ 4728014 := by
  change (∑ q ∈ range 178, ∑ u ∈ range (186 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 56)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 178, ∑ u ∈ range (186 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 178, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 178, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 4728014 := by decide +kernel
end Koala7000.ScalarCore
