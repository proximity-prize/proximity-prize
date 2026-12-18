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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (191 - q)

private def gradeTable : Fin 184 → ℕ
  | 0 => 134
  | 1 => 399
  | 2 => 792
  | 3 => 1310
  | 4 => 1950
  | 5 => 2709
  | 6 => 3584
  | 7 => 4572
  | 8 => 5670
  | 9 => 6875
  | 10 => 8184
  | 11 => 9594
  | 12 => 11102
  | 13 => 12705
  | 14 => 14400
  | 15 => 16184
  | 16 => 18054
  | 17 => 20007
  | 18 => 22040
  | 19 => 24150
  | 20 => 26334
  | 21 => 28589
  | 22 => 30912
  | 23 => 33300
  | 24 => 35750
  | 25 => 38259
  | 26 => 40716
  | 27 => 43121
  | 28 => 45475
  | 29 => 47777
  | 30 => 50028
  | 31 => 52228
  | 32 => 54377
  | 33 => 56372
  | 34 => 58216
  | 35 => 59912
  | 36 => 61464
  | 37 => 62875
  | 38 => 64148
  | 39 => 65286
  | 40 => 66292
  | 41 => 67168
  | 42 => 67918
  | 43 => 68545
  | 44 => 69052
  | 45 => 69442
  | 46 => 69718
  | 47 => 69883
  | 48 => 69940
  | 49 => 69892
  | 50 => 69742
  | 51 => 69493
  | 52 => 69148
  | 53 => 68710
  | 54 => 68182
  | 55 => 67567
  | 56 => 66868
  | 57 => 66088
  | 58 => 65230
  | 59 => 64372
  | 60 => 63514
  | 61 => 62656
  | 62 => 61798
  | 63 => 60940
  | 64 => 60082
  | 65 => 59224
  | 66 => 58366
  | 67 => 57508
  | 68 => 56650
  | 69 => 55792
  | 70 => 54934
  | 71 => 54076
  | 72 => 53218
  | 73 => 52360
  | 74 => 51502
  | 75 => 50644
  | 76 => 49786
  | 77 => 48928
  | 78 => 48071
  | 79 => 47215
  | 80 => 46361
  | 81 => 45509
  | 82 => 44660
  | 83 => 43814
  | 84 => 42972
  | 85 => 42131
  | 86 => 41293
  | 87 => 40460
  | 88 => 39632
  | 89 => 38810
  | 90 => 37994
  | 91 => 37182
  | 92 => 36373
  | 93 => 35571
  | 94 => 34777
  | 95 => 33991
  | 96 => 33207
  | 97 => 32430
  | 98 => 31662
  | 99 => 30904
  | 100 => 30148
  | 101 => 29400
  | 102 => 28663
  | 103 => 27934
  | 104 => 27208
  | 105 => 26494
  | 106 => 25792
  | 107 => 25090
  | 108 => 24401
  | 109 => 23725
  | 110 => 23049
  | 111 => 22387
  | 112 => 21737
  | 113 => 21089
  | 114 => 20456
  | 115 => 19831
  | 116 => 19213
  | 117 => 18611
  | 118 => 18011
  | 119 => 17425
  | 120 => 16849
  | 121 => 16280
  | 122 => 15728
  | 123 => 15176
  | 124 => 14642
  | 125 => 14113
  | 126 => 13597
  | 127 => 13091
  | 128 => 12594
  | 129 => 12110
  | 130 => 11632
  | 131 => 11170
  | 132 => 10712
  | 133 => 10271
  | 134 => 9833
  | 135 => 9413
  | 136 => 8996
  | 137 => 8596
  | 138 => 8200
  | 139 => 7820
  | 140 => 7446
  | 141 => 7085
  | 142 => 6733
  | 143 => 6391
  | 144 => 6062
  | 145 => 5738
  | 146 => 5432
  | 147 => 5126
  | 148 => 4837
  | 149 => 4555
  | 150 => 4283
  | 151 => 4025
  | 152 => 3769
  | 153 => 3529
  | 154 => 3296
  | 155 => 3071
  | 156 => 2861
  | 157 => 2653
  | 158 => 2457
  | 159 => 2275
  | 160 => 2093
  | 161 => 1924
  | 162 => 1768
  | 163 => 1612
  | 164 => 1468
  | 165 => 1336
  | 166 => 1206
  | 167 => 1085
  | 168 => 975
  | 169 => 871
  | 170 => 771
  | 171 => 681
  | 172 => 600
  | 173 => 522
  | 174 => 450
  | 175 => 386
  | 176 => 330
  | 177 => 278
  | 178 => 229
  | 179 => 187
  | 180 => 151
  | 181 => 121
  | 182 => 95
  | 183 => 70
  | _ => 0

private theorem grade_0 : grade 0 = 134 := by decide +kernel
private theorem grade_1 : grade 1 = 399 := by decide +kernel
private theorem grade_2 : grade 2 = 792 := by decide +kernel
private theorem grade_3 : grade 3 = 1310 := by decide +kernel
private theorem grade_4 : grade 4 = 1950 := by decide +kernel
private theorem grade_5 : grade 5 = 2709 := by decide +kernel
private theorem grade_6 : grade 6 = 3584 := by decide +kernel
private theorem grade_7 : grade 7 = 4572 := by decide +kernel
private theorem grade_8 : grade 8 = 5670 := by decide +kernel
private theorem grade_9 : grade 9 = 6875 := by decide +kernel
private theorem grade_10 : grade 10 = 8184 := by decide +kernel
private theorem grade_11 : grade 11 = 9594 := by decide +kernel
private theorem grade_12 : grade 12 = 11102 := by decide +kernel
private theorem grade_13 : grade 13 = 12705 := by decide +kernel
private theorem grade_14 : grade 14 = 14400 := by decide +kernel
private theorem grade_15 : grade 15 = 16184 := by decide +kernel
private theorem grade_16 : grade 16 = 18054 := by decide +kernel
private theorem grade_17 : grade 17 = 20007 := by decide +kernel
private theorem grade_18 : grade 18 = 22040 := by decide +kernel
private theorem grade_19 : grade 19 = 24150 := by decide +kernel
private theorem grade_20 : grade 20 = 26334 := by decide +kernel
private theorem grade_21 : grade 21 = 28589 := by decide +kernel
private theorem grade_22 : grade 22 = 30912 := by decide +kernel
private theorem grade_23 : grade 23 = 33300 := by decide +kernel
private theorem grade_24 : grade 24 = 35750 := by decide +kernel
private theorem grade_25 : grade 25 = 38259 := by decide +kernel
private theorem grade_26 : grade 26 = 40716 := by decide +kernel
private theorem grade_27 : grade 27 = 43121 := by decide +kernel
private theorem grade_28 : grade 28 = 45475 := by decide +kernel
private theorem grade_29 : grade 29 = 47777 := by decide +kernel
private theorem grade_30 : grade 30 = 50028 := by decide +kernel
private theorem grade_31 : grade 31 = 52228 := by decide +kernel
private theorem grade_32 : grade 32 = 54377 := by decide +kernel
private theorem grade_33 : grade 33 = 56372 := by decide +kernel
private theorem grade_34 : grade 34 = 58216 := by decide +kernel
private theorem grade_35 : grade 35 = 59912 := by decide +kernel
private theorem grade_36 : grade 36 = 61464 := by decide +kernel
private theorem grade_37 : grade 37 = 62875 := by decide +kernel
private theorem grade_38 : grade 38 = 64148 := by decide +kernel
private theorem grade_39 : grade 39 = 65286 := by decide +kernel
private theorem grade_40 : grade 40 = 66292 := by decide +kernel
private theorem grade_41 : grade 41 = 67168 := by decide +kernel
private theorem grade_42 : grade 42 = 67918 := by decide +kernel
private theorem grade_43 : grade 43 = 68545 := by decide +kernel
private theorem grade_44 : grade 44 = 69052 := by decide +kernel
private theorem grade_45 : grade 45 = 69442 := by decide +kernel
private theorem grade_46 : grade 46 = 69718 := by decide +kernel
private theorem grade_47 : grade 47 = 69883 := by decide +kernel
private theorem grade_48 : grade 48 = 69940 := by decide +kernel
private theorem grade_49 : grade 49 = 69892 := by decide +kernel
private theorem grade_50 : grade 50 = 69742 := by decide +kernel
private theorem grade_51 : grade 51 = 69493 := by decide +kernel
private theorem grade_52 : grade 52 = 69148 := by decide +kernel
private theorem grade_53 : grade 53 = 68710 := by decide +kernel
private theorem grade_54 : grade 54 = 68182 := by decide +kernel
private theorem grade_55 : grade 55 = 67567 := by decide +kernel
private theorem grade_56 : grade 56 = 66868 := by decide +kernel
private theorem grade_57 : grade 57 = 66088 := by decide +kernel
private theorem grade_58 : grade 58 = 65230 := by decide +kernel
private theorem grade_59 : grade 59 = 64372 := by decide +kernel
private theorem grade_60 : grade 60 = 63514 := by decide +kernel
private theorem grade_61 : grade 61 = 62656 := by decide +kernel
private theorem grade_62 : grade 62 = 61798 := by decide +kernel
private theorem grade_63 : grade 63 = 60940 := by decide +kernel
private theorem grade_64 : grade 64 = 60082 := by decide +kernel
private theorem grade_65 : grade 65 = 59224 := by decide +kernel
private theorem grade_66 : grade 66 = 58366 := by decide +kernel
private theorem grade_67 : grade 67 = 57508 := by decide +kernel
private theorem grade_68 : grade 68 = 56650 := by decide +kernel
private theorem grade_69 : grade 69 = 55792 := by decide +kernel
private theorem grade_70 : grade 70 = 54934 := by decide +kernel
private theorem grade_71 : grade 71 = 54076 := by decide +kernel
private theorem grade_72 : grade 72 = 53218 := by decide +kernel
private theorem grade_73 : grade 73 = 52360 := by decide +kernel
private theorem grade_74 : grade 74 = 51502 := by decide +kernel
private theorem grade_75 : grade 75 = 50644 := by decide +kernel
private theorem grade_76 : grade 76 = 49786 := by decide +kernel
private theorem grade_77 : grade 77 = 48928 := by decide +kernel
private theorem grade_78 : grade 78 = 48071 := by decide +kernel
private theorem grade_79 : grade 79 = 47215 := by decide +kernel
private theorem grade_80 : grade 80 = 46361 := by decide +kernel
private theorem grade_81 : grade 81 = 45509 := by decide +kernel
private theorem grade_82 : grade 82 = 44660 := by decide +kernel
private theorem grade_83 : grade 83 = 43814 := by decide +kernel
private theorem grade_84 : grade 84 = 42972 := by decide +kernel
private theorem grade_85 : grade 85 = 42131 := by decide +kernel
private theorem grade_86 : grade 86 = 41293 := by decide +kernel
private theorem grade_87 : grade 87 = 40460 := by decide +kernel
private theorem grade_88 : grade 88 = 39632 := by decide +kernel
private theorem grade_89 : grade 89 = 38810 := by decide +kernel
private theorem grade_90 : grade 90 = 37994 := by decide +kernel
private theorem grade_91 : grade 91 = 37182 := by decide +kernel
private theorem grade_92 : grade 92 = 36373 := by decide +kernel
private theorem grade_93 : grade 93 = 35571 := by decide +kernel
private theorem grade_94 : grade 94 = 34777 := by decide +kernel
private theorem grade_95 : grade 95 = 33991 := by decide +kernel
private theorem grade_96 : grade 96 = 33207 := by decide +kernel
private theorem grade_97 : grade 97 = 32430 := by decide +kernel
private theorem grade_98 : grade 98 = 31662 := by decide +kernel
private theorem grade_99 : grade 99 = 30904 := by decide +kernel
private theorem grade_100 : grade 100 = 30148 := by decide +kernel
private theorem grade_101 : grade 101 = 29400 := by decide +kernel
private theorem grade_102 : grade 102 = 28663 := by decide +kernel
private theorem grade_103 : grade 103 = 27934 := by decide +kernel
private theorem grade_104 : grade 104 = 27208 := by decide +kernel
private theorem grade_105 : grade 105 = 26494 := by decide +kernel
private theorem grade_106 : grade 106 = 25792 := by decide +kernel
private theorem grade_107 : grade 107 = 25090 := by decide +kernel
private theorem grade_108 : grade 108 = 24401 := by decide +kernel
private theorem grade_109 : grade 109 = 23725 := by decide +kernel
private theorem grade_110 : grade 110 = 23049 := by decide +kernel
private theorem grade_111 : grade 111 = 22387 := by decide +kernel
private theorem grade_112 : grade 112 = 21737 := by decide +kernel
private theorem grade_113 : grade 113 = 21089 := by decide +kernel
private theorem grade_114 : grade 114 = 20456 := by decide +kernel
private theorem grade_115 : grade 115 = 19831 := by decide +kernel
private theorem grade_116 : grade 116 = 19213 := by decide +kernel
private theorem grade_117 : grade 117 = 18611 := by decide +kernel
private theorem grade_118 : grade 118 = 18011 := by decide +kernel
private theorem grade_119 : grade 119 = 17425 := by decide +kernel
private theorem grade_120 : grade 120 = 16849 := by decide +kernel
private theorem grade_121 : grade 121 = 16280 := by decide +kernel
private theorem grade_122 : grade 122 = 15728 := by decide +kernel
private theorem grade_123 : grade 123 = 15176 := by decide +kernel
private theorem grade_124 : grade 124 = 14642 := by decide +kernel
private theorem grade_125 : grade 125 = 14113 := by decide +kernel
private theorem grade_126 : grade 126 = 13597 := by decide +kernel
private theorem grade_127 : grade 127 = 13091 := by decide +kernel
private theorem grade_128 : grade 128 = 12594 := by decide +kernel
private theorem grade_129 : grade 129 = 12110 := by decide +kernel
private theorem grade_130 : grade 130 = 11632 := by decide +kernel
private theorem grade_131 : grade 131 = 11170 := by decide +kernel
private theorem grade_132 : grade 132 = 10712 := by decide +kernel
private theorem grade_133 : grade 133 = 10271 := by decide +kernel
private theorem grade_134 : grade 134 = 9833 := by decide +kernel
private theorem grade_135 : grade 135 = 9413 := by decide +kernel
private theorem grade_136 : grade 136 = 8996 := by decide +kernel
private theorem grade_137 : grade 137 = 8596 := by decide +kernel
private theorem grade_138 : grade 138 = 8200 := by decide +kernel
private theorem grade_139 : grade 139 = 7820 := by decide +kernel
private theorem grade_140 : grade 140 = 7446 := by decide +kernel
private theorem grade_141 : grade 141 = 7085 := by decide +kernel
private theorem grade_142 : grade 142 = 6733 := by decide +kernel
private theorem grade_143 : grade 143 = 6391 := by decide +kernel
private theorem grade_144 : grade 144 = 6062 := by decide +kernel
private theorem grade_145 : grade 145 = 5738 := by decide +kernel
private theorem grade_146 : grade 146 = 5432 := by decide +kernel
private theorem grade_147 : grade 147 = 5126 := by decide +kernel
private theorem grade_148 : grade 148 = 4837 := by decide +kernel
private theorem grade_149 : grade 149 = 4555 := by decide +kernel
private theorem grade_150 : grade 150 = 4283 := by decide +kernel
private theorem grade_151 : grade 151 = 4025 := by decide +kernel
private theorem grade_152 : grade 152 = 3769 := by decide +kernel
private theorem grade_153 : grade 153 = 3529 := by decide +kernel
private theorem grade_154 : grade 154 = 3296 := by decide +kernel
private theorem grade_155 : grade 155 = 3071 := by decide +kernel
private theorem grade_156 : grade 156 = 2861 := by decide +kernel
private theorem grade_157 : grade 157 = 2653 := by decide +kernel
private theorem grade_158 : grade 158 = 2457 := by decide +kernel
private theorem grade_159 : grade 159 = 2275 := by decide +kernel
private theorem grade_160 : grade 160 = 2093 := by decide +kernel
private theorem grade_161 : grade 161 = 1924 := by decide +kernel
private theorem grade_162 : grade 162 = 1768 := by decide +kernel
private theorem grade_163 : grade 163 = 1612 := by decide +kernel
private theorem grade_164 : grade 164 = 1468 := by decide +kernel
private theorem grade_165 : grade 165 = 1336 := by decide +kernel
private theorem grade_166 : grade 166 = 1206 := by decide +kernel
private theorem grade_167 : grade 167 = 1085 := by decide +kernel
private theorem grade_168 : grade 168 = 975 := by decide +kernel
private theorem grade_169 : grade 169 = 871 := by decide +kernel
private theorem grade_170 : grade 170 = 771 := by decide +kernel
private theorem grade_171 : grade 171 = 681 := by decide +kernel
private theorem grade_172 : grade 172 = 600 := by decide +kernel
private theorem grade_173 : grade 173 = 522 := by decide +kernel
private theorem grade_174 : grade 174 = 450 := by decide +kernel
private theorem grade_175 : grade 175 = 386 := by decide +kernel
private theorem grade_176 : grade 176 = 330 := by decide +kernel
private theorem grade_177 : grade 177 = 278 := by decide +kernel
private theorem grade_178 : grade 178 = 229 := by decide +kernel
private theorem grade_179 : grade 179 = 187 := by decide +kernel
private theorem grade_180 : grade 180 = 151 := by decide +kernel
private theorem grade_181 : grade 181 = 121 := by decide +kernel
private theorem grade_182 : grade 182 = 95 := by decide +kernel
private theorem grade_183 : grade 183 = 70 := by decide +kernel

private theorem grade_table (q : Fin 184) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 184 ≤ 5202121 := by
  change (∑ q ∈ range 184, ∑ u ∈ range (191 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 57)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 184, ∑ u ∈ range (191 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 184, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 184, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 5202121 := by decide +kernel
end Koala7000.ScalarCore
