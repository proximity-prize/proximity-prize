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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (168 - q)

private def gradeTable (q : Fin 162) : ℕ :=
  match q.val with
  | 0 => 118
  | 1 => 351
  | 2 => 696
  | 3 => 1150
  | 4 => 1710
  | 5 => 2373
  | 6 => 3136
  | 7 => 3996
  | 8 => 4950
  | 9 => 5995
  | 10 => 7128
  | 11 => 8346
  | 12 => 9646
  | 13 => 11025
  | 14 => 12480
  | 15 => 14008
  | 16 => 15606
  | 17 => 17271
  | 18 => 19000
  | 19 => 20790
  | 20 => 22638
  | 21 => 24541
  | 22 => 26496
  | 23 => 28405
  | 24 => 30268
  | 25 => 32086
  | 26 => 33858
  | 27 => 35585
  | 28 => 37267
  | 29 => 38813
  | 30 => 40226
  | 31 => 41510
  | 32 => 42668
  | 33 => 43703
  | 34 => 44617
  | 35 => 45414
  | 36 => 46097
  | 37 => 46669
  | 38 => 47133
  | 39 => 47492
  | 40 => 47749
  | 41 => 47907
  | 42 => 47969
  | 43 => 47938
  | 44 => 47817
  | 45 => 47609
  | 46 => 47317
  | 47 => 46944
  | 48 => 46493
  | 49 => 45967
  | 50 => 45369
  | 51 => 44702
  | 52 => 44035
  | 53 => 43368
  | 54 => 42701
  | 55 => 42034
  | 56 => 41367
  | 57 => 40700
  | 58 => 40033
  | 59 => 39366
  | 60 => 38699
  | 61 => 38032
  | 62 => 37365
  | 63 => 36698
  | 64 => 36031
  | 65 => 35364
  | 66 => 34697
  | 67 => 34030
  | 68 => 33363
  | 69 => 32697
  | 70 => 32032
  | 71 => 31369
  | 72 => 30708
  | 73 => 30050
  | 74 => 29395
  | 75 => 28744
  | 76 => 28094
  | 77 => 27447
  | 78 => 26805
  | 79 => 26168
  | 80 => 25537
  | 81 => 24912
  | 82 => 24287
  | 83 => 23669
  | 84 => 23058
  | 85 => 22455
  | 86 => 21855
  | 87 => 21260
  | 88 => 20674
  | 89 => 20097
  | 90 => 19521
  | 91 => 18954
  | 92 => 18397
  | 93 => 17845
  | 94 => 17299
  | 95 => 16764
  | 96 => 16235
  | 97 => 15712
  | 98 => 15201
  | 99 => 14695
  | 100 => 14197
  | 101 => 13712
  | 102 => 13228
  | 103 => 12757
  | 104 => 12295
  | 105 => 11838
  | 106 => 11396
  | 107 => 10955
  | 108 => 10528
  | 109 => 10108
  | 110 => 9697
  | 111 => 9297
  | 112 => 8902
  | 113 => 8522
  | 114 => 8144
  | 115 => 7783
  | 116 => 7422
  | 117 => 7079
  | 118 => 6737
  | 119 => 6412
  | 120 => 6088
  | 121 => 5782
  | 122 => 5476
  | 123 => 5187
  | 124 => 4900
  | 125 => 4628
  | 126 => 4361
  | 127 => 4105
  | 128 => 3858
  | 129 => 3618
  | 130 => 3392
  | 131 => 3167
  | 132 => 2957
  | 133 => 2752
  | 134 => 2556
  | 135 => 2373
  | 136 => 2191
  | 137 => 2022
  | 138 => 1861
  | 139 => 1705
  | 140 => 1561
  | 141 => 1423
  | 142 => 1291
  | 143 => 1170
  | 144 => 1055
  | 145 => 945
  | 146 => 845
  | 147 => 753
  | 148 => 663
  | 149 => 582
  | 150 => 510
  | 151 => 441
  | 152 => 377
  | 153 => 321
  | 154 => 272
  | 155 => 226
  | 156 => 184
  | 157 => 148
  | 158 => 118
  | 159 => 93
  | 160 => 70
  | 161 => 50
  | _ => 0

private theorem grade_0 : grade 0 = 118 := by decide +kernel
private theorem grade_1 : grade 1 = 351 := by decide +kernel
private theorem grade_2 : grade 2 = 696 := by decide +kernel
private theorem grade_3 : grade 3 = 1150 := by decide +kernel
private theorem grade_4 : grade 4 = 1710 := by decide +kernel
private theorem grade_5 : grade 5 = 2373 := by decide +kernel
private theorem grade_6 : grade 6 = 3136 := by decide +kernel
private theorem grade_7 : grade 7 = 3996 := by decide +kernel
private theorem grade_8 : grade 8 = 4950 := by decide +kernel
private theorem grade_9 : grade 9 = 5995 := by decide +kernel
private theorem grade_10 : grade 10 = 7128 := by decide +kernel
private theorem grade_11 : grade 11 = 8346 := by decide +kernel
private theorem grade_12 : grade 12 = 9646 := by decide +kernel
private theorem grade_13 : grade 13 = 11025 := by decide +kernel
private theorem grade_14 : grade 14 = 12480 := by decide +kernel
private theorem grade_15 : grade 15 = 14008 := by decide +kernel
private theorem grade_16 : grade 16 = 15606 := by decide +kernel
private theorem grade_17 : grade 17 = 17271 := by decide +kernel
private theorem grade_18 : grade 18 = 19000 := by decide +kernel
private theorem grade_19 : grade 19 = 20790 := by decide +kernel
private theorem grade_20 : grade 20 = 22638 := by decide +kernel
private theorem grade_21 : grade 21 = 24541 := by decide +kernel
private theorem grade_22 : grade 22 = 26496 := by decide +kernel
private theorem grade_23 : grade 23 = 28405 := by decide +kernel
private theorem grade_24 : grade 24 = 30268 := by decide +kernel
private theorem grade_25 : grade 25 = 32086 := by decide +kernel
private theorem grade_26 : grade 26 = 33858 := by decide +kernel
private theorem grade_27 : grade 27 = 35585 := by decide +kernel
private theorem grade_28 : grade 28 = 37267 := by decide +kernel
private theorem grade_29 : grade 29 = 38813 := by decide +kernel
private theorem grade_30 : grade 30 = 40226 := by decide +kernel
private theorem grade_31 : grade 31 = 41510 := by decide +kernel
private theorem grade_32 : grade 32 = 42668 := by decide +kernel
private theorem grade_33 : grade 33 = 43703 := by decide +kernel
private theorem grade_34 : grade 34 = 44617 := by decide +kernel
private theorem grade_35 : grade 35 = 45414 := by decide +kernel
private theorem grade_36 : grade 36 = 46097 := by decide +kernel
private theorem grade_37 : grade 37 = 46669 := by decide +kernel
private theorem grade_38 : grade 38 = 47133 := by decide +kernel
private theorem grade_39 : grade 39 = 47492 := by decide +kernel
private theorem grade_40 : grade 40 = 47749 := by decide +kernel
private theorem grade_41 : grade 41 = 47907 := by decide +kernel
private theorem grade_42 : grade 42 = 47969 := by decide +kernel
private theorem grade_43 : grade 43 = 47938 := by decide +kernel
private theorem grade_44 : grade 44 = 47817 := by decide +kernel
private theorem grade_45 : grade 45 = 47609 := by decide +kernel
private theorem grade_46 : grade 46 = 47317 := by decide +kernel
private theorem grade_47 : grade 47 = 46944 := by decide +kernel
private theorem grade_48 : grade 48 = 46493 := by decide +kernel
private theorem grade_49 : grade 49 = 45967 := by decide +kernel
private theorem grade_50 : grade 50 = 45369 := by decide +kernel
private theorem grade_51 : grade 51 = 44702 := by decide +kernel
private theorem grade_52 : grade 52 = 44035 := by decide +kernel
private theorem grade_53 : grade 53 = 43368 := by decide +kernel
private theorem grade_54 : grade 54 = 42701 := by decide +kernel
private theorem grade_55 : grade 55 = 42034 := by decide +kernel
private theorem grade_56 : grade 56 = 41367 := by decide +kernel
private theorem grade_57 : grade 57 = 40700 := by decide +kernel
private theorem grade_58 : grade 58 = 40033 := by decide +kernel
private theorem grade_59 : grade 59 = 39366 := by decide +kernel
private theorem grade_60 : grade 60 = 38699 := by decide +kernel
private theorem grade_61 : grade 61 = 38032 := by decide +kernel
private theorem grade_62 : grade 62 = 37365 := by decide +kernel
private theorem grade_63 : grade 63 = 36698 := by decide +kernel
private theorem grade_64 : grade 64 = 36031 := by decide +kernel
private theorem grade_65 : grade 65 = 35364 := by decide +kernel
private theorem grade_66 : grade 66 = 34697 := by decide +kernel
private theorem grade_67 : grade 67 = 34030 := by decide +kernel
private theorem grade_68 : grade 68 = 33363 := by decide +kernel
private theorem grade_69 : grade 69 = 32697 := by decide +kernel
private theorem grade_70 : grade 70 = 32032 := by decide +kernel
private theorem grade_71 : grade 71 = 31369 := by decide +kernel
private theorem grade_72 : grade 72 = 30708 := by decide +kernel
private theorem grade_73 : grade 73 = 30050 := by decide +kernel
private theorem grade_74 : grade 74 = 29395 := by decide +kernel
private theorem grade_75 : grade 75 = 28744 := by decide +kernel
private theorem grade_76 : grade 76 = 28094 := by decide +kernel
private theorem grade_77 : grade 77 = 27447 := by decide +kernel
private theorem grade_78 : grade 78 = 26805 := by decide +kernel
private theorem grade_79 : grade 79 = 26168 := by decide +kernel
private theorem grade_80 : grade 80 = 25537 := by decide +kernel
private theorem grade_81 : grade 81 = 24912 := by decide +kernel
private theorem grade_82 : grade 82 = 24287 := by decide +kernel
private theorem grade_83 : grade 83 = 23669 := by decide +kernel
private theorem grade_84 : grade 84 = 23058 := by decide +kernel
private theorem grade_85 : grade 85 = 22455 := by decide +kernel
private theorem grade_86 : grade 86 = 21855 := by decide +kernel
private theorem grade_87 : grade 87 = 21260 := by decide +kernel
private theorem grade_88 : grade 88 = 20674 := by decide +kernel
private theorem grade_89 : grade 89 = 20097 := by decide +kernel
private theorem grade_90 : grade 90 = 19521 := by decide +kernel
private theorem grade_91 : grade 91 = 18954 := by decide +kernel
private theorem grade_92 : grade 92 = 18397 := by decide +kernel
private theorem grade_93 : grade 93 = 17845 := by decide +kernel
private theorem grade_94 : grade 94 = 17299 := by decide +kernel
private theorem grade_95 : grade 95 = 16764 := by decide +kernel
private theorem grade_96 : grade 96 = 16235 := by decide +kernel
private theorem grade_97 : grade 97 = 15712 := by decide +kernel
private theorem grade_98 : grade 98 = 15201 := by decide +kernel
private theorem grade_99 : grade 99 = 14695 := by decide +kernel
private theorem grade_100 : grade 100 = 14197 := by decide +kernel
private theorem grade_101 : grade 101 = 13712 := by decide +kernel
private theorem grade_102 : grade 102 = 13228 := by decide +kernel
private theorem grade_103 : grade 103 = 12757 := by decide +kernel
private theorem grade_104 : grade 104 = 12295 := by decide +kernel
private theorem grade_105 : grade 105 = 11838 := by decide +kernel
private theorem grade_106 : grade 106 = 11396 := by decide +kernel
private theorem grade_107 : grade 107 = 10955 := by decide +kernel
private theorem grade_108 : grade 108 = 10528 := by decide +kernel
private theorem grade_109 : grade 109 = 10108 := by decide +kernel
private theorem grade_110 : grade 110 = 9697 := by decide +kernel
private theorem grade_111 : grade 111 = 9297 := by decide +kernel
private theorem grade_112 : grade 112 = 8902 := by decide +kernel
private theorem grade_113 : grade 113 = 8522 := by decide +kernel
private theorem grade_114 : grade 114 = 8144 := by decide +kernel
private theorem grade_115 : grade 115 = 7783 := by decide +kernel
private theorem grade_116 : grade 116 = 7422 := by decide +kernel
private theorem grade_117 : grade 117 = 7079 := by decide +kernel
private theorem grade_118 : grade 118 = 6737 := by decide +kernel
private theorem grade_119 : grade 119 = 6412 := by decide +kernel
private theorem grade_120 : grade 120 = 6088 := by decide +kernel
private theorem grade_121 : grade 121 = 5782 := by decide +kernel
private theorem grade_122 : grade 122 = 5476 := by decide +kernel
private theorem grade_123 : grade 123 = 5187 := by decide +kernel
private theorem grade_124 : grade 124 = 4900 := by decide +kernel
private theorem grade_125 : grade 125 = 4628 := by decide +kernel
private theorem grade_126 : grade 126 = 4361 := by decide +kernel
private theorem grade_127 : grade 127 = 4105 := by decide +kernel
private theorem grade_128 : grade 128 = 3858 := by decide +kernel
private theorem grade_129 : grade 129 = 3618 := by decide +kernel
private theorem grade_130 : grade 130 = 3392 := by decide +kernel
private theorem grade_131 : grade 131 = 3167 := by decide +kernel
private theorem grade_132 : grade 132 = 2957 := by decide +kernel
private theorem grade_133 : grade 133 = 2752 := by decide +kernel
private theorem grade_134 : grade 134 = 2556 := by decide +kernel
private theorem grade_135 : grade 135 = 2373 := by decide +kernel
private theorem grade_136 : grade 136 = 2191 := by decide +kernel
private theorem grade_137 : grade 137 = 2022 := by decide +kernel
private theorem grade_138 : grade 138 = 1861 := by decide +kernel
private theorem grade_139 : grade 139 = 1705 := by decide +kernel
private theorem grade_140 : grade 140 = 1561 := by decide +kernel
private theorem grade_141 : grade 141 = 1423 := by decide +kernel
private theorem grade_142 : grade 142 = 1291 := by decide +kernel
private theorem grade_143 : grade 143 = 1170 := by decide +kernel
private theorem grade_144 : grade 144 = 1055 := by decide +kernel
private theorem grade_145 : grade 145 = 945 := by decide +kernel
private theorem grade_146 : grade 146 = 845 := by decide +kernel
private theorem grade_147 : grade 147 = 753 := by decide +kernel
private theorem grade_148 : grade 148 = 663 := by decide +kernel
private theorem grade_149 : grade 149 = 582 := by decide +kernel
private theorem grade_150 : grade 150 = 510 := by decide +kernel
private theorem grade_151 : grade 151 = 441 := by decide +kernel
private theorem grade_152 : grade 152 = 377 := by decide +kernel
private theorem grade_153 : grade 153 = 321 := by decide +kernel
private theorem grade_154 : grade 154 = 272 := by decide +kernel
private theorem grade_155 : grade 155 = 226 := by decide +kernel
private theorem grade_156 : grade 156 = 184 := by decide +kernel
private theorem grade_157 : grade 157 = 148 := by decide +kernel
private theorem grade_158 : grade 158 = 118 := by decide +kernel

private theorem grade_159 : grade 159 = 93 := by decide +kernel

private theorem grade_160 : grade 160 = 70 := by decide +kernel

private theorem grade_161 : grade 161 = 50 := by decide +kernel

private theorem grade_table (q : Fin 162) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 162 ≤ 3145947 := by
  change (∑ q ∈ range 162, ∑ u ∈ range (168 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 50)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 162, ∑ u ∈ range (168 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 162, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 162, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 3145947 := by decide +kernel
end Koala7000.ScalarCore
