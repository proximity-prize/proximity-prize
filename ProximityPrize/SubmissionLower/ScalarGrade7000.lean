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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (185 - q)

private def gradeTable (q : Fin 178) : ℕ :=
  match q.val with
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
  | 25 => 36750
  | 26 => 39000
  | 27 => 41201
  | 28 => 43352
  | 29 => 45454
  | 30 => 47507
  | 31 => 49511
  | 32 => 51366
  | 33 => 53075
  | 34 => 54641
  | 35 => 56068
  | 36 => 57359
  | 37 => 58517
  | 38 => 59545
  | 39 => 60446
  | 40 => 61222
  | 41 => 61877
  | 42 => 62414
  | 43 => 62836
  | 44 => 63146
  | 45 => 63347
  | 46 => 63442
  | 47 => 63434
  | 48 => 63326
  | 49 => 63121
  | 50 => 62822
  | 51 => 62432
  | 52 => 61954
  | 53 => 61391
  | 54 => 60746
  | 55 => 60022
  | 56 => 59222
  | 57 => 58422
  | 58 => 57622
  | 59 => 56822
  | 60 => 56022
  | 61 => 55222
  | 62 => 54422
  | 63 => 53622
  | 64 => 52822
  | 65 => 52022
  | 66 => 51222
  | 67 => 50422
  | 68 => 49622
  | 69 => 48822
  | 70 => 48022
  | 71 => 47222
  | 72 => 46422
  | 73 => 45622
  | 74 => 44822
  | 75 => 44022
  | 76 => 43223
  | 77 => 42425
  | 78 => 41629
  | 79 => 40835
  | 80 => 40044
  | 81 => 39256
  | 82 => 38472
  | 83 => 37688
  | 84 => 36908
  | 85 => 36133
  | 86 => 35363
  | 87 => 34599
  | 88 => 33841
  | 89 => 33085
  | 90 => 32334
  | 91 => 31590
  | 92 => 30854
  | 93 => 30125
  | 94 => 29397
  | 95 => 28678
  | 96 => 27968
  | 97 => 27266
  | 98 => 26566
  | 99 => 25876
  | 100 => 25197
  | 101 => 24521
  | 102 => 23853
  | 103 => 23197
  | 104 => 22547
  | 105 => 21903
  | 106 => 21272
  | 107 => 20647
  | 108 => 20029
  | 109 => 19425
  | 110 => 18825
  | 111 => 18235
  | 112 => 17659
  | 113 => 17084
  | 114 => 16524
  | 115 => 15972
  | 116 => 15428
  | 117 => 14899
  | 118 => 14371
  | 119 => 13860
  | 120 => 13354
  | 121 => 12860
  | 122 => 12376
  | 123 => 11900
  | 124 => 11438
  | 125 => 10980
  | 126 => 10539
  | 127 => 10100
  | 128 => 9680
  | 129 => 9260
  | 130 => 8860
  | 131 => 8460
  | 132 => 8080
  | 133 => 7700
  | 134 => 7339
  | 135 => 6980
  | 136 => 6638
  | 137 => 6300
  | 138 => 5976
  | 139 => 5660
  | 140 => 5354
  | 141 => 5060
  | 142 => 4771
  | 143 => 4499
  | 144 => 4228
  | 145 => 3972
  | 146 => 3724
  | 147 => 3484
  | 148 => 3259
  | 149 => 3035
  | 150 => 2825
  | 151 => 2625
  | 152 => 2429
  | 153 => 2247
  | 154 => 2072
  | 155 => 1903
  | 156 => 1747
  | 157 => 1597
  | 158 => 1453
  | 159 => 1321
  | 160 => 1196
  | 161 => 1075
  | 162 => 965
  | 163 => 865
  | 164 => 765
  | 165 => 675
  | 166 => 594
  | 167 => 519
  | 168 => 447
  | 169 => 383
  | 170 => 327
  | 171 => 277
  | 172 => 228
  | 173 => 186
  | 174 => 150
  | 175 => 120
  | 176 => 95
  | 177 => 70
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
private theorem grade_25 : grade 25 = 36750 := by decide +kernel
private theorem grade_26 : grade 26 = 39000 := by decide +kernel
private theorem grade_27 : grade 27 = 41201 := by decide +kernel
private theorem grade_28 : grade 28 = 43352 := by decide +kernel
private theorem grade_29 : grade 29 = 45454 := by decide +kernel
private theorem grade_30 : grade 30 = 47507 := by decide +kernel
private theorem grade_31 : grade 31 = 49511 := by decide +kernel
private theorem grade_32 : grade 32 = 51366 := by decide +kernel
private theorem grade_33 : grade 33 = 53075 := by decide +kernel
private theorem grade_34 : grade 34 = 54641 := by decide +kernel
private theorem grade_35 : grade 35 = 56068 := by decide +kernel
private theorem grade_36 : grade 36 = 57359 := by decide +kernel
private theorem grade_37 : grade 37 = 58517 := by decide +kernel
private theorem grade_38 : grade 38 = 59545 := by decide +kernel
private theorem grade_39 : grade 39 = 60446 := by decide +kernel
private theorem grade_40 : grade 40 = 61222 := by decide +kernel
private theorem grade_41 : grade 41 = 61877 := by decide +kernel
private theorem grade_42 : grade 42 = 62414 := by decide +kernel
private theorem grade_43 : grade 43 = 62836 := by decide +kernel
private theorem grade_44 : grade 44 = 63146 := by decide +kernel
private theorem grade_45 : grade 45 = 63347 := by decide +kernel
private theorem grade_46 : grade 46 = 63442 := by decide +kernel
private theorem grade_47 : grade 47 = 63434 := by decide +kernel
private theorem grade_48 : grade 48 = 63326 := by decide +kernel
private theorem grade_49 : grade 49 = 63121 := by decide +kernel
private theorem grade_50 : grade 50 = 62822 := by decide +kernel
private theorem grade_51 : grade 51 = 62432 := by decide +kernel
private theorem grade_52 : grade 52 = 61954 := by decide +kernel
private theorem grade_53 : grade 53 = 61391 := by decide +kernel
private theorem grade_54 : grade 54 = 60746 := by decide +kernel
private theorem grade_55 : grade 55 = 60022 := by decide +kernel
private theorem grade_56 : grade 56 = 59222 := by decide +kernel
private theorem grade_57 : grade 57 = 58422 := by decide +kernel
private theorem grade_58 : grade 58 = 57622 := by decide +kernel
private theorem grade_59 : grade 59 = 56822 := by decide +kernel
private theorem grade_60 : grade 60 = 56022 := by decide +kernel
private theorem grade_61 : grade 61 = 55222 := by decide +kernel
private theorem grade_62 : grade 62 = 54422 := by decide +kernel
private theorem grade_63 : grade 63 = 53622 := by decide +kernel
private theorem grade_64 : grade 64 = 52822 := by decide +kernel
private theorem grade_65 : grade 65 = 52022 := by decide +kernel
private theorem grade_66 : grade 66 = 51222 := by decide +kernel
private theorem grade_67 : grade 67 = 50422 := by decide +kernel
private theorem grade_68 : grade 68 = 49622 := by decide +kernel
private theorem grade_69 : grade 69 = 48822 := by decide +kernel
private theorem grade_70 : grade 70 = 48022 := by decide +kernel
private theorem grade_71 : grade 71 = 47222 := by decide +kernel
private theorem grade_72 : grade 72 = 46422 := by decide +kernel
private theorem grade_73 : grade 73 = 45622 := by decide +kernel
private theorem grade_74 : grade 74 = 44822 := by decide +kernel
private theorem grade_75 : grade 75 = 44022 := by decide +kernel
private theorem grade_76 : grade 76 = 43223 := by decide +kernel
private theorem grade_77 : grade 77 = 42425 := by decide +kernel
private theorem grade_78 : grade 78 = 41629 := by decide +kernel
private theorem grade_79 : grade 79 = 40835 := by decide +kernel
private theorem grade_80 : grade 80 = 40044 := by decide +kernel
private theorem grade_81 : grade 81 = 39256 := by decide +kernel
private theorem grade_82 : grade 82 = 38472 := by decide +kernel
private theorem grade_83 : grade 83 = 37688 := by decide +kernel
private theorem grade_84 : grade 84 = 36908 := by decide +kernel
private theorem grade_85 : grade 85 = 36133 := by decide +kernel
private theorem grade_86 : grade 86 = 35363 := by decide +kernel
private theorem grade_87 : grade 87 = 34599 := by decide +kernel
private theorem grade_88 : grade 88 = 33841 := by decide +kernel
private theorem grade_89 : grade 89 = 33085 := by decide +kernel
private theorem grade_90 : grade 90 = 32334 := by decide +kernel
private theorem grade_91 : grade 91 = 31590 := by decide +kernel
private theorem grade_92 : grade 92 = 30854 := by decide +kernel
private theorem grade_93 : grade 93 = 30125 := by decide +kernel
private theorem grade_94 : grade 94 = 29397 := by decide +kernel
private theorem grade_95 : grade 95 = 28678 := by decide +kernel
private theorem grade_96 : grade 96 = 27968 := by decide +kernel
private theorem grade_97 : grade 97 = 27266 := by decide +kernel
private theorem grade_98 : grade 98 = 26566 := by decide +kernel
private theorem grade_99 : grade 99 = 25876 := by decide +kernel
private theorem grade_100 : grade 100 = 25197 := by decide +kernel
private theorem grade_101 : grade 101 = 24521 := by decide +kernel
private theorem grade_102 : grade 102 = 23853 := by decide +kernel
private theorem grade_103 : grade 103 = 23197 := by decide +kernel
private theorem grade_104 : grade 104 = 22547 := by decide +kernel
private theorem grade_105 : grade 105 = 21903 := by decide +kernel
private theorem grade_106 : grade 106 = 21272 := by decide +kernel
private theorem grade_107 : grade 107 = 20647 := by decide +kernel
private theorem grade_108 : grade 108 = 20029 := by decide +kernel
private theorem grade_109 : grade 109 = 19425 := by decide +kernel
private theorem grade_110 : grade 110 = 18825 := by decide +kernel
private theorem grade_111 : grade 111 = 18235 := by decide +kernel
private theorem grade_112 : grade 112 = 17659 := by decide +kernel
private theorem grade_113 : grade 113 = 17084 := by decide +kernel
private theorem grade_114 : grade 114 = 16524 := by decide +kernel
private theorem grade_115 : grade 115 = 15972 := by decide +kernel
private theorem grade_116 : grade 116 = 15428 := by decide +kernel
private theorem grade_117 : grade 117 = 14899 := by decide +kernel
private theorem grade_118 : grade 118 = 14371 := by decide +kernel
private theorem grade_119 : grade 119 = 13860 := by decide +kernel
private theorem grade_120 : grade 120 = 13354 := by decide +kernel
private theorem grade_121 : grade 121 = 12860 := by decide +kernel
private theorem grade_122 : grade 122 = 12376 := by decide +kernel
private theorem grade_123 : grade 123 = 11900 := by decide +kernel
private theorem grade_124 : grade 124 = 11438 := by decide +kernel
private theorem grade_125 : grade 125 = 10980 := by decide +kernel
private theorem grade_126 : grade 126 = 10539 := by decide +kernel
private theorem grade_127 : grade 127 = 10100 := by decide +kernel
private theorem grade_128 : grade 128 = 9680 := by decide +kernel
private theorem grade_129 : grade 129 = 9260 := by decide +kernel
private theorem grade_130 : grade 130 = 8860 := by decide +kernel
private theorem grade_131 : grade 131 = 8460 := by decide +kernel
private theorem grade_132 : grade 132 = 8080 := by decide +kernel
private theorem grade_133 : grade 133 = 7700 := by decide +kernel
private theorem grade_134 : grade 134 = 7339 := by decide +kernel
private theorem grade_135 : grade 135 = 6980 := by decide +kernel
private theorem grade_136 : grade 136 = 6638 := by decide +kernel
private theorem grade_137 : grade 137 = 6300 := by decide +kernel
private theorem grade_138 : grade 138 = 5976 := by decide +kernel
private theorem grade_139 : grade 139 = 5660 := by decide +kernel
private theorem grade_140 : grade 140 = 5354 := by decide +kernel
private theorem grade_141 : grade 141 = 5060 := by decide +kernel
private theorem grade_142 : grade 142 = 4771 := by decide +kernel
private theorem grade_143 : grade 143 = 4499 := by decide +kernel
private theorem grade_144 : grade 144 = 4228 := by decide +kernel
private theorem grade_145 : grade 145 = 3972 := by decide +kernel
private theorem grade_146 : grade 146 = 3724 := by decide +kernel
private theorem grade_147 : grade 147 = 3484 := by decide +kernel
private theorem grade_148 : grade 148 = 3259 := by decide +kernel
private theorem grade_149 : grade 149 = 3035 := by decide +kernel
private theorem grade_150 : grade 150 = 2825 := by decide +kernel
private theorem grade_151 : grade 151 = 2625 := by decide +kernel
private theorem grade_152 : grade 152 = 2429 := by decide +kernel
private theorem grade_153 : grade 153 = 2247 := by decide +kernel
private theorem grade_154 : grade 154 = 2072 := by decide +kernel
private theorem grade_155 : grade 155 = 1903 := by decide +kernel
private theorem grade_156 : grade 156 = 1747 := by decide +kernel
private theorem grade_157 : grade 157 = 1597 := by decide +kernel
private theorem grade_158 : grade 158 = 1453 := by decide +kernel
private theorem grade_159 : grade 159 = 1321 := by decide +kernel
private theorem grade_160 : grade 160 = 1196 := by decide +kernel
private theorem grade_161 : grade 161 = 1075 := by decide +kernel
private theorem grade_162 : grade 162 = 965 := by decide +kernel
private theorem grade_163 : grade 163 = 865 := by decide +kernel
private theorem grade_164 : grade 164 = 765 := by decide +kernel
private theorem grade_165 : grade 165 = 675 := by decide +kernel
private theorem grade_166 : grade 166 = 594 := by decide +kernel
private theorem grade_167 : grade 167 = 519 := by decide +kernel
private theorem grade_168 : grade 168 = 447 := by decide +kernel
private theorem grade_169 : grade 169 = 383 := by decide +kernel
private theorem grade_170 : grade 170 = 327 := by decide +kernel
private theorem grade_171 : grade 171 = 277 := by decide +kernel
private theorem grade_172 : grade 172 = 228 := by decide +kernel
private theorem grade_173 : grade 173 = 186 := by decide +kernel
private theorem grade_174 : grade 174 = 150 := by decide +kernel
private theorem grade_175 : grade 175 = 120 := by decide +kernel
private theorem grade_176 : grade 176 = 95 := by decide +kernel
private theorem grade_177 : grade 177 = 70 := by decide +kernel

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

theorem prefix_bound : CJ0.prefixRank source 178 ≤ 4575989 := by
  change (∑ q ∈ range 178, ∑ u ∈ range (185 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 55)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 178, ∑ u ∈ range (185 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 178, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 178, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 4575989 := by decide +kernel
end Koala7000.ScalarCore
