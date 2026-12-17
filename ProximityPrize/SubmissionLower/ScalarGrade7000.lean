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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (165 - q)

private def gradeTable (q : Fin 159) : ℕ :=
  match q.val with
  | 0 => 116
  | 1 => 345
  | 2 => 684
  | 3 => 1130
  | 4 => 1680
  | 5 => 2331
  | 6 => 3080
  | 7 => 3924
  | 8 => 4860
  | 9 => 5885
  | 10 => 6996
  | 11 => 8190
  | 12 => 9464
  | 13 => 10815
  | 14 => 12240
  | 15 => 13736
  | 16 => 15300
  | 17 => 16929
  | 18 => 18620
  | 19 => 20370
  | 20 => 22176
  | 21 => 24035
  | 22 => 25944
  | 23 => 27807
  | 24 => 29624
  | 25 => 31396
  | 26 => 33122
  | 27 => 34803
  | 28 => 36349
  | 29 => 37764
  | 30 => 39051
  | 31 => 40212
  | 32 => 41251
  | 33 => 42171
  | 34 => 42975
  | 35 => 43666
  | 36 => 44247
  | 37 => 44721
  | 38 => 45091
  | 39 => 45360
  | 40 => 45531
  | 41 => 45607
  | 42 => 45591
  | 43 => 45486
  | 44 => 45295
  | 45 => 45021
  | 46 => 44667
  | 47 => 44236
  | 48 => 43731
  | 49 => 43155
  | 50 => 42511
  | 51 => 41867
  | 52 => 41223
  | 53 => 40579
  | 54 => 39935
  | 55 => 39291
  | 56 => 38647
  | 57 => 38003
  | 58 => 37359
  | 59 => 36715
  | 60 => 36071
  | 61 => 35427
  | 62 => 34783
  | 63 => 34139
  | 64 => 33495
  | 65 => 32851
  | 66 => 32207
  | 67 => 31563
  | 68 => 30920
  | 69 => 30278
  | 70 => 29638
  | 71 => 29000
  | 72 => 28365
  | 73 => 27733
  | 74 => 27105
  | 75 => 26480
  | 76 => 25856
  | 77 => 25237
  | 78 => 24623
  | 79 => 24015
  | 80 => 23413
  | 81 => 22813
  | 82 => 22218
  | 83 => 21630
  | 84 => 21050
  | 85 => 20474
  | 86 => 19902
  | 87 => 19339
  | 88 => 18785
  | 89 => 18233
  | 90 => 17689
  | 91 => 17155
  | 92 => 16626
  | 93 => 16103
  | 94 => 15591
  | 95 => 15085
  | 96 => 14585
  | 97 => 14097
  | 98 => 13613
  | 99 => 13138
  | 100 => 12676
  | 101 => 12214
  | 102 => 11766
  | 103 => 11325
  | 104 => 10891
  | 105 => 10471
  | 106 => 10052
  | 107 => 9648
  | 108 => 9248
  | 109 => 8860
  | 110 => 8480
  | 111 => 8108
  | 112 => 7747
  | 113 => 7392
  | 114 => 7050
  | 115 => 6712
  | 116 => 6388
  | 117 => 6068
  | 118 => 5762
  | 119 => 5460
  | 120 => 5171
  | 121 => 4888
  | 122 => 4616
  | 123 => 4352
  | 124 => 4096
  | 125 => 3852
  | 126 => 3612
  | 127 => 3387
  | 128 => 3163
  | 129 => 2953
  | 130 => 2750
  | 131 => 2554
  | 132 => 2372
  | 133 => 2190
  | 134 => 2021
  | 135 => 1861
  | 136 => 1705
  | 137 => 1561
  | 138 => 1423
  | 139 => 1291
  | 140 => 1170
  | 141 => 1055
  | 142 => 945
  | 143 => 845
  | 144 => 753
  | 145 => 663
  | 146 => 582
  | 147 => 510
  | 148 => 441
  | 149 => 377
  | 150 => 321
  | 151 => 272
  | 152 => 226
  | 153 => 184
  | 154 => 148
  | 155 => 118
  | 156 => 93
  | 157 => 70
  | 158 => 50
  | _ => 0

private theorem grade_0 : grade 0 = 116 := by decide +kernel
private theorem grade_1 : grade 1 = 345 := by decide +kernel
private theorem grade_2 : grade 2 = 684 := by decide +kernel
private theorem grade_3 : grade 3 = 1130 := by decide +kernel
private theorem grade_4 : grade 4 = 1680 := by decide +kernel
private theorem grade_5 : grade 5 = 2331 := by decide +kernel
private theorem grade_6 : grade 6 = 3080 := by decide +kernel
private theorem grade_7 : grade 7 = 3924 := by decide +kernel
private theorem grade_8 : grade 8 = 4860 := by decide +kernel
private theorem grade_9 : grade 9 = 5885 := by decide +kernel
private theorem grade_10 : grade 10 = 6996 := by decide +kernel
private theorem grade_11 : grade 11 = 8190 := by decide +kernel
private theorem grade_12 : grade 12 = 9464 := by decide +kernel
private theorem grade_13 : grade 13 = 10815 := by decide +kernel
private theorem grade_14 : grade 14 = 12240 := by decide +kernel
private theorem grade_15 : grade 15 = 13736 := by decide +kernel
private theorem grade_16 : grade 16 = 15300 := by decide +kernel
private theorem grade_17 : grade 17 = 16929 := by decide +kernel
private theorem grade_18 : grade 18 = 18620 := by decide +kernel
private theorem grade_19 : grade 19 = 20370 := by decide +kernel
private theorem grade_20 : grade 20 = 22176 := by decide +kernel
private theorem grade_21 : grade 21 = 24035 := by decide +kernel
private theorem grade_22 : grade 22 = 25944 := by decide +kernel
private theorem grade_23 : grade 23 = 27807 := by decide +kernel
private theorem grade_24 : grade 24 = 29624 := by decide +kernel
private theorem grade_25 : grade 25 = 31396 := by decide +kernel
private theorem grade_26 : grade 26 = 33122 := by decide +kernel
private theorem grade_27 : grade 27 = 34803 := by decide +kernel
private theorem grade_28 : grade 28 = 36349 := by decide +kernel
private theorem grade_29 : grade 29 = 37764 := by decide +kernel
private theorem grade_30 : grade 30 = 39051 := by decide +kernel
private theorem grade_31 : grade 31 = 40212 := by decide +kernel
private theorem grade_32 : grade 32 = 41251 := by decide +kernel
private theorem grade_33 : grade 33 = 42171 := by decide +kernel
private theorem grade_34 : grade 34 = 42975 := by decide +kernel
private theorem grade_35 : grade 35 = 43666 := by decide +kernel
private theorem grade_36 : grade 36 = 44247 := by decide +kernel
private theorem grade_37 : grade 37 = 44721 := by decide +kernel
private theorem grade_38 : grade 38 = 45091 := by decide +kernel
private theorem grade_39 : grade 39 = 45360 := by decide +kernel
private theorem grade_40 : grade 40 = 45531 := by decide +kernel
private theorem grade_41 : grade 41 = 45607 := by decide +kernel
private theorem grade_42 : grade 42 = 45591 := by decide +kernel
private theorem grade_43 : grade 43 = 45486 := by decide +kernel
private theorem grade_44 : grade 44 = 45295 := by decide +kernel
private theorem grade_45 : grade 45 = 45021 := by decide +kernel
private theorem grade_46 : grade 46 = 44667 := by decide +kernel
private theorem grade_47 : grade 47 = 44236 := by decide +kernel
private theorem grade_48 : grade 48 = 43731 := by decide +kernel
private theorem grade_49 : grade 49 = 43155 := by decide +kernel
private theorem grade_50 : grade 50 = 42511 := by decide +kernel
private theorem grade_51 : grade 51 = 41867 := by decide +kernel
private theorem grade_52 : grade 52 = 41223 := by decide +kernel
private theorem grade_53 : grade 53 = 40579 := by decide +kernel
private theorem grade_54 : grade 54 = 39935 := by decide +kernel
private theorem grade_55 : grade 55 = 39291 := by decide +kernel
private theorem grade_56 : grade 56 = 38647 := by decide +kernel
private theorem grade_57 : grade 57 = 38003 := by decide +kernel
private theorem grade_58 : grade 58 = 37359 := by decide +kernel
private theorem grade_59 : grade 59 = 36715 := by decide +kernel
private theorem grade_60 : grade 60 = 36071 := by decide +kernel
private theorem grade_61 : grade 61 = 35427 := by decide +kernel
private theorem grade_62 : grade 62 = 34783 := by decide +kernel
private theorem grade_63 : grade 63 = 34139 := by decide +kernel
private theorem grade_64 : grade 64 = 33495 := by decide +kernel
private theorem grade_65 : grade 65 = 32851 := by decide +kernel
private theorem grade_66 : grade 66 = 32207 := by decide +kernel
private theorem grade_67 : grade 67 = 31563 := by decide +kernel
private theorem grade_68 : grade 68 = 30920 := by decide +kernel
private theorem grade_69 : grade 69 = 30278 := by decide +kernel
private theorem grade_70 : grade 70 = 29638 := by decide +kernel
private theorem grade_71 : grade 71 = 29000 := by decide +kernel
private theorem grade_72 : grade 72 = 28365 := by decide +kernel
private theorem grade_73 : grade 73 = 27733 := by decide +kernel
private theorem grade_74 : grade 74 = 27105 := by decide +kernel
private theorem grade_75 : grade 75 = 26480 := by decide +kernel
private theorem grade_76 : grade 76 = 25856 := by decide +kernel
private theorem grade_77 : grade 77 = 25237 := by decide +kernel
private theorem grade_78 : grade 78 = 24623 := by decide +kernel
private theorem grade_79 : grade 79 = 24015 := by decide +kernel
private theorem grade_80 : grade 80 = 23413 := by decide +kernel
private theorem grade_81 : grade 81 = 22813 := by decide +kernel
private theorem grade_82 : grade 82 = 22218 := by decide +kernel
private theorem grade_83 : grade 83 = 21630 := by decide +kernel
private theorem grade_84 : grade 84 = 21050 := by decide +kernel
private theorem grade_85 : grade 85 = 20474 := by decide +kernel
private theorem grade_86 : grade 86 = 19902 := by decide +kernel
private theorem grade_87 : grade 87 = 19339 := by decide +kernel
private theorem grade_88 : grade 88 = 18785 := by decide +kernel
private theorem grade_89 : grade 89 = 18233 := by decide +kernel
private theorem grade_90 : grade 90 = 17689 := by decide +kernel
private theorem grade_91 : grade 91 = 17155 := by decide +kernel
private theorem grade_92 : grade 92 = 16626 := by decide +kernel
private theorem grade_93 : grade 93 = 16103 := by decide +kernel
private theorem grade_94 : grade 94 = 15591 := by decide +kernel
private theorem grade_95 : grade 95 = 15085 := by decide +kernel
private theorem grade_96 : grade 96 = 14585 := by decide +kernel
private theorem grade_97 : grade 97 = 14097 := by decide +kernel
private theorem grade_98 : grade 98 = 13613 := by decide +kernel
private theorem grade_99 : grade 99 = 13138 := by decide +kernel
private theorem grade_100 : grade 100 = 12676 := by decide +kernel
private theorem grade_101 : grade 101 = 12214 := by decide +kernel
private theorem grade_102 : grade 102 = 11766 := by decide +kernel
private theorem grade_103 : grade 103 = 11325 := by decide +kernel
private theorem grade_104 : grade 104 = 10891 := by decide +kernel
private theorem grade_105 : grade 105 = 10471 := by decide +kernel
private theorem grade_106 : grade 106 = 10052 := by decide +kernel
private theorem grade_107 : grade 107 = 9648 := by decide +kernel
private theorem grade_108 : grade 108 = 9248 := by decide +kernel
private theorem grade_109 : grade 109 = 8860 := by decide +kernel
private theorem grade_110 : grade 110 = 8480 := by decide +kernel
private theorem grade_111 : grade 111 = 8108 := by decide +kernel
private theorem grade_112 : grade 112 = 7747 := by decide +kernel
private theorem grade_113 : grade 113 = 7392 := by decide +kernel
private theorem grade_114 : grade 114 = 7050 := by decide +kernel
private theorem grade_115 : grade 115 = 6712 := by decide +kernel
private theorem grade_116 : grade 116 = 6388 := by decide +kernel
private theorem grade_117 : grade 117 = 6068 := by decide +kernel
private theorem grade_118 : grade 118 = 5762 := by decide +kernel
private theorem grade_119 : grade 119 = 5460 := by decide +kernel
private theorem grade_120 : grade 120 = 5171 := by decide +kernel
private theorem grade_121 : grade 121 = 4888 := by decide +kernel
private theorem grade_122 : grade 122 = 4616 := by decide +kernel
private theorem grade_123 : grade 123 = 4352 := by decide +kernel
private theorem grade_124 : grade 124 = 4096 := by decide +kernel
private theorem grade_125 : grade 125 = 3852 := by decide +kernel
private theorem grade_126 : grade 126 = 3612 := by decide +kernel
private theorem grade_127 : grade 127 = 3387 := by decide +kernel
private theorem grade_128 : grade 128 = 3163 := by decide +kernel
private theorem grade_129 : grade 129 = 2953 := by decide +kernel
private theorem grade_130 : grade 130 = 2750 := by decide +kernel
private theorem grade_131 : grade 131 = 2554 := by decide +kernel
private theorem grade_132 : grade 132 = 2372 := by decide +kernel
private theorem grade_133 : grade 133 = 2190 := by decide +kernel
private theorem grade_134 : grade 134 = 2021 := by decide +kernel
private theorem grade_135 : grade 135 = 1861 := by decide +kernel
private theorem grade_136 : grade 136 = 1705 := by decide +kernel
private theorem grade_137 : grade 137 = 1561 := by decide +kernel
private theorem grade_138 : grade 138 = 1423 := by decide +kernel
private theorem grade_139 : grade 139 = 1291 := by decide +kernel
private theorem grade_140 : grade 140 = 1170 := by decide +kernel
private theorem grade_141 : grade 141 = 1055 := by decide +kernel
private theorem grade_142 : grade 142 = 945 := by decide +kernel
private theorem grade_143 : grade 143 = 845 := by decide +kernel
private theorem grade_144 : grade 144 = 753 := by decide +kernel
private theorem grade_145 : grade 145 = 663 := by decide +kernel
private theorem grade_146 : grade 146 = 582 := by decide +kernel
private theorem grade_147 : grade 147 = 510 := by decide +kernel
private theorem grade_148 : grade 148 = 441 := by decide +kernel
private theorem grade_149 : grade 149 = 377 := by decide +kernel
private theorem grade_150 : grade 150 = 321 := by decide +kernel
private theorem grade_151 : grade 151 = 272 := by decide +kernel
private theorem grade_152 : grade 152 = 226 := by decide +kernel
private theorem grade_153 : grade 153 = 184 := by decide +kernel
private theorem grade_154 : grade 154 = 148 := by decide +kernel
private theorem grade_155 : grade 155 = 118 := by decide +kernel
private theorem grade_156 : grade 156 = 93 := by decide +kernel
private theorem grade_157 : grade 157 = 70 := by decide +kernel
private theorem grade_158 : grade 158 = 50 := by decide +kernel

private theorem grade_table (q : Fin 159) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 159 ≤ 2939194 := by
  change (∑ q ∈ range 159, ∑ u ∈ range (165 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 49)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 159, ∑ u ∈ range (165 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 159, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 159, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 2939194 := by decide +kernel
end Koala7000.ScalarCore
