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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (147 - q)

private def gradeTable (q : Fin 143) : ℕ :=
  match q.val with
  | 0 => 104
  | 1 => 309
  | 2 => 612
  | 3 => 1010
  | 4 => 1500
  | 5 => 2079
  | 6 => 2744
  | 7 => 3492
  | 8 => 4320
  | 9 => 5225
  | 10 => 6204
  | 11 => 7254
  | 12 => 8372
  | 13 => 9555
  | 14 => 10800
  | 15 => 12104
  | 16 => 13464
  | 17 => 14877
  | 18 => 16340
  | 19 => 17850
  | 20 => 19320
  | 21 => 20750
  | 22 => 22141
  | 23 => 23492
  | 24 => 24804
  | 25 => 25996
  | 26 => 27072
  | 27 => 28035
  | 28 => 28887
  | 29 => 29632
  | 30 => 30273
  | 31 => 30813
  | 32 => 31255
  | 33 => 31602
  | 34 => 31857
  | 35 => 32023
  | 36 => 32103
  | 37 => 32100
  | 38 => 32017
  | 39 => 31857
  | 40 => 31623
  | 41 => 31318
  | 42 => 30945
  | 43 => 30507
  | 44 => 30007
  | 45 => 29507
  | 46 => 29007
  | 47 => 28507
  | 48 => 28007
  | 49 => 27507
  | 50 => 27007
  | 51 => 26507
  | 52 => 26007
  | 53 => 25507
  | 54 => 25007
  | 55 => 24507
  | 56 => 24007
  | 57 => 23507
  | 58 => 23007
  | 59 => 22507
  | 60 => 22007
  | 61 => 21507
  | 62 => 21008
  | 63 => 20510
  | 64 => 20014
  | 65 => 19520
  | 66 => 19029
  | 67 => 18541
  | 68 => 18057
  | 69 => 17573
  | 70 => 17093
  | 71 => 16618
  | 72 => 16148
  | 73 => 15684
  | 74 => 15222
  | 75 => 14764
  | 76 => 14313
  | 77 => 13869
  | 78 => 13428
  | 79 => 12992
  | 80 => 12564
  | 81 => 12144
  | 82 => 11725
  | 83 => 11315
  | 84 => 10915
  | 85 => 10515
  | 86 => 10125
  | 87 => 9745
  | 88 => 9366
  | 89 => 8998
  | 90 => 8637
  | 91 => 8281
  | 92 => 7937
  | 93 => 7595
  | 94 => 7264
  | 95 => 6940
  | 96 => 6622
  | 97 => 6316
  | 98 => 6012
  | 99 => 5722
  | 100 => 5433
  | 101 => 5158
  | 102 => 4886
  | 103 => 4626
  | 104 => 4370
  | 105 => 4126
  | 106 => 3886
  | 107 => 3658
  | 108 => 3433
  | 109 => 3222
  | 110 => 3012
  | 111 => 2816
  | 112 => 2622
  | 113 => 2440
  | 114 => 2264
  | 115 => 2095
  | 116 => 1937
  | 117 => 1781
  | 118 => 1637
  | 119 => 1498
  | 120 => 1366
  | 121 => 1245
  | 122 => 1125
  | 123 => 1015
  | 124 => 915
  | 125 => 815
  | 126 => 725
  | 127 => 644
  | 128 => 564
  | 129 => 492
  | 130 => 428
  | 131 => 368
  | 132 => 312
  | 133 => 263
  | 134 => 221
  | 135 => 181
  | 136 => 145
  | 137 => 115
  | 138 => 90
  | 139 => 70
  | 140 => 50
  | 141 => 34
  | 142 => 22
  | _ => 0

private theorem grade_0 : grade 0 = 104 := by decide +kernel
private theorem grade_1 : grade 1 = 309 := by decide +kernel
private theorem grade_2 : grade 2 = 612 := by decide +kernel
private theorem grade_3 : grade 3 = 1010 := by decide +kernel
private theorem grade_4 : grade 4 = 1500 := by decide +kernel
private theorem grade_5 : grade 5 = 2079 := by decide +kernel
private theorem grade_6 : grade 6 = 2744 := by decide +kernel
private theorem grade_7 : grade 7 = 3492 := by decide +kernel
private theorem grade_8 : grade 8 = 4320 := by decide +kernel
private theorem grade_9 : grade 9 = 5225 := by decide +kernel
private theorem grade_10 : grade 10 = 6204 := by decide +kernel
private theorem grade_11 : grade 11 = 7254 := by decide +kernel
private theorem grade_12 : grade 12 = 8372 := by decide +kernel
private theorem grade_13 : grade 13 = 9555 := by decide +kernel
private theorem grade_14 : grade 14 = 10800 := by decide +kernel
private theorem grade_15 : grade 15 = 12104 := by decide +kernel
private theorem grade_16 : grade 16 = 13464 := by decide +kernel
private theorem grade_17 : grade 17 = 14877 := by decide +kernel
private theorem grade_18 : grade 18 = 16340 := by decide +kernel
private theorem grade_19 : grade 19 = 17850 := by decide +kernel
private theorem grade_20 : grade 20 = 19320 := by decide +kernel
private theorem grade_21 : grade 21 = 20750 := by decide +kernel
private theorem grade_22 : grade 22 = 22141 := by decide +kernel
private theorem grade_23 : grade 23 = 23492 := by decide +kernel
private theorem grade_24 : grade 24 = 24804 := by decide +kernel
private theorem grade_25 : grade 25 = 25996 := by decide +kernel
private theorem grade_26 : grade 26 = 27072 := by decide +kernel
private theorem grade_27 : grade 27 = 28035 := by decide +kernel
private theorem grade_28 : grade 28 = 28887 := by decide +kernel
private theorem grade_29 : grade 29 = 29632 := by decide +kernel
private theorem grade_30 : grade 30 = 30273 := by decide +kernel
private theorem grade_31 : grade 31 = 30813 := by decide +kernel
private theorem grade_32 : grade 32 = 31255 := by decide +kernel
private theorem grade_33 : grade 33 = 31602 := by decide +kernel
private theorem grade_34 : grade 34 = 31857 := by decide +kernel
private theorem grade_35 : grade 35 = 32023 := by decide +kernel
private theorem grade_36 : grade 36 = 32103 := by decide +kernel
private theorem grade_37 : grade 37 = 32100 := by decide +kernel
private theorem grade_38 : grade 38 = 32017 := by decide +kernel
private theorem grade_39 : grade 39 = 31857 := by decide +kernel
private theorem grade_40 : grade 40 = 31623 := by decide +kernel
private theorem grade_41 : grade 41 = 31318 := by decide +kernel
private theorem grade_42 : grade 42 = 30945 := by decide +kernel
private theorem grade_43 : grade 43 = 30507 := by decide +kernel
private theorem grade_44 : grade 44 = 30007 := by decide +kernel
private theorem grade_45 : grade 45 = 29507 := by decide +kernel
private theorem grade_46 : grade 46 = 29007 := by decide +kernel
private theorem grade_47 : grade 47 = 28507 := by decide +kernel
private theorem grade_48 : grade 48 = 28007 := by decide +kernel
private theorem grade_49 : grade 49 = 27507 := by decide +kernel
private theorem grade_50 : grade 50 = 27007 := by decide +kernel
private theorem grade_51 : grade 51 = 26507 := by decide +kernel
private theorem grade_52 : grade 52 = 26007 := by decide +kernel
private theorem grade_53 : grade 53 = 25507 := by decide +kernel
private theorem grade_54 : grade 54 = 25007 := by decide +kernel
private theorem grade_55 : grade 55 = 24507 := by decide +kernel
private theorem grade_56 : grade 56 = 24007 := by decide +kernel
private theorem grade_57 : grade 57 = 23507 := by decide +kernel
private theorem grade_58 : grade 58 = 23007 := by decide +kernel
private theorem grade_59 : grade 59 = 22507 := by decide +kernel
private theorem grade_60 : grade 60 = 22007 := by decide +kernel
private theorem grade_61 : grade 61 = 21507 := by decide +kernel
private theorem grade_62 : grade 62 = 21008 := by decide +kernel
private theorem grade_63 : grade 63 = 20510 := by decide +kernel
private theorem grade_64 : grade 64 = 20014 := by decide +kernel
private theorem grade_65 : grade 65 = 19520 := by decide +kernel
private theorem grade_66 : grade 66 = 19029 := by decide +kernel
private theorem grade_67 : grade 67 = 18541 := by decide +kernel
private theorem grade_68 : grade 68 = 18057 := by decide +kernel
private theorem grade_69 : grade 69 = 17573 := by decide +kernel
private theorem grade_70 : grade 70 = 17093 := by decide +kernel
private theorem grade_71 : grade 71 = 16618 := by decide +kernel
private theorem grade_72 : grade 72 = 16148 := by decide +kernel
private theorem grade_73 : grade 73 = 15684 := by decide +kernel
private theorem grade_74 : grade 74 = 15222 := by decide +kernel
private theorem grade_75 : grade 75 = 14764 := by decide +kernel
private theorem grade_76 : grade 76 = 14313 := by decide +kernel
private theorem grade_77 : grade 77 = 13869 := by decide +kernel
private theorem grade_78 : grade 78 = 13428 := by decide +kernel
private theorem grade_79 : grade 79 = 12992 := by decide +kernel
private theorem grade_80 : grade 80 = 12564 := by decide +kernel
private theorem grade_81 : grade 81 = 12144 := by decide +kernel
private theorem grade_82 : grade 82 = 11725 := by decide +kernel
private theorem grade_83 : grade 83 = 11315 := by decide +kernel
private theorem grade_84 : grade 84 = 10915 := by decide +kernel
private theorem grade_85 : grade 85 = 10515 := by decide +kernel
private theorem grade_86 : grade 86 = 10125 := by decide +kernel
private theorem grade_87 : grade 87 = 9745 := by decide +kernel
private theorem grade_88 : grade 88 = 9366 := by decide +kernel
private theorem grade_89 : grade 89 = 8998 := by decide +kernel
private theorem grade_90 : grade 90 = 8637 := by decide +kernel
private theorem grade_91 : grade 91 = 8281 := by decide +kernel
private theorem grade_92 : grade 92 = 7937 := by decide +kernel
private theorem grade_93 : grade 93 = 7595 := by decide +kernel
private theorem grade_94 : grade 94 = 7264 := by decide +kernel
private theorem grade_95 : grade 95 = 6940 := by decide +kernel
private theorem grade_96 : grade 96 = 6622 := by decide +kernel
private theorem grade_97 : grade 97 = 6316 := by decide +kernel
private theorem grade_98 : grade 98 = 6012 := by decide +kernel
private theorem grade_99 : grade 99 = 5722 := by decide +kernel
private theorem grade_100 : grade 100 = 5433 := by decide +kernel
private theorem grade_101 : grade 101 = 5158 := by decide +kernel
private theorem grade_102 : grade 102 = 4886 := by decide +kernel
private theorem grade_103 : grade 103 = 4626 := by decide +kernel
private theorem grade_104 : grade 104 = 4370 := by decide +kernel
private theorem grade_105 : grade 105 = 4126 := by decide +kernel
private theorem grade_106 : grade 106 = 3886 := by decide +kernel
private theorem grade_107 : grade 107 = 3658 := by decide +kernel
private theorem grade_108 : grade 108 = 3433 := by decide +kernel
private theorem grade_109 : grade 109 = 3222 := by decide +kernel
private theorem grade_110 : grade 110 = 3012 := by decide +kernel
private theorem grade_111 : grade 111 = 2816 := by decide +kernel
private theorem grade_112 : grade 112 = 2622 := by decide +kernel
private theorem grade_113 : grade 113 = 2440 := by decide +kernel
private theorem grade_114 : grade 114 = 2264 := by decide +kernel
private theorem grade_115 : grade 115 = 2095 := by decide +kernel
private theorem grade_116 : grade 116 = 1937 := by decide +kernel
private theorem grade_117 : grade 117 = 1781 := by decide +kernel
private theorem grade_118 : grade 118 = 1637 := by decide +kernel
private theorem grade_119 : grade 119 = 1498 := by decide +kernel
private theorem grade_120 : grade 120 = 1366 := by decide +kernel
private theorem grade_121 : grade 121 = 1245 := by decide +kernel
private theorem grade_122 : grade 122 = 1125 := by decide +kernel
private theorem grade_123 : grade 123 = 1015 := by decide +kernel
private theorem grade_124 : grade 124 = 915 := by decide +kernel
private theorem grade_125 : grade 125 = 815 := by decide +kernel
private theorem grade_126 : grade 126 = 725 := by decide +kernel
private theorem grade_127 : grade 127 = 644 := by decide +kernel
private theorem grade_128 : grade 128 = 564 := by decide +kernel
private theorem grade_129 : grade 129 = 492 := by decide +kernel
private theorem grade_130 : grade 130 = 428 := by decide +kernel
private theorem grade_131 : grade 131 = 368 := by decide +kernel
private theorem grade_132 : grade 132 = 312 := by decide +kernel
private theorem grade_133 : grade 133 = 263 := by decide +kernel
private theorem grade_134 : grade 134 = 221 := by decide +kernel
private theorem grade_135 : grade 135 = 181 := by decide +kernel
private theorem grade_136 : grade 136 = 145 := by decide +kernel
private theorem grade_137 : grade 137 = 115 := by decide +kernel
private theorem grade_138 : grade 138 = 90 := by decide +kernel
private theorem grade_139 : grade 139 = 70 := by decide +kernel
private theorem grade_140 : grade 140 = 50 := by decide +kernel
private theorem grade_141 : grade 141 = 34 := by decide +kernel
private theorem grade_142 : grade 142 = 22 := by decide +kernel

private theorem grade_table (q : Fin 143) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 143 ≤ 1851489 := by
  change (∑ q ∈ range 143, ∑ u ∈ range (147 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 43)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 143, ∑ u ∈ range (147 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 143, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 143, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 1851489 := by decide +kernel
end Koala7000.ScalarCore
