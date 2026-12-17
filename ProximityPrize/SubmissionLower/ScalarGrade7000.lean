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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (148 - q)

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
  | 20 => 19404
  | 21 => 20916
  | 22 => 22386
  | 23 => 23815
  | 24 => 25202
  | 25 => 26468
  | 26 => 27615
  | 27 => 28647
  | 28 => 29567
  | 29 => 30378
  | 30 => 31083
  | 31 => 31685
  | 32 => 32187
  | 33 => 32592
  | 34 => 32903
  | 35 => 33123
  | 36 => 33255
  | 37 => 33302
  | 38 => 33267
  | 39 => 33153
  | 40 => 32963
  | 41 => 32700
  | 42 => 32367
  | 43 => 31967
  | 44 => 31503
  | 45 => 30978
  | 46 => 30453
  | 47 => 29928
  | 48 => 29403
  | 49 => 28878
  | 50 => 28353
  | 51 => 27828
  | 52 => 27303
  | 53 => 26778
  | 54 => 26253
  | 55 => 25728
  | 56 => 25203
  | 57 => 24678
  | 58 => 24153
  | 59 => 23628
  | 60 => 23103
  | 61 => 22579
  | 62 => 22056
  | 63 => 21535
  | 64 => 21016
  | 65 => 20500
  | 66 => 19987
  | 67 => 19478
  | 68 => 18972
  | 69 => 18467
  | 70 => 17967
  | 71 => 17472
  | 72 => 16983
  | 73 => 16499
  | 74 => 16016
  | 75 => 15540
  | 76 => 15071
  | 77 => 14609
  | 78 => 14148
  | 79 => 13695
  | 80 => 13251
  | 81 => 12810
  | 82 => 12375
  | 83 => 11950
  | 84 => 11530
  | 85 => 11115
  | 86 => 10711
  | 87 => 10311
  | 88 => 9918
  | 89 => 9537
  | 90 => 9157
  | 91 => 8788
  | 92 => 8427
  | 93 => 8071
  | 94 => 7728
  | 95 => 7386
  | 96 => 7057
  | 97 => 6733
  | 98 => 6418
  | 99 => 6112
  | 100 => 5812
  | 101 => 5523
  | 102 => 5238
  | 103 => 4966
  | 104 => 4697
  | 105 => 4441
  | 106 => 4188
  | 107 => 3948
  | 108 => 3712
  | 109 => 3487
  | 110 => 3268
  | 111 => 3058
  | 112 => 2857
  | 113 => 2661
  | 114 => 2478
  | 115 => 2296
  | 116 => 2127
  | 117 => 1963
  | 118 => 1807
  | 119 => 1662
  | 120 => 1518
  | 121 => 1386
  | 122 => 1261
  | 123 => 1140
  | 124 => 1030
  | 125 => 925
  | 126 => 825
  | 127 => 735
  | 128 => 651
  | 129 => 570
  | 130 => 498
  | 131 => 434
  | 132 => 371
  | 133 => 315
  | 134 => 266
  | 135 => 224
  | 136 => 182
  | 137 => 146
  | 138 => 116
  | 139 => 91
  | 140 => 70
  | 141 => 50
  | 142 => 34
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
private theorem grade_20 : grade 20 = 19404 := by decide +kernel
private theorem grade_21 : grade 21 = 20916 := by decide +kernel
private theorem grade_22 : grade 22 = 22386 := by decide +kernel
private theorem grade_23 : grade 23 = 23815 := by decide +kernel
private theorem grade_24 : grade 24 = 25202 := by decide +kernel
private theorem grade_25 : grade 25 = 26468 := by decide +kernel
private theorem grade_26 : grade 26 = 27615 := by decide +kernel
private theorem grade_27 : grade 27 = 28647 := by decide +kernel
private theorem grade_28 : grade 28 = 29567 := by decide +kernel
private theorem grade_29 : grade 29 = 30378 := by decide +kernel
private theorem grade_30 : grade 30 = 31083 := by decide +kernel
private theorem grade_31 : grade 31 = 31685 := by decide +kernel
private theorem grade_32 : grade 32 = 32187 := by decide +kernel
private theorem grade_33 : grade 33 = 32592 := by decide +kernel
private theorem grade_34 : grade 34 = 32903 := by decide +kernel
private theorem grade_35 : grade 35 = 33123 := by decide +kernel
private theorem grade_36 : grade 36 = 33255 := by decide +kernel
private theorem grade_37 : grade 37 = 33302 := by decide +kernel
private theorem grade_38 : grade 38 = 33267 := by decide +kernel
private theorem grade_39 : grade 39 = 33153 := by decide +kernel
private theorem grade_40 : grade 40 = 32963 := by decide +kernel
private theorem grade_41 : grade 41 = 32700 := by decide +kernel
private theorem grade_42 : grade 42 = 32367 := by decide +kernel
private theorem grade_43 : grade 43 = 31967 := by decide +kernel
private theorem grade_44 : grade 44 = 31503 := by decide +kernel
private theorem grade_45 : grade 45 = 30978 := by decide +kernel
private theorem grade_46 : grade 46 = 30453 := by decide +kernel
private theorem grade_47 : grade 47 = 29928 := by decide +kernel
private theorem grade_48 : grade 48 = 29403 := by decide +kernel
private theorem grade_49 : grade 49 = 28878 := by decide +kernel
private theorem grade_50 : grade 50 = 28353 := by decide +kernel
private theorem grade_51 : grade 51 = 27828 := by decide +kernel
private theorem grade_52 : grade 52 = 27303 := by decide +kernel
private theorem grade_53 : grade 53 = 26778 := by decide +kernel
private theorem grade_54 : grade 54 = 26253 := by decide +kernel
private theorem grade_55 : grade 55 = 25728 := by decide +kernel
private theorem grade_56 : grade 56 = 25203 := by decide +kernel
private theorem grade_57 : grade 57 = 24678 := by decide +kernel
private theorem grade_58 : grade 58 = 24153 := by decide +kernel
private theorem grade_59 : grade 59 = 23628 := by decide +kernel
private theorem grade_60 : grade 60 = 23103 := by decide +kernel
private theorem grade_61 : grade 61 = 22579 := by decide +kernel
private theorem grade_62 : grade 62 = 22056 := by decide +kernel
private theorem grade_63 : grade 63 = 21535 := by decide +kernel
private theorem grade_64 : grade 64 = 21016 := by decide +kernel
private theorem grade_65 : grade 65 = 20500 := by decide +kernel
private theorem grade_66 : grade 66 = 19987 := by decide +kernel
private theorem grade_67 : grade 67 = 19478 := by decide +kernel
private theorem grade_68 : grade 68 = 18972 := by decide +kernel
private theorem grade_69 : grade 69 = 18467 := by decide +kernel
private theorem grade_70 : grade 70 = 17967 := by decide +kernel
private theorem grade_71 : grade 71 = 17472 := by decide +kernel
private theorem grade_72 : grade 72 = 16983 := by decide +kernel
private theorem grade_73 : grade 73 = 16499 := by decide +kernel
private theorem grade_74 : grade 74 = 16016 := by decide +kernel
private theorem grade_75 : grade 75 = 15540 := by decide +kernel
private theorem grade_76 : grade 76 = 15071 := by decide +kernel
private theorem grade_77 : grade 77 = 14609 := by decide +kernel
private theorem grade_78 : grade 78 = 14148 := by decide +kernel
private theorem grade_79 : grade 79 = 13695 := by decide +kernel
private theorem grade_80 : grade 80 = 13251 := by decide +kernel
private theorem grade_81 : grade 81 = 12810 := by decide +kernel
private theorem grade_82 : grade 82 = 12375 := by decide +kernel
private theorem grade_83 : grade 83 = 11950 := by decide +kernel
private theorem grade_84 : grade 84 = 11530 := by decide +kernel
private theorem grade_85 : grade 85 = 11115 := by decide +kernel
private theorem grade_86 : grade 86 = 10711 := by decide +kernel
private theorem grade_87 : grade 87 = 10311 := by decide +kernel
private theorem grade_88 : grade 88 = 9918 := by decide +kernel
private theorem grade_89 : grade 89 = 9537 := by decide +kernel
private theorem grade_90 : grade 90 = 9157 := by decide +kernel
private theorem grade_91 : grade 91 = 8788 := by decide +kernel
private theorem grade_92 : grade 92 = 8427 := by decide +kernel
private theorem grade_93 : grade 93 = 8071 := by decide +kernel
private theorem grade_94 : grade 94 = 7728 := by decide +kernel
private theorem grade_95 : grade 95 = 7386 := by decide +kernel
private theorem grade_96 : grade 96 = 7057 := by decide +kernel
private theorem grade_97 : grade 97 = 6733 := by decide +kernel
private theorem grade_98 : grade 98 = 6418 := by decide +kernel
private theorem grade_99 : grade 99 = 6112 := by decide +kernel
private theorem grade_100 : grade 100 = 5812 := by decide +kernel
private theorem grade_101 : grade 101 = 5523 := by decide +kernel
private theorem grade_102 : grade 102 = 5238 := by decide +kernel
private theorem grade_103 : grade 103 = 4966 := by decide +kernel
private theorem grade_104 : grade 104 = 4697 := by decide +kernel
private theorem grade_105 : grade 105 = 4441 := by decide +kernel
private theorem grade_106 : grade 106 = 4188 := by decide +kernel
private theorem grade_107 : grade 107 = 3948 := by decide +kernel
private theorem grade_108 : grade 108 = 3712 := by decide +kernel
private theorem grade_109 : grade 109 = 3487 := by decide +kernel
private theorem grade_110 : grade 110 = 3268 := by decide +kernel
private theorem grade_111 : grade 111 = 3058 := by decide +kernel
private theorem grade_112 : grade 112 = 2857 := by decide +kernel
private theorem grade_113 : grade 113 = 2661 := by decide +kernel
private theorem grade_114 : grade 114 = 2478 := by decide +kernel
private theorem grade_115 : grade 115 = 2296 := by decide +kernel
private theorem grade_116 : grade 116 = 2127 := by decide +kernel
private theorem grade_117 : grade 117 = 1963 := by decide +kernel
private theorem grade_118 : grade 118 = 1807 := by decide +kernel
private theorem grade_119 : grade 119 = 1662 := by decide +kernel
private theorem grade_120 : grade 120 = 1518 := by decide +kernel
private theorem grade_121 : grade 121 = 1386 := by decide +kernel
private theorem grade_122 : grade 122 = 1261 := by decide +kernel
private theorem grade_123 : grade 123 = 1140 := by decide +kernel
private theorem grade_124 : grade 124 = 1030 := by decide +kernel
private theorem grade_125 : grade 125 = 925 := by decide +kernel
private theorem grade_126 : grade 126 = 825 := by decide +kernel
private theorem grade_127 : grade 127 = 735 := by decide +kernel
private theorem grade_128 : grade 128 = 651 := by decide +kernel
private theorem grade_129 : grade 129 = 570 := by decide +kernel
private theorem grade_130 : grade 130 = 498 := by decide +kernel
private theorem grade_131 : grade 131 = 434 := by decide +kernel
private theorem grade_132 : grade 132 = 371 := by decide +kernel
private theorem grade_133 : grade 133 = 315 := by decide +kernel
private theorem grade_134 : grade 134 = 266 := by decide +kernel
private theorem grade_135 : grade 135 = 224 := by decide +kernel
private theorem grade_136 : grade 136 = 182 := by decide +kernel
private theorem grade_137 : grade 137 = 146 := by decide +kernel
private theorem grade_138 : grade 138 = 116 := by decide +kernel
private theorem grade_139 : grade 139 = 91 := by decide +kernel
private theorem grade_140 : grade 140 = 70 := by decide +kernel
private theorem grade_141 : grade 141 = 50 := by decide +kernel
private theorem grade_142 : grade 142 = 34 := by decide +kernel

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

theorem prefix_bound : CJ0.prefixRank source 143 ≤ 1928313 := by
  change (∑ q ∈ range 143, ∑ u ∈ range (148 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 44)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 143, ∑ u ∈ range (148 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 143, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 143, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 1928313 := by decide +kernel
end Koala7000.ScalarCore
