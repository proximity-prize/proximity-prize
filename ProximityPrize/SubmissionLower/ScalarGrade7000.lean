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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (142 - q)

private def gradeTable (q : Fin 137) : ℕ :=
  match q.val with
  | 0 => 100
  | 1 => 297
  | 2 => 588
  | 3 => 970
  | 4 => 1440
  | 5 => 1995
  | 6 => 2632
  | 7 => 3348
  | 8 => 4140
  | 9 => 5005
  | 10 => 5940
  | 11 => 6942
  | 12 => 8008
  | 13 => 9135
  | 14 => 10320
  | 15 => 11560
  | 16 => 12852
  | 17 => 14193
  | 18 => 15580
  | 19 => 16929
  | 20 => 18240
  | 21 => 19514
  | 22 => 20750
  | 23 => 21949
  | 24 => 23111
  | 25 => 24159
  | 26 => 25096
  | 27 => 25926
  | 28 => 26652
  | 29 => 27277
  | 30 => 27803
  | 31 => 28234
  | 32 => 28573
  | 33 => 28823
  | 34 => 28987
  | 35 => 29068
  | 36 => 29069
  | 37 => 28993
  | 38 => 28843
  | 39 => 28622
  | 40 => 28333
  | 41 => 27979
  | 42 => 27563
  | 43 => 27088
  | 44 => 26613
  | 45 => 26138
  | 46 => 25663
  | 47 => 25188
  | 48 => 24713
  | 49 => 24238
  | 50 => 23763
  | 51 => 23288
  | 52 => 22813
  | 53 => 22338
  | 54 => 21863
  | 55 => 21388
  | 56 => 20913
  | 57 => 20438
  | 58 => 19963
  | 59 => 19489
  | 60 => 19016
  | 61 => 18545
  | 62 => 18076
  | 63 => 17610
  | 64 => 17147
  | 65 => 16685
  | 66 => 16226
  | 67 => 15771
  | 68 => 15321
  | 69 => 14876
  | 70 => 14435
  | 71 => 13996
  | 72 => 13563
  | 73 => 13137
  | 74 => 12717
  | 75 => 12298
  | 76 => 11887
  | 77 => 11484
  | 78 => 11084
  | 79 => 10690
  | 80 => 10305
  | 81 => 9925
  | 82 => 9550
  | 83 => 9185
  | 84 => 8824
  | 85 => 8470
  | 86 => 8127
  | 87 => 7785
  | 88 => 7454
  | 89 => 7130
  | 90 => 6811
  | 91 => 6505
  | 92 => 6199
  | 93 => 5906
  | 94 => 5617
  | 95 => 5338
  | 96 => 5066
  | 97 => 4801
  | 98 => 4545
  | 99 => 4295
  | 100 => 4055
  | 101 => 3820
  | 102 => 3595
  | 103 => 3376
  | 104 => 3166
  | 105 => 2963
  | 106 => 2767
  | 107 => 2581
  | 108 => 2399
  | 109 => 2230
  | 110 => 2061
  | 111 => 1905
  | 112 => 1754
  | 113 => 1610
  | 114 => 1477
  | 115 => 1345
  | 116 => 1224
  | 117 => 1110
  | 118 => 1000
  | 119 => 900
  | 120 => 805
  | 121 => 715
  | 122 => 634
  | 123 => 558
  | 124 => 486
  | 125 => 422
  | 126 => 365
  | 127 => 309
  | 128 => 260
  | 129 => 218
  | 130 => 180
  | 131 => 144
  | 132 => 114
  | 133 => 89
  | 134 => 69
  | 135 => 50
  | 136 => 34
  | _ => 0

private theorem grade_0 : grade 0 = 100 := by decide +kernel
private theorem grade_1 : grade 1 = 297 := by decide +kernel
private theorem grade_2 : grade 2 = 588 := by decide +kernel
private theorem grade_3 : grade 3 = 970 := by decide +kernel
private theorem grade_4 : grade 4 = 1440 := by decide +kernel
private theorem grade_5 : grade 5 = 1995 := by decide +kernel
private theorem grade_6 : grade 6 = 2632 := by decide +kernel
private theorem grade_7 : grade 7 = 3348 := by decide +kernel
private theorem grade_8 : grade 8 = 4140 := by decide +kernel
private theorem grade_9 : grade 9 = 5005 := by decide +kernel
private theorem grade_10 : grade 10 = 5940 := by decide +kernel
private theorem grade_11 : grade 11 = 6942 := by decide +kernel
private theorem grade_12 : grade 12 = 8008 := by decide +kernel
private theorem grade_13 : grade 13 = 9135 := by decide +kernel
private theorem grade_14 : grade 14 = 10320 := by decide +kernel
private theorem grade_15 : grade 15 = 11560 := by decide +kernel
private theorem grade_16 : grade 16 = 12852 := by decide +kernel
private theorem grade_17 : grade 17 = 14193 := by decide +kernel
private theorem grade_18 : grade 18 = 15580 := by decide +kernel
private theorem grade_19 : grade 19 = 16929 := by decide +kernel
private theorem grade_20 : grade 20 = 18240 := by decide +kernel
private theorem grade_21 : grade 21 = 19514 := by decide +kernel
private theorem grade_22 : grade 22 = 20750 := by decide +kernel
private theorem grade_23 : grade 23 = 21949 := by decide +kernel
private theorem grade_24 : grade 24 = 23111 := by decide +kernel
private theorem grade_25 : grade 25 = 24159 := by decide +kernel
private theorem grade_26 : grade 26 = 25096 := by decide +kernel
private theorem grade_27 : grade 27 = 25926 := by decide +kernel
private theorem grade_28 : grade 28 = 26652 := by decide +kernel
private theorem grade_29 : grade 29 = 27277 := by decide +kernel
private theorem grade_30 : grade 30 = 27803 := by decide +kernel
private theorem grade_31 : grade 31 = 28234 := by decide +kernel
private theorem grade_32 : grade 32 = 28573 := by decide +kernel
private theorem grade_33 : grade 33 = 28823 := by decide +kernel
private theorem grade_34 : grade 34 = 28987 := by decide +kernel
private theorem grade_35 : grade 35 = 29068 := by decide +kernel
private theorem grade_36 : grade 36 = 29069 := by decide +kernel
private theorem grade_37 : grade 37 = 28993 := by decide +kernel
private theorem grade_38 : grade 38 = 28843 := by decide +kernel
private theorem grade_39 : grade 39 = 28622 := by decide +kernel
private theorem grade_40 : grade 40 = 28333 := by decide +kernel
private theorem grade_41 : grade 41 = 27979 := by decide +kernel
private theorem grade_42 : grade 42 = 27563 := by decide +kernel
private theorem grade_43 : grade 43 = 27088 := by decide +kernel
private theorem grade_44 : grade 44 = 26613 := by decide +kernel
private theorem grade_45 : grade 45 = 26138 := by decide +kernel
private theorem grade_46 : grade 46 = 25663 := by decide +kernel
private theorem grade_47 : grade 47 = 25188 := by decide +kernel
private theorem grade_48 : grade 48 = 24713 := by decide +kernel
private theorem grade_49 : grade 49 = 24238 := by decide +kernel
private theorem grade_50 : grade 50 = 23763 := by decide +kernel
private theorem grade_51 : grade 51 = 23288 := by decide +kernel
private theorem grade_52 : grade 52 = 22813 := by decide +kernel
private theorem grade_53 : grade 53 = 22338 := by decide +kernel
private theorem grade_54 : grade 54 = 21863 := by decide +kernel
private theorem grade_55 : grade 55 = 21388 := by decide +kernel
private theorem grade_56 : grade 56 = 20913 := by decide +kernel
private theorem grade_57 : grade 57 = 20438 := by decide +kernel
private theorem grade_58 : grade 58 = 19963 := by decide +kernel
private theorem grade_59 : grade 59 = 19489 := by decide +kernel
private theorem grade_60 : grade 60 = 19016 := by decide +kernel
private theorem grade_61 : grade 61 = 18545 := by decide +kernel
private theorem grade_62 : grade 62 = 18076 := by decide +kernel
private theorem grade_63 : grade 63 = 17610 := by decide +kernel
private theorem grade_64 : grade 64 = 17147 := by decide +kernel
private theorem grade_65 : grade 65 = 16685 := by decide +kernel
private theorem grade_66 : grade 66 = 16226 := by decide +kernel
private theorem grade_67 : grade 67 = 15771 := by decide +kernel
private theorem grade_68 : grade 68 = 15321 := by decide +kernel
private theorem grade_69 : grade 69 = 14876 := by decide +kernel
private theorem grade_70 : grade 70 = 14435 := by decide +kernel
private theorem grade_71 : grade 71 = 13996 := by decide +kernel
private theorem grade_72 : grade 72 = 13563 := by decide +kernel
private theorem grade_73 : grade 73 = 13137 := by decide +kernel
private theorem grade_74 : grade 74 = 12717 := by decide +kernel
private theorem grade_75 : grade 75 = 12298 := by decide +kernel
private theorem grade_76 : grade 76 = 11887 := by decide +kernel
private theorem grade_77 : grade 77 = 11484 := by decide +kernel
private theorem grade_78 : grade 78 = 11084 := by decide +kernel
private theorem grade_79 : grade 79 = 10690 := by decide +kernel
private theorem grade_80 : grade 80 = 10305 := by decide +kernel
private theorem grade_81 : grade 81 = 9925 := by decide +kernel
private theorem grade_82 : grade 82 = 9550 := by decide +kernel
private theorem grade_83 : grade 83 = 9185 := by decide +kernel
private theorem grade_84 : grade 84 = 8824 := by decide +kernel
private theorem grade_85 : grade 85 = 8470 := by decide +kernel
private theorem grade_86 : grade 86 = 8127 := by decide +kernel
private theorem grade_87 : grade 87 = 7785 := by decide +kernel
private theorem grade_88 : grade 88 = 7454 := by decide +kernel
private theorem grade_89 : grade 89 = 7130 := by decide +kernel
private theorem grade_90 : grade 90 = 6811 := by decide +kernel
private theorem grade_91 : grade 91 = 6505 := by decide +kernel
private theorem grade_92 : grade 92 = 6199 := by decide +kernel
private theorem grade_93 : grade 93 = 5906 := by decide +kernel
private theorem grade_94 : grade 94 = 5617 := by decide +kernel
private theorem grade_95 : grade 95 = 5338 := by decide +kernel
private theorem grade_96 : grade 96 = 5066 := by decide +kernel
private theorem grade_97 : grade 97 = 4801 := by decide +kernel
private theorem grade_98 : grade 98 = 4545 := by decide +kernel
private theorem grade_99 : grade 99 = 4295 := by decide +kernel
private theorem grade_100 : grade 100 = 4055 := by decide +kernel
private theorem grade_101 : grade 101 = 3820 := by decide +kernel
private theorem grade_102 : grade 102 = 3595 := by decide +kernel
private theorem grade_103 : grade 103 = 3376 := by decide +kernel
private theorem grade_104 : grade 104 = 3166 := by decide +kernel
private theorem grade_105 : grade 105 = 2963 := by decide +kernel
private theorem grade_106 : grade 106 = 2767 := by decide +kernel
private theorem grade_107 : grade 107 = 2581 := by decide +kernel
private theorem grade_108 : grade 108 = 2399 := by decide +kernel
private theorem grade_109 : grade 109 = 2230 := by decide +kernel
private theorem grade_110 : grade 110 = 2061 := by decide +kernel
private theorem grade_111 : grade 111 = 1905 := by decide +kernel
private theorem grade_112 : grade 112 = 1754 := by decide +kernel
private theorem grade_113 : grade 113 = 1610 := by decide +kernel
private theorem grade_114 : grade 114 = 1477 := by decide +kernel
private theorem grade_115 : grade 115 = 1345 := by decide +kernel
private theorem grade_116 : grade 116 = 1224 := by decide +kernel
private theorem grade_117 : grade 117 = 1110 := by decide +kernel
private theorem grade_118 : grade 118 = 1000 := by decide +kernel
private theorem grade_119 : grade 119 = 900 := by decide +kernel
private theorem grade_120 : grade 120 = 805 := by decide +kernel
private theorem grade_121 : grade 121 = 715 := by decide +kernel
private theorem grade_122 : grade 122 = 634 := by decide +kernel
private theorem grade_123 : grade 123 = 558 := by decide +kernel
private theorem grade_124 : grade 124 = 486 := by decide +kernel
private theorem grade_125 : grade 125 = 422 := by decide +kernel
private theorem grade_126 : grade 126 = 365 := by decide +kernel
private theorem grade_127 : grade 127 = 309 := by decide +kernel
private theorem grade_128 : grade 128 = 260 := by decide +kernel
private theorem grade_129 : grade 129 = 218 := by decide +kernel
private theorem grade_130 : grade 130 = 180 := by decide +kernel
private theorem grade_131 : grade 131 = 144 := by decide +kernel
private theorem grade_132 : grade 132 = 114 := by decide +kernel
private theorem grade_133 : grade 133 = 89 := by decide +kernel
private theorem grade_134 : grade 134 = 69 := by decide +kernel
private theorem grade_135 : grade 135 = 50 := by decide +kernel
private theorem grade_136 : grade 136 = 34 := by decide +kernel

private theorem grade_table (q : Fin 137) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 137 ≤ 1618627 := by
  change (∑ q ∈ range 137, ∑ u ∈ range (142 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 42)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 137, ∑ u ∈ range (142 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 137, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 137, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 1618627 := by decide +kernel
end Koala7000.ScalarCore
