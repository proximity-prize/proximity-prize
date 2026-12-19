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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (233 - q)

private def gradeTable : Fin 223 → ℕ
  | 0 => 163
  | 1 => 486
  | 2 => 966
  | 3 => 1600
  | 4 => 2385
  | 5 => 3318
  | 6 => 4396
  | 7 => 5616
  | 8 => 6975
  | 9 => 8470
  | 10 => 10098
  | 11 => 11856
  | 12 => 13741
  | 13 => 15750
  | 14 => 17880
  | 15 => 20128
  | 16 => 22491
  | 17 => 24966
  | 18 => 27550
  | 19 => 30240
  | 20 => 33033
  | 21 => 35926
  | 22 => 38916
  | 23 => 42000
  | 24 => 45175
  | 25 => 48438
  | 26 => 51786
  | 27 => 55216
  | 28 => 58725
  | 29 => 62310
  | 30 => 65968
  | 31 => 69696
  | 32 => 73491
  | 33 => 77220
  | 34 => 80883
  | 35 => 84481
  | 36 => 88013
  | 37 => 91480
  | 38 => 94882
  | 39 => 98093
  | 40 => 101116
  | 41 => 103955
  | 42 => 106613
  | 43 => 109093
  | 44 => 111397
  | 45 => 113529
  | 46 => 115492
  | 47 => 117289
  | 48 => 118923
  | 49 => 120397
  | 50 => 121714
  | 51 => 122877
  | 52 => 123889
  | 53 => 124753
  | 54 => 125472
  | 55 => 126049
  | 56 => 126487
  | 57 => 126789
  | 58 => 126958
  | 59 => 126997
  | 60 => 126909
  | 61 => 126697
  | 62 => 126364
  | 63 => 125913
  | 64 => 125347
  | 65 => 124669
  | 66 => 123882
  | 67 => 122989
  | 68 => 121993
  | 69 => 120897
  | 70 => 119704
  | 71 => 118417
  | 72 => 117130
  | 73 => 115843
  | 74 => 114556
  | 75 => 113269
  | 76 => 111982
  | 77 => 110695
  | 78 => 109408
  | 79 => 108121
  | 80 => 106834
  | 81 => 105547
  | 82 => 104260
  | 83 => 102973
  | 84 => 101686
  | 85 => 100399
  | 86 => 99112
  | 87 => 97825
  | 88 => 96538
  | 89 => 95251
  | 90 => 93964
  | 91 => 92677
  | 92 => 91390
  | 93 => 90103
  | 94 => 88817
  | 95 => 87532
  | 96 => 86249
  | 97 => 84968
  | 98 => 83690
  | 99 => 82415
  | 100 => 81144
  | 101 => 79877
  | 102 => 78615
  | 103 => 77355
  | 104 => 76098
  | 105 => 74847
  | 106 => 73602
  | 107 => 72364
  | 108 => 71133
  | 109 => 69908
  | 110 => 68685
  | 111 => 67470
  | 112 => 66264
  | 113 => 65067
  | 114 => 63877
  | 115 => 62690
  | 116 => 61513
  | 117 => 60347
  | 118 => 59191
  | 119 => 58036
  | 120 => 56893
  | 121 => 55762
  | 122 => 54640
  | 123 => 53522
  | 124 => 52417
  | 125 => 51326
  | 126 => 50237
  | 127 => 49160
  | 128 => 48098
  | 129 => 47042
  | 130 => 45995
  | 131 => 44964
  | 132 => 43940
  | 133 => 42925
  | 134 => 41927
  | 135 => 40935
  | 136 => 39954
  | 137 => 38991
  | 138 => 38030
  | 139 => 37085
  | 140 => 36155
  | 141 => 35229
  | 142 => 34322
  | 143 => 33422
  | 144 => 32535
  | 145 => 31665
  | 146 => 30798
  | 147 => 29952
  | 148 => 29111
  | 149 => 28286
  | 150 => 27474
  | 151 => 26671
  | 152 => 25887
  | 153 => 25106
  | 154 => 24348
  | 155 => 23592
  | 156 => 22857
  | 157 => 22128
  | 158 => 21417
  | 159 => 20715
  | 160 => 20028
  | 161 => 19352
  | 162 => 18690
  | 163 => 18040
  | 164 => 17403
  | 165 => 16778
  | 166 => 16167
  | 167 => 15567
  | 168 => 14982
  | 169 => 14406
  | 170 => 13848
  | 171 => 13296
  | 172 => 12765
  | 173 => 12236
  | 174 => 11730
  | 175 => 11227
  | 176 => 10743
  | 177 => 10268
  | 178 => 9806
  | 179 => 9360
  | 180 => 8919
  | 181 => 8499
  | 182 => 8082
  | 183 => 7682
  | 184 => 7295
  | 185 => 6915
  | 186 => 6554
  | 187 => 6197
  | 188 => 5855
  | 189 => 5529
  | 190 => 5205
  | 191 => 4899
  | 192 => 4604
  | 193 => 4315
  | 194 => 4043
  | 195 => 3780
  | 196 => 3524
  | 197 => 3284
  | 198 => 3053
  | 199 => 2828
  | 200 => 2618
  | 201 => 2420
  | 202 => 2224
  | 203 => 2042
  | 204 => 1873
  | 205 => 1708
  | 206 => 1552
  | 207 => 1408
  | 208 => 1276
  | 209 => 1144
  | 210 => 1023
  | 211 => 913
  | 212 => 813
  | 213 => 714
  | 214 => 624
  | 215 => 543
  | 216 => 471
  | 217 => 405
  | 218 => 341
  | 219 => 285
  | 220 => 236
  | 221 => 194
  | _ => 158

private theorem grade_0 : grade 0 = 163 := by decide +kernel
private theorem grade_1 : grade 1 = 486 := by decide +kernel
private theorem grade_2 : grade 2 = 966 := by decide +kernel
private theorem grade_3 : grade 3 = 1600 := by decide +kernel
private theorem grade_4 : grade 4 = 2385 := by decide +kernel
private theorem grade_5 : grade 5 = 3318 := by decide +kernel
private theorem grade_6 : grade 6 = 4396 := by decide +kernel
private theorem grade_7 : grade 7 = 5616 := by decide +kernel
private theorem grade_8 : grade 8 = 6975 := by decide +kernel
private theorem grade_9 : grade 9 = 8470 := by decide +kernel
private theorem grade_10 : grade 10 = 10098 := by decide +kernel
private theorem grade_11 : grade 11 = 11856 := by decide +kernel
private theorem grade_12 : grade 12 = 13741 := by decide +kernel
private theorem grade_13 : grade 13 = 15750 := by decide +kernel
private theorem grade_14 : grade 14 = 17880 := by decide +kernel
private theorem grade_15 : grade 15 = 20128 := by decide +kernel
private theorem grade_16 : grade 16 = 22491 := by decide +kernel
private theorem grade_17 : grade 17 = 24966 := by decide +kernel
private theorem grade_18 : grade 18 = 27550 := by decide +kernel
private theorem grade_19 : grade 19 = 30240 := by decide +kernel
private theorem grade_20 : grade 20 = 33033 := by decide +kernel
private theorem grade_21 : grade 21 = 35926 := by decide +kernel
private theorem grade_22 : grade 22 = 38916 := by decide +kernel
private theorem grade_23 : grade 23 = 42000 := by decide +kernel
private theorem grade_24 : grade 24 = 45175 := by decide +kernel
private theorem grade_25 : grade 25 = 48438 := by decide +kernel
private theorem grade_26 : grade 26 = 51786 := by decide +kernel
private theorem grade_27 : grade 27 = 55216 := by decide +kernel
private theorem grade_28 : grade 28 = 58725 := by decide +kernel
private theorem grade_29 : grade 29 = 62310 := by decide +kernel
private theorem grade_30 : grade 30 = 65968 := by decide +kernel
private theorem grade_31 : grade 31 = 69696 := by decide +kernel
private theorem grade_32 : grade 32 = 73491 := by decide +kernel
private theorem grade_33 : grade 33 = 77220 := by decide +kernel
private theorem grade_34 : grade 34 = 80883 := by decide +kernel
private theorem grade_35 : grade 35 = 84481 := by decide +kernel
private theorem grade_36 : grade 36 = 88013 := by decide +kernel
private theorem grade_37 : grade 37 = 91480 := by decide +kernel
private theorem grade_38 : grade 38 = 94882 := by decide +kernel
private theorem grade_39 : grade 39 = 98093 := by decide +kernel
private theorem grade_40 : grade 40 = 101116 := by decide +kernel
private theorem grade_41 : grade 41 = 103955 := by decide +kernel
private theorem grade_42 : grade 42 = 106613 := by decide +kernel
private theorem grade_43 : grade 43 = 109093 := by decide +kernel
private theorem grade_44 : grade 44 = 111397 := by decide +kernel
private theorem grade_45 : grade 45 = 113529 := by decide +kernel
private theorem grade_46 : grade 46 = 115492 := by decide +kernel
private theorem grade_47 : grade 47 = 117289 := by decide +kernel
private theorem grade_48 : grade 48 = 118923 := by decide +kernel
private theorem grade_49 : grade 49 = 120397 := by decide +kernel
private theorem grade_50 : grade 50 = 121714 := by decide +kernel
private theorem grade_51 : grade 51 = 122877 := by decide +kernel
private theorem grade_52 : grade 52 = 123889 := by decide +kernel
private theorem grade_53 : grade 53 = 124753 := by decide +kernel
private theorem grade_54 : grade 54 = 125472 := by decide +kernel
private theorem grade_55 : grade 55 = 126049 := by decide +kernel
private theorem grade_56 : grade 56 = 126487 := by decide +kernel
private theorem grade_57 : grade 57 = 126789 := by decide +kernel
private theorem grade_58 : grade 58 = 126958 := by decide +kernel
private theorem grade_59 : grade 59 = 126997 := by decide +kernel
private theorem grade_60 : grade 60 = 126909 := by decide +kernel
private theorem grade_61 : grade 61 = 126697 := by decide +kernel
private theorem grade_62 : grade 62 = 126364 := by decide +kernel
private theorem grade_63 : grade 63 = 125913 := by decide +kernel
private theorem grade_64 : grade 64 = 125347 := by decide +kernel
private theorem grade_65 : grade 65 = 124669 := by decide +kernel
private theorem grade_66 : grade 66 = 123882 := by decide +kernel
private theorem grade_67 : grade 67 = 122989 := by decide +kernel
private theorem grade_68 : grade 68 = 121993 := by decide +kernel
private theorem grade_69 : grade 69 = 120897 := by decide +kernel
private theorem grade_70 : grade 70 = 119704 := by decide +kernel
private theorem grade_71 : grade 71 = 118417 := by decide +kernel
private theorem grade_72 : grade 72 = 117130 := by decide +kernel
private theorem grade_73 : grade 73 = 115843 := by decide +kernel
private theorem grade_74 : grade 74 = 114556 := by decide +kernel
private theorem grade_75 : grade 75 = 113269 := by decide +kernel
private theorem grade_76 : grade 76 = 111982 := by decide +kernel
private theorem grade_77 : grade 77 = 110695 := by decide +kernel
private theorem grade_78 : grade 78 = 109408 := by decide +kernel
private theorem grade_79 : grade 79 = 108121 := by decide +kernel
private theorem grade_80 : grade 80 = 106834 := by decide +kernel
private theorem grade_81 : grade 81 = 105547 := by decide +kernel
private theorem grade_82 : grade 82 = 104260 := by decide +kernel
private theorem grade_83 : grade 83 = 102973 := by decide +kernel
private theorem grade_84 : grade 84 = 101686 := by decide +kernel
private theorem grade_85 : grade 85 = 100399 := by decide +kernel
private theorem grade_86 : grade 86 = 99112 := by decide +kernel
private theorem grade_87 : grade 87 = 97825 := by decide +kernel
private theorem grade_88 : grade 88 = 96538 := by decide +kernel
private theorem grade_89 : grade 89 = 95251 := by decide +kernel
private theorem grade_90 : grade 90 = 93964 := by decide +kernel
private theorem grade_91 : grade 91 = 92677 := by decide +kernel
private theorem grade_92 : grade 92 = 91390 := by decide +kernel
private theorem grade_93 : grade 93 = 90103 := by decide +kernel
private theorem grade_94 : grade 94 = 88817 := by decide +kernel
private theorem grade_95 : grade 95 = 87532 := by decide +kernel
private theorem grade_96 : grade 96 = 86249 := by decide +kernel
private theorem grade_97 : grade 97 = 84968 := by decide +kernel
private theorem grade_98 : grade 98 = 83690 := by decide +kernel
private theorem grade_99 : grade 99 = 82415 := by decide +kernel
private theorem grade_100 : grade 100 = 81144 := by decide +kernel
private theorem grade_101 : grade 101 = 79877 := by decide +kernel
private theorem grade_102 : grade 102 = 78615 := by decide +kernel
private theorem grade_103 : grade 103 = 77355 := by decide +kernel
private theorem grade_104 : grade 104 = 76098 := by decide +kernel
private theorem grade_105 : grade 105 = 74847 := by decide +kernel
private theorem grade_106 : grade 106 = 73602 := by decide +kernel
private theorem grade_107 : grade 107 = 72364 := by decide +kernel
private theorem grade_108 : grade 108 = 71133 := by decide +kernel
private theorem grade_109 : grade 109 = 69908 := by decide +kernel
private theorem grade_110 : grade 110 = 68685 := by decide +kernel
private theorem grade_111 : grade 111 = 67470 := by decide +kernel
private theorem grade_112 : grade 112 = 66264 := by decide +kernel
private theorem grade_113 : grade 113 = 65067 := by decide +kernel
private theorem grade_114 : grade 114 = 63877 := by decide +kernel
private theorem grade_115 : grade 115 = 62690 := by decide +kernel
private theorem grade_116 : grade 116 = 61513 := by decide +kernel
private theorem grade_117 : grade 117 = 60347 := by decide +kernel
private theorem grade_118 : grade 118 = 59191 := by decide +kernel
private theorem grade_119 : grade 119 = 58036 := by decide +kernel
private theorem grade_120 : grade 120 = 56893 := by decide +kernel
private theorem grade_121 : grade 121 = 55762 := by decide +kernel
private theorem grade_122 : grade 122 = 54640 := by decide +kernel
private theorem grade_123 : grade 123 = 53522 := by decide +kernel
private theorem grade_124 : grade 124 = 52417 := by decide +kernel
private theorem grade_125 : grade 125 = 51326 := by decide +kernel
private theorem grade_126 : grade 126 = 50237 := by decide +kernel
private theorem grade_127 : grade 127 = 49160 := by decide +kernel
private theorem grade_128 : grade 128 = 48098 := by decide +kernel
private theorem grade_129 : grade 129 = 47042 := by decide +kernel
private theorem grade_130 : grade 130 = 45995 := by decide +kernel
private theorem grade_131 : grade 131 = 44964 := by decide +kernel
private theorem grade_132 : grade 132 = 43940 := by decide +kernel
private theorem grade_133 : grade 133 = 42925 := by decide +kernel
private theorem grade_134 : grade 134 = 41927 := by decide +kernel
private theorem grade_135 : grade 135 = 40935 := by decide +kernel
private theorem grade_136 : grade 136 = 39954 := by decide +kernel
private theorem grade_137 : grade 137 = 38991 := by decide +kernel
private theorem grade_138 : grade 138 = 38030 := by decide +kernel
private theorem grade_139 : grade 139 = 37085 := by decide +kernel
private theorem grade_140 : grade 140 = 36155 := by decide +kernel
private theorem grade_141 : grade 141 = 35229 := by decide +kernel
private theorem grade_142 : grade 142 = 34322 := by decide +kernel
private theorem grade_143 : grade 143 = 33422 := by decide +kernel
private theorem grade_144 : grade 144 = 32535 := by decide +kernel
private theorem grade_145 : grade 145 = 31665 := by decide +kernel
private theorem grade_146 : grade 146 = 30798 := by decide +kernel
private theorem grade_147 : grade 147 = 29952 := by decide +kernel
private theorem grade_148 : grade 148 = 29111 := by decide +kernel
private theorem grade_149 : grade 149 = 28286 := by decide +kernel
private theorem grade_150 : grade 150 = 27474 := by decide +kernel
private theorem grade_151 : grade 151 = 26671 := by decide +kernel
private theorem grade_152 : grade 152 = 25887 := by decide +kernel
private theorem grade_153 : grade 153 = 25106 := by decide +kernel
private theorem grade_154 : grade 154 = 24348 := by decide +kernel
private theorem grade_155 : grade 155 = 23592 := by decide +kernel
private theorem grade_156 : grade 156 = 22857 := by decide +kernel
private theorem grade_157 : grade 157 = 22128 := by decide +kernel
private theorem grade_158 : grade 158 = 21417 := by decide +kernel
private theorem grade_159 : grade 159 = 20715 := by decide +kernel
private theorem grade_160 : grade 160 = 20028 := by decide +kernel
private theorem grade_161 : grade 161 = 19352 := by decide +kernel
private theorem grade_162 : grade 162 = 18690 := by decide +kernel
private theorem grade_163 : grade 163 = 18040 := by decide +kernel
private theorem grade_164 : grade 164 = 17403 := by decide +kernel
private theorem grade_165 : grade 165 = 16778 := by decide +kernel
private theorem grade_166 : grade 166 = 16167 := by decide +kernel
private theorem grade_167 : grade 167 = 15567 := by decide +kernel
private theorem grade_168 : grade 168 = 14982 := by decide +kernel
private theorem grade_169 : grade 169 = 14406 := by decide +kernel
private theorem grade_170 : grade 170 = 13848 := by decide +kernel
private theorem grade_171 : grade 171 = 13296 := by decide +kernel
private theorem grade_172 : grade 172 = 12765 := by decide +kernel
private theorem grade_173 : grade 173 = 12236 := by decide +kernel
private theorem grade_174 : grade 174 = 11730 := by decide +kernel
private theorem grade_175 : grade 175 = 11227 := by decide +kernel
private theorem grade_176 : grade 176 = 10743 := by decide +kernel
private theorem grade_177 : grade 177 = 10268 := by decide +kernel
private theorem grade_178 : grade 178 = 9806 := by decide +kernel
private theorem grade_179 : grade 179 = 9360 := by decide +kernel
private theorem grade_180 : grade 180 = 8919 := by decide +kernel
private theorem grade_181 : grade 181 = 8499 := by decide +kernel
private theorem grade_182 : grade 182 = 8082 := by decide +kernel
private theorem grade_183 : grade 183 = 7682 := by decide +kernel
private theorem grade_184 : grade 184 = 7295 := by decide +kernel
private theorem grade_185 : grade 185 = 6915 := by decide +kernel
private theorem grade_186 : grade 186 = 6554 := by decide +kernel
private theorem grade_187 : grade 187 = 6197 := by decide +kernel
private theorem grade_188 : grade 188 = 5855 := by decide +kernel
private theorem grade_189 : grade 189 = 5529 := by decide +kernel
private theorem grade_190 : grade 190 = 5205 := by decide +kernel
private theorem grade_191 : grade 191 = 4899 := by decide +kernel
private theorem grade_192 : grade 192 = 4604 := by decide +kernel
private theorem grade_193 : grade 193 = 4315 := by decide +kernel
private theorem grade_194 : grade 194 = 4043 := by decide +kernel
private theorem grade_195 : grade 195 = 3780 := by decide +kernel
private theorem grade_196 : grade 196 = 3524 := by decide +kernel
private theorem grade_197 : grade 197 = 3284 := by decide +kernel
private theorem grade_198 : grade 198 = 3053 := by decide +kernel
private theorem grade_199 : grade 199 = 2828 := by decide +kernel
private theorem grade_200 : grade 200 = 2618 := by decide +kernel
private theorem grade_201 : grade 201 = 2420 := by decide +kernel
private theorem grade_202 : grade 202 = 2224 := by decide +kernel
private theorem grade_203 : grade 203 = 2042 := by decide +kernel
private theorem grade_204 : grade 204 = 1873 := by decide +kernel
private theorem grade_205 : grade 205 = 1708 := by decide +kernel
private theorem grade_206 : grade 206 = 1552 := by decide +kernel
private theorem grade_207 : grade 207 = 1408 := by decide +kernel
private theorem grade_208 : grade 208 = 1276 := by decide +kernel
private theorem grade_209 : grade 209 = 1144 := by decide +kernel
private theorem grade_210 : grade 210 = 1023 := by decide +kernel
private theorem grade_211 : grade 211 = 913 := by decide +kernel
private theorem grade_212 : grade 212 = 813 := by decide +kernel
private theorem grade_213 : grade 213 = 714 := by decide +kernel
private theorem grade_214 : grade 214 = 624 := by decide +kernel
private theorem grade_215 : grade 215 = 543 := by decide +kernel
private theorem grade_216 : grade 216 = 471 := by decide +kernel
private theorem grade_217 : grade 217 = 405 := by decide +kernel
private theorem grade_218 : grade 218 = 341 := by decide +kernel
private theorem grade_219 : grade 219 = 285 := by decide +kernel
private theorem grade_220 : grade 220 = 236 := by decide +kernel
private theorem grade_221 : grade 221 = 194 := by decide +kernel
private theorem grade_222 : grade 222 = 158 := by decide +kernel

private theorem grade_table (q : Fin 223) : grade q.val = gradeTable q := by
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
  · exact grade_200
  · exact grade_201
  · exact grade_202
  · exact grade_203
  · exact grade_204
  · exact grade_205
  · exact grade_206
  · exact grade_207
  · exact grade_208
  · exact grade_209
  · exact grade_210
  · exact grade_211
  · exact grade_212
  · exact grade_213
  · exact grade_214
  · exact grade_215
  · exact grade_216
  · exact grade_217
  · exact grade_218
  · exact grade_219
  · exact grade_220
  · exact grade_221
  · exact grade_222

theorem prefix_bound : CJ0.prefixRank source 223 ≤ 11477946 := by
  change (∑ q ∈ range 223, ∑ u ∈ range (233 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 70)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 223, ∑ u ∈ range (233 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 223, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 223, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 11477946 := by decide +kernel
end Koala7000.ScalarCore
