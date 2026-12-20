import ProximityPrize.SubmissionLower.SmallKernel7000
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


private def threshold (q u : ℕ) : ℕ := max 1 (220 - q - 3*u)


private def hallAllowance (q u : ℕ) : ℕ :=
  if 146 ≤ q ∧ u ≤ 24 then min (nominalCut q u) (coverPrice q u (threshold q u))
  else nominalCut q u

private theorem rank_le_hallAllowance (q u : ℕ) :
    (packetCut q u).rank ≤ hallAllowance q u := by
  unfold hallAllowance
  split
  · exact le_min (rank_le_nominal_cut q u) (rank_le_coverPrice q u _ (by unfold threshold; omega))
  · exact rank_le_nominal_cut q u

private def allowance (q u : ℕ) : ℕ :=
  if 91 ≤ q ∧ q ≤ 178 ∧ 155 ≤ q+u ∧ q+u ≤ 184 then
    min (hallAllowance q u) (colsCut q u - Koala7000.SmallKernel.kernelFloor q u)
  else hallAllowance q u

private theorem rank_le_allowance (q u : ℕ) (hq : q ≤ 211) :
    (blockMatrix source q ((u : ℤ) - 67)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact le_min ((block_rank_le_cut q u).trans (rank_le_hallAllowance q u))
      (Koala7000.SmallKernel.rank_le_kernel_floor (q := q) (u := u) hq)
  · exact (block_rank_le_cut q u).trans (rank_le_hallAllowance q u)

private def grade (q : ℕ) : ℕ := total (allowance q) (222 - q)

private def gradeTable : Fin 212 → ℕ
  | 0 => 155
  | 1 => 462
  | 2 => 918
  | 3 => 1520
  | 4 => 2265
  | 5 => 3150
  | 6 => 4172
  | 7 => 5328
  | 8 => 6615
  | 9 => 8030
  | 10 => 9570
  | 11 => 11232
  | 12 => 13013
  | 13 => 14910
  | 14 => 16920
  | 15 => 19040
  | 16 => 21267
  | 17 => 23598
  | 18 => 26030
  | 19 => 28560
  | 20 => 31185
  | 21 => 33902
  | 22 => 36708
  | 23 => 39600
  | 24 => 42575
  | 25 => 45630
  | 26 => 48762
  | 27 => 51968
  | 28 => 55245
  | 29 => 58590
  | 30 => 62000
  | 31 => 65472
  | 32 => 69003
  | 33 => 72468
  | 34 => 75867
  | 35 => 79201
  | 36 => 82349
  | 37 => 85315
  | 38 => 88102
  | 39 => 90713
  | 40 => 93151
  | 41 => 95419
  | 42 => 97520
  | 43 => 99457
  | 44 => 101233
  | 45 => 102851
  | 46 => 104314
  | 47 => 105625
  | 48 => 106787
  | 49 => 107803
  | 50 => 108676
  | 51 => 109409
  | 52 => 110005
  | 53 => 110467
  | 54 => 110798
  | 55 => 111001
  | 56 => 111079
  | 57 => 111035
  | 58 => 110872
  | 59 => 110593
  | 60 => 110201
  | 61 => 109699
  | 62 => 109090
  | 63 => 108377
  | 64 => 107563
  | 65 => 106651
  | 66 => 105644
  | 67 => 104545
  | 68 => 103357
  | 69 => 102169
  | 70 => 100981
  | 71 => 99793
  | 72 => 98605
  | 73 => 97417
  | 74 => 96229
  | 75 => 95041
  | 76 => 93853
  | 77 => 92665
  | 78 => 91477
  | 79 => 90289
  | 80 => 89101
  | 81 => 87913
  | 82 => 86725
  | 83 => 85537
  | 84 => 84349
  | 85 => 83161
  | 86 => 81973
  | 87 => 80785
  | 88 => 79597
  | 89 => 78410
  | 90 => 77224
  | 91 => 76039
  | 92 => 74856
  | 93 => 73675
  | 94 => 72496
  | 95 => 71320
  | 96 => 70147
  | 97 => 68977
  | 98 => 67811
  | 99 => 66649
  | 100 => 65491
  | 101 => 64338
  | 102 => 63190
  | 103 => 62047
  | 104 => 60910
  | 105 => 59779
  | 106 => 58654
  | 107 => 57536
  | 108 => 56425
  | 109 => 55321
  | 110 => 54225
  | 111 => 53137
  | 112 => 52057
  | 113 => 50986
  | 114 => 49924
  | 115 => 48871
  | 116 => 47828
  | 117 => 46795
  | 118 => 45772
  | 119 => 44760
  | 120 => 43759
  | 121 => 42768
  | 122 => 41789
  | 123 => 40822
  | 124 => 39865
  | 125 => 38921
  | 126 => 37987
  | 127 => 37066
  | 128 => 36155
  | 129 => 35257
  | 130 => 34369
  | 131 => 33494
  | 132 => 32629
  | 133 => 31777
  | 134 => 30935
  | 135 => 30106
  | 136 => 29287
  | 137 => 28481
  | 138 => 27685
  | 139 => 26902
  | 140 => 26129
  | 141 => 25369
  | 142 => 24619
  | 143 => 23882
  | 144 => 23155
  | 145 => 22441
  | 146 => 21737
  | 147 => 21046
  | 148 => 20365
  | 149 => 19697
  | 150 => 19039
  | 151 => 18394
  | 152 => 17759
  | 153 => 17137
  | 154 => 16525
  | 155 => 15926
  | 156 => 15337
  | 157 => 14761
  | 158 => 14195
  | 159 => 13642
  | 160 => 13099
  | 161 => 12569
  | 162 => 12049
  | 163 => 11542
  | 164 => 11045
  | 165 => 10561
  | 166 => 10087
  | 167 => 9626
  | 168 => 9175
  | 169 => 8737
  | 170 => 8309
  | 171 => 7894
  | 172 => 7489
  | 173 => 7097
  | 174 => 6715
  | 175 => 6346
  | 176 => 5987
  | 177 => 5641
  | 178 => 5305
  | 179 => 4982
  | 180 => 4669
  | 181 => 4369
  | 182 => 4079
  | 183 => 3802
  | 184 => 3535
  | 185 => 3281
  | 186 => 3037
  | 187 => 2806
  | 188 => 2585
  | 189 => 2376
  | 190 => 2178
  | 191 => 1991
  | 192 => 1815
  | 193 => 1650
  | 194 => 1495
  | 195 => 1350
  | 196 => 1215
  | 197 => 1089
  | 198 => 972
  | 199 => 864
  | 200 => 764
  | 201 => 672
  | 202 => 588
  | 203 => 511
  | 204 => 441
  | 205 => 378
  | 206 => 321
  | 207 => 270
  | 208 => 225
  | 209 => 185
  | 210 => 150
  | _ => 120

private theorem grade_0 : grade 0 = 155 := by decide +kernel
private theorem grade_1 : grade 1 = 462 := by decide +kernel
private theorem grade_2 : grade 2 = 918 := by decide +kernel
private theorem grade_3 : grade 3 = 1520 := by decide +kernel
private theorem grade_4 : grade 4 = 2265 := by decide +kernel
private theorem grade_5 : grade 5 = 3150 := by decide +kernel
private theorem grade_6 : grade 6 = 4172 := by decide +kernel
private theorem grade_7 : grade 7 = 5328 := by decide +kernel
private theorem grade_8 : grade 8 = 6615 := by decide +kernel
private theorem grade_9 : grade 9 = 8030 := by decide +kernel
private theorem grade_10 : grade 10 = 9570 := by decide +kernel
private theorem grade_11 : grade 11 = 11232 := by decide +kernel
private theorem grade_12 : grade 12 = 13013 := by decide +kernel
private theorem grade_13 : grade 13 = 14910 := by decide +kernel
private theorem grade_14 : grade 14 = 16920 := by decide +kernel
private theorem grade_15 : grade 15 = 19040 := by decide +kernel
private theorem grade_16 : grade 16 = 21267 := by decide +kernel
private theorem grade_17 : grade 17 = 23598 := by decide +kernel
private theorem grade_18 : grade 18 = 26030 := by decide +kernel
private theorem grade_19 : grade 19 = 28560 := by decide +kernel
private theorem grade_20 : grade 20 = 31185 := by decide +kernel
private theorem grade_21 : grade 21 = 33902 := by decide +kernel
private theorem grade_22 : grade 22 = 36708 := by decide +kernel
private theorem grade_23 : grade 23 = 39600 := by decide +kernel
private theorem grade_24 : grade 24 = 42575 := by decide +kernel
private theorem grade_25 : grade 25 = 45630 := by decide +kernel
private theorem grade_26 : grade 26 = 48762 := by decide +kernel
private theorem grade_27 : grade 27 = 51968 := by decide +kernel
private theorem grade_28 : grade 28 = 55245 := by decide +kernel
private theorem grade_29 : grade 29 = 58590 := by decide +kernel
private theorem grade_30 : grade 30 = 62000 := by decide +kernel
private theorem grade_31 : grade 31 = 65472 := by decide +kernel
private theorem grade_32 : grade 32 = 69003 := by decide +kernel
private theorem grade_33 : grade 33 = 72468 := by decide +kernel
private theorem grade_34 : grade 34 = 75867 := by decide +kernel
private theorem grade_35 : grade 35 = 79201 := by decide +kernel
private theorem grade_36 : grade 36 = 82349 := by decide +kernel
private theorem grade_37 : grade 37 = 85315 := by decide +kernel
private theorem grade_38 : grade 38 = 88102 := by decide +kernel
private theorem grade_39 : grade 39 = 90713 := by decide +kernel
private theorem grade_40 : grade 40 = 93151 := by decide +kernel
private theorem grade_41 : grade 41 = 95419 := by decide +kernel
private theorem grade_42 : grade 42 = 97520 := by decide +kernel
private theorem grade_43 : grade 43 = 99457 := by decide +kernel
private theorem grade_44 : grade 44 = 101233 := by decide +kernel
private theorem grade_45 : grade 45 = 102851 := by decide +kernel
private theorem grade_46 : grade 46 = 104314 := by decide +kernel
private theorem grade_47 : grade 47 = 105625 := by decide +kernel
private theorem grade_48 : grade 48 = 106787 := by decide +kernel
private theorem grade_49 : grade 49 = 107803 := by decide +kernel
private theorem grade_50 : grade 50 = 108676 := by decide +kernel
private theorem grade_51 : grade 51 = 109409 := by decide +kernel
private theorem grade_52 : grade 52 = 110005 := by decide +kernel
private theorem grade_53 : grade 53 = 110467 := by decide +kernel
private theorem grade_54 : grade 54 = 110798 := by decide +kernel
private theorem grade_55 : grade 55 = 111001 := by decide +kernel
private theorem grade_56 : grade 56 = 111079 := by decide +kernel
private theorem grade_57 : grade 57 = 111035 := by decide +kernel
private theorem grade_58 : grade 58 = 110872 := by decide +kernel
private theorem grade_59 : grade 59 = 110593 := by decide +kernel
private theorem grade_60 : grade 60 = 110201 := by decide +kernel
private theorem grade_61 : grade 61 = 109699 := by decide +kernel
private theorem grade_62 : grade 62 = 109090 := by decide +kernel
private theorem grade_63 : grade 63 = 108377 := by decide +kernel
private theorem grade_64 : grade 64 = 107563 := by decide +kernel
private theorem grade_65 : grade 65 = 106651 := by decide +kernel
private theorem grade_66 : grade 66 = 105644 := by decide +kernel
private theorem grade_67 : grade 67 = 104545 := by decide +kernel
private theorem grade_68 : grade 68 = 103357 := by decide +kernel
private theorem grade_69 : grade 69 = 102169 := by decide +kernel
private theorem grade_70 : grade 70 = 100981 := by decide +kernel
private theorem grade_71 : grade 71 = 99793 := by decide +kernel
private theorem grade_72 : grade 72 = 98605 := by decide +kernel
private theorem grade_73 : grade 73 = 97417 := by decide +kernel
private theorem grade_74 : grade 74 = 96229 := by decide +kernel
private theorem grade_75 : grade 75 = 95041 := by decide +kernel
private theorem grade_76 : grade 76 = 93853 := by decide +kernel
private theorem grade_77 : grade 77 = 92665 := by decide +kernel
private theorem grade_78 : grade 78 = 91477 := by decide +kernel
private theorem grade_79 : grade 79 = 90289 := by decide +kernel
private theorem grade_80 : grade 80 = 89101 := by decide +kernel
private theorem grade_81 : grade 81 = 87913 := by decide +kernel
private theorem grade_82 : grade 82 = 86725 := by decide +kernel
private theorem grade_83 : grade 83 = 85537 := by decide +kernel
private theorem grade_84 : grade 84 = 84349 := by decide +kernel
private theorem grade_85 : grade 85 = 83161 := by decide +kernel
private theorem grade_86 : grade 86 = 81973 := by decide +kernel
private theorem grade_87 : grade 87 = 80785 := by decide +kernel
private theorem grade_88 : grade 88 = 79597 := by decide +kernel
private theorem grade_89 : grade 89 = 78410 := by decide +kernel
private theorem grade_90 : grade 90 = 77224 := by decide +kernel
private theorem grade_91 : grade 91 = 76039 := by decide +kernel
private theorem grade_92 : grade 92 = 74856 := by decide +kernel
private theorem grade_93 : grade 93 = 73675 := by decide +kernel
private theorem grade_94 : grade 94 = 72496 := by decide +kernel
private theorem grade_95 : grade 95 = 71320 := by decide +kernel
private theorem grade_96 : grade 96 = 70147 := by decide +kernel
private theorem grade_97 : grade 97 = 68977 := by decide +kernel
private theorem grade_98 : grade 98 = 67811 := by decide +kernel
private theorem grade_99 : grade 99 = 66649 := by decide +kernel
private theorem grade_100 : grade 100 = 65491 := by decide +kernel
private theorem grade_101 : grade 101 = 64338 := by decide +kernel
private theorem grade_102 : grade 102 = 63190 := by decide +kernel
private theorem grade_103 : grade 103 = 62047 := by decide +kernel
private theorem grade_104 : grade 104 = 60910 := by decide +kernel
private theorem grade_105 : grade 105 = 59779 := by decide +kernel
private theorem grade_106 : grade 106 = 58654 := by decide +kernel
private theorem grade_107 : grade 107 = 57536 := by decide +kernel
private theorem grade_108 : grade 108 = 56425 := by decide +kernel
private theorem grade_109 : grade 109 = 55321 := by decide +kernel
private theorem grade_110 : grade 110 = 54225 := by decide +kernel
private theorem grade_111 : grade 111 = 53137 := by decide +kernel
private theorem grade_112 : grade 112 = 52057 := by decide +kernel
private theorem grade_113 : grade 113 = 50986 := by decide +kernel
private theorem grade_114 : grade 114 = 49924 := by decide +kernel
private theorem grade_115 : grade 115 = 48871 := by decide +kernel
private theorem grade_116 : grade 116 = 47828 := by decide +kernel
private theorem grade_117 : grade 117 = 46795 := by decide +kernel
private theorem grade_118 : grade 118 = 45772 := by decide +kernel
private theorem grade_119 : grade 119 = 44760 := by decide +kernel
private theorem grade_120 : grade 120 = 43759 := by decide +kernel
private theorem grade_121 : grade 121 = 42768 := by decide +kernel
private theorem grade_122 : grade 122 = 41789 := by decide +kernel
private theorem grade_123 : grade 123 = 40822 := by decide +kernel
private theorem grade_124 : grade 124 = 39865 := by decide +kernel
private theorem grade_125 : grade 125 = 38921 := by decide +kernel
private theorem grade_126 : grade 126 = 37987 := by decide +kernel
private theorem grade_127 : grade 127 = 37066 := by decide +kernel
private theorem grade_128 : grade 128 = 36155 := by decide +kernel
private theorem grade_129 : grade 129 = 35257 := by decide +kernel
private theorem grade_130 : grade 130 = 34369 := by decide +kernel
private theorem grade_131 : grade 131 = 33494 := by decide +kernel
private theorem grade_132 : grade 132 = 32629 := by decide +kernel
private theorem grade_133 : grade 133 = 31777 := by decide +kernel
private theorem grade_134 : grade 134 = 30935 := by decide +kernel
private theorem grade_135 : grade 135 = 30106 := by decide +kernel
private theorem grade_136 : grade 136 = 29287 := by decide +kernel
private theorem grade_137 : grade 137 = 28481 := by decide +kernel
private theorem grade_138 : grade 138 = 27685 := by decide +kernel
private theorem grade_139 : grade 139 = 26902 := by decide +kernel
private theorem grade_140 : grade 140 = 26129 := by decide +kernel
private theorem grade_141 : grade 141 = 25369 := by decide +kernel
private theorem grade_142 : grade 142 = 24619 := by decide +kernel
private theorem grade_143 : grade 143 = 23882 := by decide +kernel
private theorem grade_144 : grade 144 = 23155 := by decide +kernel
private theorem grade_145 : grade 145 = 22441 := by decide +kernel
private theorem grade_146 : grade 146 = 21737 := by decide +kernel
private theorem grade_147 : grade 147 = 21046 := by decide +kernel
private theorem grade_148 : grade 148 = 20365 := by decide +kernel
private theorem grade_149 : grade 149 = 19697 := by decide +kernel
private theorem grade_150 : grade 150 = 19039 := by decide +kernel
private theorem grade_151 : grade 151 = 18394 := by decide +kernel
private theorem grade_152 : grade 152 = 17759 := by decide +kernel
private theorem grade_153 : grade 153 = 17137 := by decide +kernel
private theorem grade_154 : grade 154 = 16525 := by decide +kernel
private theorem grade_155 : grade 155 = 15926 := by decide +kernel
private theorem grade_156 : grade 156 = 15337 := by decide +kernel
private theorem grade_157 : grade 157 = 14761 := by decide +kernel
private theorem grade_158 : grade 158 = 14195 := by decide +kernel
private theorem grade_159 : grade 159 = 13642 := by decide +kernel
private theorem grade_160 : grade 160 = 13099 := by decide +kernel
private theorem grade_161 : grade 161 = 12569 := by decide +kernel
private theorem grade_162 : grade 162 = 12049 := by decide +kernel
private theorem grade_163 : grade 163 = 11542 := by decide +kernel
private theorem grade_164 : grade 164 = 11045 := by decide +kernel
private theorem grade_165 : grade 165 = 10561 := by decide +kernel
private theorem grade_166 : grade 166 = 10087 := by decide +kernel
private theorem grade_167 : grade 167 = 9626 := by decide +kernel
private theorem grade_168 : grade 168 = 9175 := by decide +kernel
private theorem grade_169 : grade 169 = 8737 := by decide +kernel
private theorem grade_170 : grade 170 = 8309 := by decide +kernel
private theorem grade_171 : grade 171 = 7894 := by decide +kernel
private theorem grade_172 : grade 172 = 7489 := by decide +kernel
private theorem grade_173 : grade 173 = 7097 := by decide +kernel
private theorem grade_174 : grade 174 = 6715 := by decide +kernel
private theorem grade_175 : grade 175 = 6346 := by decide +kernel
private theorem grade_176 : grade 176 = 5987 := by decide +kernel
private theorem grade_177 : grade 177 = 5641 := by decide +kernel
private theorem grade_178 : grade 178 = 5305 := by decide +kernel
private theorem grade_179 : grade 179 = 4982 := by decide +kernel
private theorem grade_180 : grade 180 = 4669 := by decide +kernel
private theorem grade_181 : grade 181 = 4369 := by decide +kernel
private theorem grade_182 : grade 182 = 4079 := by decide +kernel
private theorem grade_183 : grade 183 = 3802 := by decide +kernel
private theorem grade_184 : grade 184 = 3535 := by decide +kernel
private theorem grade_185 : grade 185 = 3281 := by decide +kernel
private theorem grade_186 : grade 186 = 3037 := by decide +kernel
private theorem grade_187 : grade 187 = 2806 := by decide +kernel
private theorem grade_188 : grade 188 = 2585 := by decide +kernel
private theorem grade_189 : grade 189 = 2376 := by decide +kernel
private theorem grade_190 : grade 190 = 2178 := by decide +kernel
private theorem grade_191 : grade 191 = 1991 := by decide +kernel
private theorem grade_192 : grade 192 = 1815 := by decide +kernel
private theorem grade_193 : grade 193 = 1650 := by decide +kernel
private theorem grade_194 : grade 194 = 1495 := by decide +kernel
private theorem grade_195 : grade 195 = 1350 := by decide +kernel
private theorem grade_196 : grade 196 = 1215 := by decide +kernel
private theorem grade_197 : grade 197 = 1089 := by decide +kernel
private theorem grade_198 : grade 198 = 972 := by decide +kernel
private theorem grade_199 : grade 199 = 864 := by decide +kernel
private theorem grade_200 : grade 200 = 764 := by decide +kernel
private theorem grade_201 : grade 201 = 672 := by decide +kernel
private theorem grade_202 : grade 202 = 588 := by decide +kernel
private theorem grade_203 : grade 203 = 511 := by decide +kernel
private theorem grade_204 : grade 204 = 441 := by decide +kernel
private theorem grade_205 : grade 205 = 378 := by decide +kernel
private theorem grade_206 : grade 206 = 321 := by decide +kernel
private theorem grade_207 : grade 207 = 270 := by decide +kernel
private theorem grade_208 : grade 208 = 225 := by decide +kernel
private theorem grade_209 : grade 209 = 185 := by decide +kernel
private theorem grade_210 : grade 210 = 150 := by decide +kernel
private theorem grade_211 : grade 211 = 120 := by decide +kernel

private theorem grade_table (q : Fin 212) : grade q.val = gradeTable q := by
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

theorem prefix_bound : CJ0.prefixRank source 212 ≤ 9547189 := by
  change (∑ q ∈ range 212, ∑ u ∈ range (222 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 67)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 212, ∑ u ∈ range (222 - q), allowance q u :=
      Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun u _ =>
        rank_le_allowance q u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
    _ = ∑ q : Fin 212, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 212, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 9547189 := by decide +kernel
end Koala7000.ScalarCore
