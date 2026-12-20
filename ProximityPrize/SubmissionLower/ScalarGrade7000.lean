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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (302 - q)

private def gradeTable : Fin 288 → ℕ
  | 0 => 211
  | 1 => 630
  | 2 => 1254
  | 3 => 2080
  | 4 => 3105
  | 5 => 4326
  | 6 => 5740
  | 7 => 7344
  | 8 => 9135
  | 9 => 11110
  | 10 => 13266
  | 11 => 15600
  | 12 => 18109
  | 13 => 20790
  | 14 => 23640
  | 15 => 26656
  | 16 => 29835
  | 17 => 33174
  | 18 => 36670
  | 19 => 40320
  | 20 => 44121
  | 21 => 48070
  | 22 => 52164
  | 23 => 56400
  | 24 => 60775
  | 25 => 65286
  | 26 => 69930
  | 27 => 74704
  | 28 => 79605
  | 29 => 84630
  | 30 => 89776
  | 31 => 95040
  | 32 => 100419
  | 33 => 105910
  | 34 => 111510
  | 35 => 117216
  | 36 => 123025
  | 37 => 128934
  | 38 => 134940
  | 39 => 141040
  | 40 => 147231
  | 41 => 153510
  | 42 => 159705
  | 43 => 165816
  | 44 => 171844
  | 45 => 177788
  | 46 => 183649
  | 47 => 189427
  | 48 => 195122
  | 49 => 200735
  | 50 => 206264
  | 51 => 211549
  | 52 => 216590
  | 53 => 221393
  | 54 => 225961
  | 55 => 230296
  | 56 => 234401
  | 57 => 238280
  | 58 => 241936
  | 59 => 245372
  | 60 => 248591
  | 61 => 251596
  | 62 => 254390
  | 63 => 256976
  | 64 => 259357
  | 65 => 261536
  | 66 => 263515
  | 67 => 265298
  | 68 => 266888
  | 69 => 268288
  | 70 => 269501
  | 71 => 270530
  | 72 => 271378
  | 73 => 272048
  | 74 => 272543
  | 75 => 272866
  | 76 => 273020
  | 77 => 273008
  | 78 => 272833
  | 79 => 272498
  | 80 => 272006
  | 81 => 271360
  | 82 => 270563
  | 83 => 269618
  | 84 => 268528
  | 85 => 267296
  | 86 => 265925
  | 87 => 264418
  | 88 => 262778
  | 89 => 261008
  | 90 => 259111
  | 91 => 257090
  | 92 => 254948
  | 93 => 252806
  | 94 => 250664
  | 95 => 248522
  | 96 => 246380
  | 97 => 244238
  | 98 => 242096
  | 99 => 239954
  | 100 => 237812
  | 101 => 235670
  | 102 => 233528
  | 103 => 231386
  | 104 => 229244
  | 105 => 227102
  | 106 => 224960
  | 107 => 222818
  | 108 => 220676
  | 109 => 218534
  | 110 => 216392
  | 111 => 214250
  | 112 => 212108
  | 113 => 209966
  | 114 => 207824
  | 115 => 205682
  | 116 => 203540
  | 117 => 201398
  | 118 => 199256
  | 119 => 197114
  | 120 => 194972
  | 121 => 192831
  | 122 => 190691
  | 123 => 188553
  | 124 => 186417
  | 125 => 184284
  | 126 => 182154
  | 127 => 180028
  | 128 => 177906
  | 129 => 175789
  | 130 => 173673
  | 131 => 171561
  | 132 => 169455
  | 133 => 167355
  | 134 => 165262
  | 135 => 163176
  | 136 => 161098
  | 137 => 159028
  | 138 => 156958
  | 139 => 154897
  | 140 => 152845
  | 141 => 150803
  | 142 => 148771
  | 143 => 146746
  | 144 => 144725
  | 145 => 142715
  | 146 => 140717
  | 147 => 138731
  | 148 => 136751
  | 149 => 134778
  | 150 => 132818
  | 151 => 130872
  | 152 => 128936
  | 153 => 127004
  | 154 => 125087
  | 155 => 123185
  | 156 => 121293
  | 157 => 119407
  | 158 => 117537
  | 159 => 115684
  | 160 => 113835
  | 161 => 111999
  | 162 => 110181
  | 163 => 108375
  | 164 => 106575
  | 165 => 104794
  | 166 => 103030
  | 167 => 101268
  | 168 => 99526
  | 169 => 97804
  | 170 => 96082
  | 171 => 94381
  | 172 => 92700
  | 173 => 91020
  | 174 => 89362
  | 175 => 87722
  | 176 => 86086
  | 177 => 84473
  | 178 => 82873
  | 179 => 81283
  | 180 => 79717
  | 181 => 78157
  | 182 => 76615
  | 183 => 75094
  | 184 => 73577
  | 185 => 72085
  | 186 => 70603
  | 187 => 69137
  | 188 => 67693
  | 189 => 66253
  | 190 => 64840
  | 191 => 63434
  | 192 => 62048
  | 193 => 60679
  | 194 => 59321
  | 195 => 57989
  | 196 => 56659
  | 197 => 55358
  | 198 => 54062
  | 199 => 52790
  | 200 => 51530
  | 201 => 50288
  | 202 => 49063
  | 203 => 47851
  | 204 => 46661
  | 205 => 45480
  | 206 => 44324
  | 207 => 43174
  | 208 => 42052
  | 209 => 40934
  | 210 => 39845
  | 211 => 38759
  | 212 => 37703
  | 213 => 36650
  | 214 => 35626
  | 215 => 34606
  | 216 => 33614
  | 217 => 32628
  | 218 => 31667
  | 219 => 30715
  | 220 => 29785
  | 221 => 28868
  | 222 => 27968
  | 223 => 27086
  | 224 => 26216
  | 225 => 25370
  | 226 => 24529
  | 227 => 23717
  | 228 => 22907
  | 229 => 22123
  | 230 => 21350
  | 231 => 20594
  | 232 => 19858
  | 233 => 19129
  | 234 => 18427
  | 235 => 17729
  | 236 => 17053
  | 237 => 16393
  | 238 => 15743
  | 239 => 15118
  | 240 => 14497
  | 241 => 13897
  | 242 => 13315
  | 243 => 12739
  | 244 => 12187
  | 245 => 11645
  | 246 => 11116
  | 247 => 10610
  | 248 => 10108
  | 249 => 9624
  | 250 => 9162
  | 251 => 8701
  | 252 => 8260
  | 253 => 7840
  | 254 => 7420
  | 255 => 7020
  | 256 => 6640
  | 257 => 6262
  | 258 => 5901
  | 259 => 5559
  | 260 => 5223
  | 261 => 4899
  | 262 => 4593
  | 263 => 4299
  | 264 => 4010
  | 265 => 3738
  | 266 => 3482
  | 267 => 3230
  | 268 => 2990
  | 269 => 2765
  | 270 => 2555
  | 271 => 2345
  | 272 => 2149
  | 273 => 1967
  | 274 => 1798
  | 275 => 1630
  | 276 => 1474
  | 277 => 1330
  | 278 => 1198
  | 279 => 1072
  | 280 => 951
  | 281 => 841
  | 282 => 741
  | 283 => 651
  | 284 => 567
  | 285 => 486
  | 286 => 414
  | _ => 350

private theorem grade_0 : grade 0 = 211 := by decide +kernel
private theorem grade_1 : grade 1 = 630 := by decide +kernel
private theorem grade_2 : grade 2 = 1254 := by decide +kernel
private theorem grade_3 : grade 3 = 2080 := by decide +kernel
private theorem grade_4 : grade 4 = 3105 := by decide +kernel
private theorem grade_5 : grade 5 = 4326 := by decide +kernel
private theorem grade_6 : grade 6 = 5740 := by decide +kernel
private theorem grade_7 : grade 7 = 7344 := by decide +kernel
private theorem grade_8 : grade 8 = 9135 := by decide +kernel
private theorem grade_9 : grade 9 = 11110 := by decide +kernel
private theorem grade_10 : grade 10 = 13266 := by decide +kernel
private theorem grade_11 : grade 11 = 15600 := by decide +kernel
private theorem grade_12 : grade 12 = 18109 := by decide +kernel
private theorem grade_13 : grade 13 = 20790 := by decide +kernel
private theorem grade_14 : grade 14 = 23640 := by decide +kernel
private theorem grade_15 : grade 15 = 26656 := by decide +kernel
private theorem grade_16 : grade 16 = 29835 := by decide +kernel
private theorem grade_17 : grade 17 = 33174 := by decide +kernel
private theorem grade_18 : grade 18 = 36670 := by decide +kernel
private theorem grade_19 : grade 19 = 40320 := by decide +kernel
private theorem grade_20 : grade 20 = 44121 := by decide +kernel
private theorem grade_21 : grade 21 = 48070 := by decide +kernel
private theorem grade_22 : grade 22 = 52164 := by decide +kernel
private theorem grade_23 : grade 23 = 56400 := by decide +kernel
private theorem grade_24 : grade 24 = 60775 := by decide +kernel
private theorem grade_25 : grade 25 = 65286 := by decide +kernel
private theorem grade_26 : grade 26 = 69930 := by decide +kernel
private theorem grade_27 : grade 27 = 74704 := by decide +kernel
private theorem grade_28 : grade 28 = 79605 := by decide +kernel
private theorem grade_29 : grade 29 = 84630 := by decide +kernel
private theorem grade_30 : grade 30 = 89776 := by decide +kernel
private theorem grade_31 : grade 31 = 95040 := by decide +kernel
private theorem grade_32 : grade 32 = 100419 := by decide +kernel
private theorem grade_33 : grade 33 = 105910 := by decide +kernel
private theorem grade_34 : grade 34 = 111510 := by decide +kernel
private theorem grade_35 : grade 35 = 117216 := by decide +kernel
private theorem grade_36 : grade 36 = 123025 := by decide +kernel
private theorem grade_37 : grade 37 = 128934 := by decide +kernel
private theorem grade_38 : grade 38 = 134940 := by decide +kernel
private theorem grade_39 : grade 39 = 141040 := by decide +kernel
private theorem grade_40 : grade 40 = 147231 := by decide +kernel
private theorem grade_41 : grade 41 = 153510 := by decide +kernel
private theorem grade_42 : grade 42 = 159705 := by decide +kernel
private theorem grade_43 : grade 43 = 165816 := by decide +kernel
private theorem grade_44 : grade 44 = 171844 := by decide +kernel
private theorem grade_45 : grade 45 = 177788 := by decide +kernel
private theorem grade_46 : grade 46 = 183649 := by decide +kernel
private theorem grade_47 : grade 47 = 189427 := by decide +kernel
private theorem grade_48 : grade 48 = 195122 := by decide +kernel
private theorem grade_49 : grade 49 = 200735 := by decide +kernel
private theorem grade_50 : grade 50 = 206264 := by decide +kernel
private theorem grade_51 : grade 51 = 211549 := by decide +kernel
private theorem grade_52 : grade 52 = 216590 := by decide +kernel
private theorem grade_53 : grade 53 = 221393 := by decide +kernel
private theorem grade_54 : grade 54 = 225961 := by decide +kernel
private theorem grade_55 : grade 55 = 230296 := by decide +kernel
private theorem grade_56 : grade 56 = 234401 := by decide +kernel
private theorem grade_57 : grade 57 = 238280 := by decide +kernel
private theorem grade_58 : grade 58 = 241936 := by decide +kernel
private theorem grade_59 : grade 59 = 245372 := by decide +kernel
private theorem grade_60 : grade 60 = 248591 := by decide +kernel
private theorem grade_61 : grade 61 = 251596 := by decide +kernel
private theorem grade_62 : grade 62 = 254390 := by decide +kernel
private theorem grade_63 : grade 63 = 256976 := by decide +kernel
private theorem grade_64 : grade 64 = 259357 := by decide +kernel
private theorem grade_65 : grade 65 = 261536 := by decide +kernel
private theorem grade_66 : grade 66 = 263515 := by decide +kernel
private theorem grade_67 : grade 67 = 265298 := by decide +kernel
private theorem grade_68 : grade 68 = 266888 := by decide +kernel
private theorem grade_69 : grade 69 = 268288 := by decide +kernel
private theorem grade_70 : grade 70 = 269501 := by decide +kernel
private theorem grade_71 : grade 71 = 270530 := by decide +kernel
private theorem grade_72 : grade 72 = 271378 := by decide +kernel
private theorem grade_73 : grade 73 = 272048 := by decide +kernel
private theorem grade_74 : grade 74 = 272543 := by decide +kernel
private theorem grade_75 : grade 75 = 272866 := by decide +kernel
private theorem grade_76 : grade 76 = 273020 := by decide +kernel
private theorem grade_77 : grade 77 = 273008 := by decide +kernel
private theorem grade_78 : grade 78 = 272833 := by decide +kernel
private theorem grade_79 : grade 79 = 272498 := by decide +kernel
private theorem grade_80 : grade 80 = 272006 := by decide +kernel
private theorem grade_81 : grade 81 = 271360 := by decide +kernel
private theorem grade_82 : grade 82 = 270563 := by decide +kernel
private theorem grade_83 : grade 83 = 269618 := by decide +kernel
private theorem grade_84 : grade 84 = 268528 := by decide +kernel
private theorem grade_85 : grade 85 = 267296 := by decide +kernel
private theorem grade_86 : grade 86 = 265925 := by decide +kernel
private theorem grade_87 : grade 87 = 264418 := by decide +kernel
private theorem grade_88 : grade 88 = 262778 := by decide +kernel
private theorem grade_89 : grade 89 = 261008 := by decide +kernel
private theorem grade_90 : grade 90 = 259111 := by decide +kernel
private theorem grade_91 : grade 91 = 257090 := by decide +kernel
private theorem grade_92 : grade 92 = 254948 := by decide +kernel
private theorem grade_93 : grade 93 = 252806 := by decide +kernel
private theorem grade_94 : grade 94 = 250664 := by decide +kernel
private theorem grade_95 : grade 95 = 248522 := by decide +kernel
private theorem grade_96 : grade 96 = 246380 := by decide +kernel
private theorem grade_97 : grade 97 = 244238 := by decide +kernel
private theorem grade_98 : grade 98 = 242096 := by decide +kernel
private theorem grade_99 : grade 99 = 239954 := by decide +kernel
private theorem grade_100 : grade 100 = 237812 := by decide +kernel
private theorem grade_101 : grade 101 = 235670 := by decide +kernel
private theorem grade_102 : grade 102 = 233528 := by decide +kernel
private theorem grade_103 : grade 103 = 231386 := by decide +kernel
private theorem grade_104 : grade 104 = 229244 := by decide +kernel
private theorem grade_105 : grade 105 = 227102 := by decide +kernel
private theorem grade_106 : grade 106 = 224960 := by decide +kernel
private theorem grade_107 : grade 107 = 222818 := by decide +kernel
private theorem grade_108 : grade 108 = 220676 := by decide +kernel
private theorem grade_109 : grade 109 = 218534 := by decide +kernel
private theorem grade_110 : grade 110 = 216392 := by decide +kernel
private theorem grade_111 : grade 111 = 214250 := by decide +kernel
private theorem grade_112 : grade 112 = 212108 := by decide +kernel
private theorem grade_113 : grade 113 = 209966 := by decide +kernel
private theorem grade_114 : grade 114 = 207824 := by decide +kernel
private theorem grade_115 : grade 115 = 205682 := by decide +kernel
private theorem grade_116 : grade 116 = 203540 := by decide +kernel
private theorem grade_117 : grade 117 = 201398 := by decide +kernel
private theorem grade_118 : grade 118 = 199256 := by decide +kernel
private theorem grade_119 : grade 119 = 197114 := by decide +kernel
private theorem grade_120 : grade 120 = 194972 := by decide +kernel
private theorem grade_121 : grade 121 = 192831 := by decide +kernel
private theorem grade_122 : grade 122 = 190691 := by decide +kernel
private theorem grade_123 : grade 123 = 188553 := by decide +kernel
private theorem grade_124 : grade 124 = 186417 := by decide +kernel
private theorem grade_125 : grade 125 = 184284 := by decide +kernel
private theorem grade_126 : grade 126 = 182154 := by decide +kernel
private theorem grade_127 : grade 127 = 180028 := by decide +kernel
private theorem grade_128 : grade 128 = 177906 := by decide +kernel
private theorem grade_129 : grade 129 = 175789 := by decide +kernel
private theorem grade_130 : grade 130 = 173673 := by decide +kernel
private theorem grade_131 : grade 131 = 171561 := by decide +kernel
private theorem grade_132 : grade 132 = 169455 := by decide +kernel
private theorem grade_133 : grade 133 = 167355 := by decide +kernel
private theorem grade_134 : grade 134 = 165262 := by decide +kernel
private theorem grade_135 : grade 135 = 163176 := by decide +kernel
private theorem grade_136 : grade 136 = 161098 := by decide +kernel
private theorem grade_137 : grade 137 = 159028 := by decide +kernel
private theorem grade_138 : grade 138 = 156958 := by decide +kernel
private theorem grade_139 : grade 139 = 154897 := by decide +kernel
private theorem grade_140 : grade 140 = 152845 := by decide +kernel
private theorem grade_141 : grade 141 = 150803 := by decide +kernel
private theorem grade_142 : grade 142 = 148771 := by decide +kernel
private theorem grade_143 : grade 143 = 146746 := by decide +kernel
private theorem grade_144 : grade 144 = 144725 := by decide +kernel
private theorem grade_145 : grade 145 = 142715 := by decide +kernel
private theorem grade_146 : grade 146 = 140717 := by decide +kernel
private theorem grade_147 : grade 147 = 138731 := by decide +kernel
private theorem grade_148 : grade 148 = 136751 := by decide +kernel
private theorem grade_149 : grade 149 = 134778 := by decide +kernel
private theorem grade_150 : grade 150 = 132818 := by decide +kernel
private theorem grade_151 : grade 151 = 130872 := by decide +kernel
private theorem grade_152 : grade 152 = 128936 := by decide +kernel
private theorem grade_153 : grade 153 = 127004 := by decide +kernel
private theorem grade_154 : grade 154 = 125087 := by decide +kernel
private theorem grade_155 : grade 155 = 123185 := by decide +kernel
private theorem grade_156 : grade 156 = 121293 := by decide +kernel
private theorem grade_157 : grade 157 = 119407 := by decide +kernel
private theorem grade_158 : grade 158 = 117537 := by decide +kernel
private theorem grade_159 : grade 159 = 115684 := by decide +kernel
private theorem grade_160 : grade 160 = 113835 := by decide +kernel
private theorem grade_161 : grade 161 = 111999 := by decide +kernel
private theorem grade_162 : grade 162 = 110181 := by decide +kernel
private theorem grade_163 : grade 163 = 108375 := by decide +kernel
private theorem grade_164 : grade 164 = 106575 := by decide +kernel
private theorem grade_165 : grade 165 = 104794 := by decide +kernel
private theorem grade_166 : grade 166 = 103030 := by decide +kernel
private theorem grade_167 : grade 167 = 101268 := by decide +kernel
private theorem grade_168 : grade 168 = 99526 := by decide +kernel
private theorem grade_169 : grade 169 = 97804 := by decide +kernel
private theorem grade_170 : grade 170 = 96082 := by decide +kernel
private theorem grade_171 : grade 171 = 94381 := by decide +kernel
private theorem grade_172 : grade 172 = 92700 := by decide +kernel
private theorem grade_173 : grade 173 = 91020 := by decide +kernel
private theorem grade_174 : grade 174 = 89362 := by decide +kernel
private theorem grade_175 : grade 175 = 87722 := by decide +kernel
private theorem grade_176 : grade 176 = 86086 := by decide +kernel
private theorem grade_177 : grade 177 = 84473 := by decide +kernel
private theorem grade_178 : grade 178 = 82873 := by decide +kernel
private theorem grade_179 : grade 179 = 81283 := by decide +kernel
private theorem grade_180 : grade 180 = 79717 := by decide +kernel
private theorem grade_181 : grade 181 = 78157 := by decide +kernel
private theorem grade_182 : grade 182 = 76615 := by decide +kernel
private theorem grade_183 : grade 183 = 75094 := by decide +kernel
private theorem grade_184 : grade 184 = 73577 := by decide +kernel
private theorem grade_185 : grade 185 = 72085 := by decide +kernel
private theorem grade_186 : grade 186 = 70603 := by decide +kernel
private theorem grade_187 : grade 187 = 69137 := by decide +kernel
private theorem grade_188 : grade 188 = 67693 := by decide +kernel
private theorem grade_189 : grade 189 = 66253 := by decide +kernel
private theorem grade_190 : grade 190 = 64840 := by decide +kernel
private theorem grade_191 : grade 191 = 63434 := by decide +kernel
private theorem grade_192 : grade 192 = 62048 := by decide +kernel
private theorem grade_193 : grade 193 = 60679 := by decide +kernel
private theorem grade_194 : grade 194 = 59321 := by decide +kernel
private theorem grade_195 : grade 195 = 57989 := by decide +kernel
private theorem grade_196 : grade 196 = 56659 := by decide +kernel
private theorem grade_197 : grade 197 = 55358 := by decide +kernel
private theorem grade_198 : grade 198 = 54062 := by decide +kernel
private theorem grade_199 : grade 199 = 52790 := by decide +kernel
private theorem grade_200 : grade 200 = 51530 := by decide +kernel
private theorem grade_201 : grade 201 = 50288 := by decide +kernel
private theorem grade_202 : grade 202 = 49063 := by decide +kernel
private theorem grade_203 : grade 203 = 47851 := by decide +kernel
private theorem grade_204 : grade 204 = 46661 := by decide +kernel
private theorem grade_205 : grade 205 = 45480 := by decide +kernel
private theorem grade_206 : grade 206 = 44324 := by decide +kernel
private theorem grade_207 : grade 207 = 43174 := by decide +kernel
private theorem grade_208 : grade 208 = 42052 := by decide +kernel
private theorem grade_209 : grade 209 = 40934 := by decide +kernel
private theorem grade_210 : grade 210 = 39845 := by decide +kernel
private theorem grade_211 : grade 211 = 38759 := by decide +kernel
private theorem grade_212 : grade 212 = 37703 := by decide +kernel
private theorem grade_213 : grade 213 = 36650 := by decide +kernel
private theorem grade_214 : grade 214 = 35626 := by decide +kernel
private theorem grade_215 : grade 215 = 34606 := by decide +kernel
private theorem grade_216 : grade 216 = 33614 := by decide +kernel
private theorem grade_217 : grade 217 = 32628 := by decide +kernel
private theorem grade_218 : grade 218 = 31667 := by decide +kernel
private theorem grade_219 : grade 219 = 30715 := by decide +kernel
private theorem grade_220 : grade 220 = 29785 := by decide +kernel
private theorem grade_221 : grade 221 = 28868 := by decide +kernel
private theorem grade_222 : grade 222 = 27968 := by decide +kernel
private theorem grade_223 : grade 223 = 27086 := by decide +kernel
private theorem grade_224 : grade 224 = 26216 := by decide +kernel
private theorem grade_225 : grade 225 = 25370 := by decide +kernel
private theorem grade_226 : grade 226 = 24529 := by decide +kernel
private theorem grade_227 : grade 227 = 23717 := by decide +kernel
private theorem grade_228 : grade 228 = 22907 := by decide +kernel
private theorem grade_229 : grade 229 = 22123 := by decide +kernel
private theorem grade_230 : grade 230 = 21350 := by decide +kernel
private theorem grade_231 : grade 231 = 20594 := by decide +kernel
private theorem grade_232 : grade 232 = 19858 := by decide +kernel
private theorem grade_233 : grade 233 = 19129 := by decide +kernel
private theorem grade_234 : grade 234 = 18427 := by decide +kernel
private theorem grade_235 : grade 235 = 17729 := by decide +kernel
private theorem grade_236 : grade 236 = 17053 := by decide +kernel
private theorem grade_237 : grade 237 = 16393 := by decide +kernel
private theorem grade_238 : grade 238 = 15743 := by decide +kernel
private theorem grade_239 : grade 239 = 15118 := by decide +kernel
private theorem grade_240 : grade 240 = 14497 := by decide +kernel
private theorem grade_241 : grade 241 = 13897 := by decide +kernel
private theorem grade_242 : grade 242 = 13315 := by decide +kernel
private theorem grade_243 : grade 243 = 12739 := by decide +kernel
private theorem grade_244 : grade 244 = 12187 := by decide +kernel
private theorem grade_245 : grade 245 = 11645 := by decide +kernel
private theorem grade_246 : grade 246 = 11116 := by decide +kernel
private theorem grade_247 : grade 247 = 10610 := by decide +kernel
private theorem grade_248 : grade 248 = 10108 := by decide +kernel
private theorem grade_249 : grade 249 = 9624 := by decide +kernel
private theorem grade_250 : grade 250 = 9162 := by decide +kernel
private theorem grade_251 : grade 251 = 8701 := by decide +kernel
private theorem grade_252 : grade 252 = 8260 := by decide +kernel
private theorem grade_253 : grade 253 = 7840 := by decide +kernel
private theorem grade_254 : grade 254 = 7420 := by decide +kernel
private theorem grade_255 : grade 255 = 7020 := by decide +kernel
private theorem grade_256 : grade 256 = 6640 := by decide +kernel
private theorem grade_257 : grade 257 = 6262 := by decide +kernel
private theorem grade_258 : grade 258 = 5901 := by decide +kernel
private theorem grade_259 : grade 259 = 5559 := by decide +kernel
private theorem grade_260 : grade 260 = 5223 := by decide +kernel
private theorem grade_261 : grade 261 = 4899 := by decide +kernel
private theorem grade_262 : grade 262 = 4593 := by decide +kernel
private theorem grade_263 : grade 263 = 4299 := by decide +kernel
private theorem grade_264 : grade 264 = 4010 := by decide +kernel
private theorem grade_265 : grade 265 = 3738 := by decide +kernel
private theorem grade_266 : grade 266 = 3482 := by decide +kernel
private theorem grade_267 : grade 267 = 3230 := by decide +kernel
private theorem grade_268 : grade 268 = 2990 := by decide +kernel
private theorem grade_269 : grade 269 = 2765 := by decide +kernel
private theorem grade_270 : grade 270 = 2555 := by decide +kernel
private theorem grade_271 : grade 271 = 2345 := by decide +kernel
private theorem grade_272 : grade 272 = 2149 := by decide +kernel
private theorem grade_273 : grade 273 = 1967 := by decide +kernel
private theorem grade_274 : grade 274 = 1798 := by decide +kernel
private theorem grade_275 : grade 275 = 1630 := by decide +kernel
private theorem grade_276 : grade 276 = 1474 := by decide +kernel
private theorem grade_277 : grade 277 = 1330 := by decide +kernel
private theorem grade_278 : grade 278 = 1198 := by decide +kernel
private theorem grade_279 : grade 279 = 1072 := by decide +kernel
private theorem grade_280 : grade 280 = 951 := by decide +kernel
private theorem grade_281 : grade 281 = 841 := by decide +kernel
private theorem grade_282 : grade 282 = 741 := by decide +kernel
private theorem grade_283 : grade 283 = 651 := by decide +kernel
private theorem grade_284 : grade 284 = 567 := by decide +kernel
private theorem grade_285 : grade 285 = 486 := by decide +kernel
private theorem grade_286 : grade 286 = 414 := by decide +kernel
private theorem grade_287 : grade 287 = 350 := by decide +kernel

private theorem grade_table (q : Fin 288) : grade q.val = gradeTable q := by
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
  · exact grade_223
  · exact grade_224
  · exact grade_225
  · exact grade_226
  · exact grade_227
  · exact grade_228
  · exact grade_229
  · exact grade_230
  · exact grade_231
  · exact grade_232
  · exact grade_233
  · exact grade_234
  · exact grade_235
  · exact grade_236
  · exact grade_237
  · exact grade_238
  · exact grade_239
  · exact grade_240
  · exact grade_241
  · exact grade_242
  · exact grade_243
  · exact grade_244
  · exact grade_245
  · exact grade_246
  · exact grade_247
  · exact grade_248
  · exact grade_249
  · exact grade_250
  · exact grade_251
  · exact grade_252
  · exact grade_253
  · exact grade_254
  · exact grade_255
  · exact grade_256
  · exact grade_257
  · exact grade_258
  · exact grade_259
  · exact grade_260
  · exact grade_261
  · exact grade_262
  · exact grade_263
  · exact grade_264
  · exact grade_265
  · exact grade_266
  · exact grade_267
  · exact grade_268
  · exact grade_269
  · exact grade_270
  · exact grade_271
  · exact grade_272
  · exact grade_273
  · exact grade_274
  · exact grade_275
  · exact grade_276
  · exact grade_277
  · exact grade_278
  · exact grade_279
  · exact grade_280
  · exact grade_281
  · exact grade_282
  · exact grade_283
  · exact grade_284
  · exact grade_285
  · exact grade_286
  · exact grade_287

theorem prefix_bound : CJ0.prefixRank source 288 ≤ 31880945 := by
  change (∑ q ∈ range 288, ∑ u ∈ range (302 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 91)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 288, ∑ u ∈ range (302 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 288, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 288, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 31880945 := by decide +kernel
end Koala7000.ScalarCore
