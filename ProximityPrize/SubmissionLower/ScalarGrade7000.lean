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

private def grade (q : ℕ) : ℕ := total (nominalCut q) (322 - q)

private def gradeTable : Fin 306 → ℕ
  | 0 => 224
  | 1 => 669
  | 2 => 1332
  | 3 => 2210
  | 4 => 3300
  | 5 => 4599
  | 6 => 6104
  | 7 => 7812
  | 8 => 9720
  | 9 => 11825
  | 10 => 14124
  | 11 => 16614
  | 12 => 19292
  | 13 => 22155
  | 14 => 25200
  | 15 => 28424
  | 16 => 31824
  | 17 => 35397
  | 18 => 39140
  | 19 => 43050
  | 20 => 47124
  | 21 => 51359
  | 22 => 55752
  | 23 => 60300
  | 24 => 65000
  | 25 => 69849
  | 26 => 74844
  | 27 => 79982
  | 28 => 85260
  | 29 => 90675
  | 30 => 96224
  | 31 => 101904
  | 32 => 107712
  | 33 => 113645
  | 34 => 119700
  | 35 => 125874
  | 36 => 132164
  | 37 => 138567
  | 38 => 145080
  | 39 => 151700
  | 40 => 158424
  | 41 => 165249
  | 42 => 172172
  | 43 => 179190
  | 44 => 186120
  | 45 => 192962
  | 46 => 199717
  | 47 => 206384
  | 48 => 212964
  | 49 => 219457
  | 50 => 225863
  | 51 => 232183
  | 52 => 238415
  | 53 => 244562
  | 54 => 250622
  | 55 => 256596
  | 56 => 262312
  | 57 => 267773
  | 58 => 272982
  | 59 => 277944
  | 60 => 282661
  | 61 => 287135
  | 62 => 291371
  | 63 => 295372
  | 64 => 299141
  | 65 => 302681
  | 66 => 305995
  | 67 => 309084
  | 68 => 311953
  | 69 => 314605
  | 70 => 317043
  | 71 => 319270
  | 72 => 321289
  | 73 => 323103
  | 74 => 324715
  | 75 => 326128
  | 76 => 327345
  | 77 => 328369
  | 78 => 329203
  | 79 => 329850
  | 80 => 330313
  | 81 => 330595
  | 82 => 330699
  | 83 => 330628
  | 84 => 330385
  | 85 => 329972
  | 86 => 329393
  | 87 => 328651
  | 88 => 327749
  | 89 => 326690
  | 90 => 325477
  | 91 => 324113
  | 92 => 322601
  | 93 => 320944
  | 94 => 319145
  | 95 => 317207
  | 96 => 315133
  | 97 => 312926
  | 98 => 310589
  | 99 => 308125
  | 100 => 305661
  | 101 => 303197
  | 102 => 300733
  | 103 => 298269
  | 104 => 295805
  | 105 => 293341
  | 106 => 290877
  | 107 => 288413
  | 108 => 285949
  | 109 => 283485
  | 110 => 281021
  | 111 => 278557
  | 112 => 276093
  | 113 => 273629
  | 114 => 271165
  | 115 => 268701
  | 116 => 266237
  | 117 => 263773
  | 118 => 261309
  | 119 => 258845
  | 120 => 256381
  | 121 => 253917
  | 122 => 251453
  | 123 => 248989
  | 124 => 246525
  | 125 => 244061
  | 126 => 241597
  | 127 => 239134
  | 128 => 236672
  | 129 => 234212
  | 130 => 231754
  | 131 => 229299
  | 132 => 226847
  | 133 => 224397
  | 134 => 221949
  | 135 => 219505
  | 136 => 217066
  | 137 => 214632
  | 138 => 212204
  | 139 => 209782
  | 140 => 207367
  | 141 => 204959
  | 142 => 202558
  | 143 => 200158
  | 144 => 197766
  | 145 => 195383
  | 146 => 193009
  | 147 => 190645
  | 148 => 188291
  | 149 => 185939
  | 150 => 183596
  | 151 => 181264
  | 152 => 178944
  | 153 => 176636
  | 154 => 174332
  | 155 => 172037
  | 156 => 169755
  | 157 => 167487
  | 158 => 165231
  | 159 => 162977
  | 160 => 160738
  | 161 => 158514
  | 162 => 156305
  | 163 => 154097
  | 164 => 151905
  | 165 => 149730
  | 166 => 147568
  | 167 => 145410
  | 168 => 143270
  | 169 => 141148
  | 170 => 139032
  | 171 => 136929
  | 172 => 134845
  | 173 => 132775
  | 174 => 130711
  | 175 => 128667
  | 176 => 126642
  | 177 => 124619
  | 178 => 122617
  | 179 => 120637
  | 180 => 118657
  | 181 => 116699
  | 182 => 114763
  | 183 => 112828
  | 184 => 110916
  | 185 => 109024
  | 186 => 107136
  | 187 => 105272
  | 188 => 103423
  | 189 => 101584
  | 190 => 99770
  | 191 => 97964
  | 192 => 96176
  | 193 => 94412
  | 194 => 92650
  | 195 => 90915
  | 196 => 89193
  | 197 => 87485
  | 198 => 85804
  | 199 => 84124
  | 200 => 82472
  | 201 => 80832
  | 202 => 79209
  | 203 => 77609
  | 204 => 76015
  | 205 => 74451
  | 206 => 72891
  | 207 => 71357
  | 208 => 69836
  | 209 => 68333
  | 210 => 66851
  | 211 => 65379
  | 212 => 63935
  | 213 => 62495
  | 214 => 61087
  | 215 => 59681
  | 216 => 58306
  | 217 => 56937
  | 218 => 55595
  | 219 => 54263
  | 220 => 52955
  | 221 => 51659
  | 222 => 50385
  | 223 => 49125
  | 224 => 47886
  | 225 => 46661
  | 226 => 45457
  | 227 => 44267
  | 228 => 43099
  | 229 => 41943
  | 230 => 40811
  | 231 => 39689
  | 232 => 38594
  | 233 => 37505
  | 234 => 36447
  | 235 => 35391
  | 236 => 34367
  | 237 => 33347
  | 238 => 32355
  | 239 => 31373
  | 240 => 30412
  | 241 => 29469
  | 242 => 28539
  | 243 => 27635
  | 244 => 26735
  | 245 => 25865
  | 246 => 25001
  | 247 => 24160
  | 248 => 23336
  | 249 => 22524
  | 250 => 21740
  | 251 => 20957
  | 252 => 20201
  | 253 => 19459
  | 254 => 18730
  | 255 => 18028
  | 256 => 17328
  | 257 => 16652
  | 258 => 15994
  | 259 => 15344
  | 260 => 14719
  | 261 => 14104
  | 262 => 13504
  | 263 => 12928
  | 264 => 12356
  | 265 => 11804
  | 266 => 11275
  | 267 => 10747
  | 268 => 10241
  | 269 => 9757
  | 270 => 9273
  | 271 => 8811
  | 272 => 8370
  | 273 => 7930
  | 274 => 7510
  | 275 => 7110
  | 276 => 6714
  | 277 => 6334
  | 278 => 5973
  | 279 => 5621
  | 280 => 5279
  | 281 => 4955
  | 282 => 4647
  | 283 => 4341
  | 284 => 4052
  | 285 => 3780
  | 286 => 3516
  | 287 => 3260
  | 288 => 3020
  | 289 => 2795
  | 290 => 2575
  | 291 => 2365
  | 292 => 2169
  | 293 => 1987
  | 294 => 1811
  | 295 => 1642
  | 296 => 1486
  | 297 => 1342
  | 298 => 1210
  | 299 => 1078
  | 300 => 957
  | 301 => 847
  | 302 => 747
  | 303 => 657
  | 304 => 569
  | _ => 488

private theorem grade_0 : grade 0 = 224 := by decide +kernel
private theorem grade_1 : grade 1 = 669 := by decide +kernel
private theorem grade_2 : grade 2 = 1332 := by decide +kernel
private theorem grade_3 : grade 3 = 2210 := by decide +kernel
private theorem grade_4 : grade 4 = 3300 := by decide +kernel
private theorem grade_5 : grade 5 = 4599 := by decide +kernel
private theorem grade_6 : grade 6 = 6104 := by decide +kernel
private theorem grade_7 : grade 7 = 7812 := by decide +kernel
private theorem grade_8 : grade 8 = 9720 := by decide +kernel
private theorem grade_9 : grade 9 = 11825 := by decide +kernel
private theorem grade_10 : grade 10 = 14124 := by decide +kernel
private theorem grade_11 : grade 11 = 16614 := by decide +kernel
private theorem grade_12 : grade 12 = 19292 := by decide +kernel
private theorem grade_13 : grade 13 = 22155 := by decide +kernel
private theorem grade_14 : grade 14 = 25200 := by decide +kernel
private theorem grade_15 : grade 15 = 28424 := by decide +kernel
private theorem grade_16 : grade 16 = 31824 := by decide +kernel
private theorem grade_17 : grade 17 = 35397 := by decide +kernel
private theorem grade_18 : grade 18 = 39140 := by decide +kernel
private theorem grade_19 : grade 19 = 43050 := by decide +kernel
private theorem grade_20 : grade 20 = 47124 := by decide +kernel
private theorem grade_21 : grade 21 = 51359 := by decide +kernel
private theorem grade_22 : grade 22 = 55752 := by decide +kernel
private theorem grade_23 : grade 23 = 60300 := by decide +kernel
private theorem grade_24 : grade 24 = 65000 := by decide +kernel
private theorem grade_25 : grade 25 = 69849 := by decide +kernel
private theorem grade_26 : grade 26 = 74844 := by decide +kernel
private theorem grade_27 : grade 27 = 79982 := by decide +kernel
private theorem grade_28 : grade 28 = 85260 := by decide +kernel
private theorem grade_29 : grade 29 = 90675 := by decide +kernel
private theorem grade_30 : grade 30 = 96224 := by decide +kernel
private theorem grade_31 : grade 31 = 101904 := by decide +kernel
private theorem grade_32 : grade 32 = 107712 := by decide +kernel
private theorem grade_33 : grade 33 = 113645 := by decide +kernel
private theorem grade_34 : grade 34 = 119700 := by decide +kernel
private theorem grade_35 : grade 35 = 125874 := by decide +kernel
private theorem grade_36 : grade 36 = 132164 := by decide +kernel
private theorem grade_37 : grade 37 = 138567 := by decide +kernel
private theorem grade_38 : grade 38 = 145080 := by decide +kernel
private theorem grade_39 : grade 39 = 151700 := by decide +kernel
private theorem grade_40 : grade 40 = 158424 := by decide +kernel
private theorem grade_41 : grade 41 = 165249 := by decide +kernel
private theorem grade_42 : grade 42 = 172172 := by decide +kernel
private theorem grade_43 : grade 43 = 179190 := by decide +kernel
private theorem grade_44 : grade 44 = 186120 := by decide +kernel
private theorem grade_45 : grade 45 = 192962 := by decide +kernel
private theorem grade_46 : grade 46 = 199717 := by decide +kernel
private theorem grade_47 : grade 47 = 206384 := by decide +kernel
private theorem grade_48 : grade 48 = 212964 := by decide +kernel
private theorem grade_49 : grade 49 = 219457 := by decide +kernel
private theorem grade_50 : grade 50 = 225863 := by decide +kernel
private theorem grade_51 : grade 51 = 232183 := by decide +kernel
private theorem grade_52 : grade 52 = 238415 := by decide +kernel
private theorem grade_53 : grade 53 = 244562 := by decide +kernel
private theorem grade_54 : grade 54 = 250622 := by decide +kernel
private theorem grade_55 : grade 55 = 256596 := by decide +kernel
private theorem grade_56 : grade 56 = 262312 := by decide +kernel
private theorem grade_57 : grade 57 = 267773 := by decide +kernel
private theorem grade_58 : grade 58 = 272982 := by decide +kernel
private theorem grade_59 : grade 59 = 277944 := by decide +kernel
private theorem grade_60 : grade 60 = 282661 := by decide +kernel
private theorem grade_61 : grade 61 = 287135 := by decide +kernel
private theorem grade_62 : grade 62 = 291371 := by decide +kernel
private theorem grade_63 : grade 63 = 295372 := by decide +kernel
private theorem grade_64 : grade 64 = 299141 := by decide +kernel
private theorem grade_65 : grade 65 = 302681 := by decide +kernel
private theorem grade_66 : grade 66 = 305995 := by decide +kernel
private theorem grade_67 : grade 67 = 309084 := by decide +kernel
private theorem grade_68 : grade 68 = 311953 := by decide +kernel
private theorem grade_69 : grade 69 = 314605 := by decide +kernel
private theorem grade_70 : grade 70 = 317043 := by decide +kernel
private theorem grade_71 : grade 71 = 319270 := by decide +kernel
private theorem grade_72 : grade 72 = 321289 := by decide +kernel
private theorem grade_73 : grade 73 = 323103 := by decide +kernel
private theorem grade_74 : grade 74 = 324715 := by decide +kernel
private theorem grade_75 : grade 75 = 326128 := by decide +kernel
private theorem grade_76 : grade 76 = 327345 := by decide +kernel
private theorem grade_77 : grade 77 = 328369 := by decide +kernel
private theorem grade_78 : grade 78 = 329203 := by decide +kernel
private theorem grade_79 : grade 79 = 329850 := by decide +kernel
private theorem grade_80 : grade 80 = 330313 := by decide +kernel
private theorem grade_81 : grade 81 = 330595 := by decide +kernel
private theorem grade_82 : grade 82 = 330699 := by decide +kernel
private theorem grade_83 : grade 83 = 330628 := by decide +kernel
private theorem grade_84 : grade 84 = 330385 := by decide +kernel
private theorem grade_85 : grade 85 = 329972 := by decide +kernel
private theorem grade_86 : grade 86 = 329393 := by decide +kernel
private theorem grade_87 : grade 87 = 328651 := by decide +kernel
private theorem grade_88 : grade 88 = 327749 := by decide +kernel
private theorem grade_89 : grade 89 = 326690 := by decide +kernel
private theorem grade_90 : grade 90 = 325477 := by decide +kernel
private theorem grade_91 : grade 91 = 324113 := by decide +kernel
private theorem grade_92 : grade 92 = 322601 := by decide +kernel
private theorem grade_93 : grade 93 = 320944 := by decide +kernel
private theorem grade_94 : grade 94 = 319145 := by decide +kernel
private theorem grade_95 : grade 95 = 317207 := by decide +kernel
private theorem grade_96 : grade 96 = 315133 := by decide +kernel
private theorem grade_97 : grade 97 = 312926 := by decide +kernel
private theorem grade_98 : grade 98 = 310589 := by decide +kernel
private theorem grade_99 : grade 99 = 308125 := by decide +kernel
private theorem grade_100 : grade 100 = 305661 := by decide +kernel
private theorem grade_101 : grade 101 = 303197 := by decide +kernel
private theorem grade_102 : grade 102 = 300733 := by decide +kernel
private theorem grade_103 : grade 103 = 298269 := by decide +kernel
private theorem grade_104 : grade 104 = 295805 := by decide +kernel
private theorem grade_105 : grade 105 = 293341 := by decide +kernel
private theorem grade_106 : grade 106 = 290877 := by decide +kernel
private theorem grade_107 : grade 107 = 288413 := by decide +kernel
private theorem grade_108 : grade 108 = 285949 := by decide +kernel
private theorem grade_109 : grade 109 = 283485 := by decide +kernel
private theorem grade_110 : grade 110 = 281021 := by decide +kernel
private theorem grade_111 : grade 111 = 278557 := by decide +kernel
private theorem grade_112 : grade 112 = 276093 := by decide +kernel
private theorem grade_113 : grade 113 = 273629 := by decide +kernel
private theorem grade_114 : grade 114 = 271165 := by decide +kernel
private theorem grade_115 : grade 115 = 268701 := by decide +kernel
private theorem grade_116 : grade 116 = 266237 := by decide +kernel
private theorem grade_117 : grade 117 = 263773 := by decide +kernel
private theorem grade_118 : grade 118 = 261309 := by decide +kernel
private theorem grade_119 : grade 119 = 258845 := by decide +kernel
private theorem grade_120 : grade 120 = 256381 := by decide +kernel
private theorem grade_121 : grade 121 = 253917 := by decide +kernel
private theorem grade_122 : grade 122 = 251453 := by decide +kernel
private theorem grade_123 : grade 123 = 248989 := by decide +kernel
private theorem grade_124 : grade 124 = 246525 := by decide +kernel
private theorem grade_125 : grade 125 = 244061 := by decide +kernel
private theorem grade_126 : grade 126 = 241597 := by decide +kernel
private theorem grade_127 : grade 127 = 239134 := by decide +kernel
private theorem grade_128 : grade 128 = 236672 := by decide +kernel
private theorem grade_129 : grade 129 = 234212 := by decide +kernel
private theorem grade_130 : grade 130 = 231754 := by decide +kernel
private theorem grade_131 : grade 131 = 229299 := by decide +kernel
private theorem grade_132 : grade 132 = 226847 := by decide +kernel
private theorem grade_133 : grade 133 = 224397 := by decide +kernel
private theorem grade_134 : grade 134 = 221949 := by decide +kernel
private theorem grade_135 : grade 135 = 219505 := by decide +kernel
private theorem grade_136 : grade 136 = 217066 := by decide +kernel
private theorem grade_137 : grade 137 = 214632 := by decide +kernel
private theorem grade_138 : grade 138 = 212204 := by decide +kernel
private theorem grade_139 : grade 139 = 209782 := by decide +kernel
private theorem grade_140 : grade 140 = 207367 := by decide +kernel
private theorem grade_141 : grade 141 = 204959 := by decide +kernel
private theorem grade_142 : grade 142 = 202558 := by decide +kernel
private theorem grade_143 : grade 143 = 200158 := by decide +kernel
private theorem grade_144 : grade 144 = 197766 := by decide +kernel
private theorem grade_145 : grade 145 = 195383 := by decide +kernel
private theorem grade_146 : grade 146 = 193009 := by decide +kernel
private theorem grade_147 : grade 147 = 190645 := by decide +kernel
private theorem grade_148 : grade 148 = 188291 := by decide +kernel
private theorem grade_149 : grade 149 = 185939 := by decide +kernel
private theorem grade_150 : grade 150 = 183596 := by decide +kernel
private theorem grade_151 : grade 151 = 181264 := by decide +kernel
private theorem grade_152 : grade 152 = 178944 := by decide +kernel
private theorem grade_153 : grade 153 = 176636 := by decide +kernel
private theorem grade_154 : grade 154 = 174332 := by decide +kernel
private theorem grade_155 : grade 155 = 172037 := by decide +kernel
private theorem grade_156 : grade 156 = 169755 := by decide +kernel
private theorem grade_157 : grade 157 = 167487 := by decide +kernel
private theorem grade_158 : grade 158 = 165231 := by decide +kernel
private theorem grade_159 : grade 159 = 162977 := by decide +kernel
private theorem grade_160 : grade 160 = 160738 := by decide +kernel
private theorem grade_161 : grade 161 = 158514 := by decide +kernel
private theorem grade_162 : grade 162 = 156305 := by decide +kernel
private theorem grade_163 : grade 163 = 154097 := by decide +kernel
private theorem grade_164 : grade 164 = 151905 := by decide +kernel
private theorem grade_165 : grade 165 = 149730 := by decide +kernel
private theorem grade_166 : grade 166 = 147568 := by decide +kernel
private theorem grade_167 : grade 167 = 145410 := by decide +kernel
private theorem grade_168 : grade 168 = 143270 := by decide +kernel
private theorem grade_169 : grade 169 = 141148 := by decide +kernel
private theorem grade_170 : grade 170 = 139032 := by decide +kernel
private theorem grade_171 : grade 171 = 136929 := by decide +kernel
private theorem grade_172 : grade 172 = 134845 := by decide +kernel
private theorem grade_173 : grade 173 = 132775 := by decide +kernel
private theorem grade_174 : grade 174 = 130711 := by decide +kernel
private theorem grade_175 : grade 175 = 128667 := by decide +kernel
private theorem grade_176 : grade 176 = 126642 := by decide +kernel
private theorem grade_177 : grade 177 = 124619 := by decide +kernel
private theorem grade_178 : grade 178 = 122617 := by decide +kernel
private theorem grade_179 : grade 179 = 120637 := by decide +kernel
private theorem grade_180 : grade 180 = 118657 := by decide +kernel
private theorem grade_181 : grade 181 = 116699 := by decide +kernel
private theorem grade_182 : grade 182 = 114763 := by decide +kernel
private theorem grade_183 : grade 183 = 112828 := by decide +kernel
private theorem grade_184 : grade 184 = 110916 := by decide +kernel
private theorem grade_185 : grade 185 = 109024 := by decide +kernel
private theorem grade_186 : grade 186 = 107136 := by decide +kernel
private theorem grade_187 : grade 187 = 105272 := by decide +kernel
private theorem grade_188 : grade 188 = 103423 := by decide +kernel
private theorem grade_189 : grade 189 = 101584 := by decide +kernel
private theorem grade_190 : grade 190 = 99770 := by decide +kernel
private theorem grade_191 : grade 191 = 97964 := by decide +kernel
private theorem grade_192 : grade 192 = 96176 := by decide +kernel
private theorem grade_193 : grade 193 = 94412 := by decide +kernel
private theorem grade_194 : grade 194 = 92650 := by decide +kernel
private theorem grade_195 : grade 195 = 90915 := by decide +kernel
private theorem grade_196 : grade 196 = 89193 := by decide +kernel
private theorem grade_197 : grade 197 = 87485 := by decide +kernel
private theorem grade_198 : grade 198 = 85804 := by decide +kernel
private theorem grade_199 : grade 199 = 84124 := by decide +kernel
private theorem grade_200 : grade 200 = 82472 := by decide +kernel
private theorem grade_201 : grade 201 = 80832 := by decide +kernel
private theorem grade_202 : grade 202 = 79209 := by decide +kernel
private theorem grade_203 : grade 203 = 77609 := by decide +kernel
private theorem grade_204 : grade 204 = 76015 := by decide +kernel
private theorem grade_205 : grade 205 = 74451 := by decide +kernel
private theorem grade_206 : grade 206 = 72891 := by decide +kernel
private theorem grade_207 : grade 207 = 71357 := by decide +kernel
private theorem grade_208 : grade 208 = 69836 := by decide +kernel
private theorem grade_209 : grade 209 = 68333 := by decide +kernel
private theorem grade_210 : grade 210 = 66851 := by decide +kernel
private theorem grade_211 : grade 211 = 65379 := by decide +kernel
private theorem grade_212 : grade 212 = 63935 := by decide +kernel
private theorem grade_213 : grade 213 = 62495 := by decide +kernel
private theorem grade_214 : grade 214 = 61087 := by decide +kernel
private theorem grade_215 : grade 215 = 59681 := by decide +kernel
private theorem grade_216 : grade 216 = 58306 := by decide +kernel
private theorem grade_217 : grade 217 = 56937 := by decide +kernel
private theorem grade_218 : grade 218 = 55595 := by decide +kernel
private theorem grade_219 : grade 219 = 54263 := by decide +kernel
private theorem grade_220 : grade 220 = 52955 := by decide +kernel
private theorem grade_221 : grade 221 = 51659 := by decide +kernel
private theorem grade_222 : grade 222 = 50385 := by decide +kernel
private theorem grade_223 : grade 223 = 49125 := by decide +kernel
private theorem grade_224 : grade 224 = 47886 := by decide +kernel
private theorem grade_225 : grade 225 = 46661 := by decide +kernel
private theorem grade_226 : grade 226 = 45457 := by decide +kernel
private theorem grade_227 : grade 227 = 44267 := by decide +kernel
private theorem grade_228 : grade 228 = 43099 := by decide +kernel
private theorem grade_229 : grade 229 = 41943 := by decide +kernel
private theorem grade_230 : grade 230 = 40811 := by decide +kernel
private theorem grade_231 : grade 231 = 39689 := by decide +kernel
private theorem grade_232 : grade 232 = 38594 := by decide +kernel
private theorem grade_233 : grade 233 = 37505 := by decide +kernel
private theorem grade_234 : grade 234 = 36447 := by decide +kernel
private theorem grade_235 : grade 235 = 35391 := by decide +kernel
private theorem grade_236 : grade 236 = 34367 := by decide +kernel
private theorem grade_237 : grade 237 = 33347 := by decide +kernel
private theorem grade_238 : grade 238 = 32355 := by decide +kernel
private theorem grade_239 : grade 239 = 31373 := by decide +kernel
private theorem grade_240 : grade 240 = 30412 := by decide +kernel
private theorem grade_241 : grade 241 = 29469 := by decide +kernel
private theorem grade_242 : grade 242 = 28539 := by decide +kernel
private theorem grade_243 : grade 243 = 27635 := by decide +kernel
private theorem grade_244 : grade 244 = 26735 := by decide +kernel
private theorem grade_245 : grade 245 = 25865 := by decide +kernel
private theorem grade_246 : grade 246 = 25001 := by decide +kernel
private theorem grade_247 : grade 247 = 24160 := by decide +kernel
private theorem grade_248 : grade 248 = 23336 := by decide +kernel
private theorem grade_249 : grade 249 = 22524 := by decide +kernel
private theorem grade_250 : grade 250 = 21740 := by decide +kernel
private theorem grade_251 : grade 251 = 20957 := by decide +kernel
private theorem grade_252 : grade 252 = 20201 := by decide +kernel
private theorem grade_253 : grade 253 = 19459 := by decide +kernel
private theorem grade_254 : grade 254 = 18730 := by decide +kernel
private theorem grade_255 : grade 255 = 18028 := by decide +kernel
private theorem grade_256 : grade 256 = 17328 := by decide +kernel
private theorem grade_257 : grade 257 = 16652 := by decide +kernel
private theorem grade_258 : grade 258 = 15994 := by decide +kernel
private theorem grade_259 : grade 259 = 15344 := by decide +kernel
private theorem grade_260 : grade 260 = 14719 := by decide +kernel
private theorem grade_261 : grade 261 = 14104 := by decide +kernel
private theorem grade_262 : grade 262 = 13504 := by decide +kernel
private theorem grade_263 : grade 263 = 12928 := by decide +kernel
private theorem grade_264 : grade 264 = 12356 := by decide +kernel
private theorem grade_265 : grade 265 = 11804 := by decide +kernel
private theorem grade_266 : grade 266 = 11275 := by decide +kernel
private theorem grade_267 : grade 267 = 10747 := by decide +kernel
private theorem grade_268 : grade 268 = 10241 := by decide +kernel
private theorem grade_269 : grade 269 = 9757 := by decide +kernel
private theorem grade_270 : grade 270 = 9273 := by decide +kernel
private theorem grade_271 : grade 271 = 8811 := by decide +kernel
private theorem grade_272 : grade 272 = 8370 := by decide +kernel
private theorem grade_273 : grade 273 = 7930 := by decide +kernel
private theorem grade_274 : grade 274 = 7510 := by decide +kernel
private theorem grade_275 : grade 275 = 7110 := by decide +kernel
private theorem grade_276 : grade 276 = 6714 := by decide +kernel
private theorem grade_277 : grade 277 = 6334 := by decide +kernel
private theorem grade_278 : grade 278 = 5973 := by decide +kernel
private theorem grade_279 : grade 279 = 5621 := by decide +kernel
private theorem grade_280 : grade 280 = 5279 := by decide +kernel
private theorem grade_281 : grade 281 = 4955 := by decide +kernel
private theorem grade_282 : grade 282 = 4647 := by decide +kernel
private theorem grade_283 : grade 283 = 4341 := by decide +kernel
private theorem grade_284 : grade 284 = 4052 := by decide +kernel
private theorem grade_285 : grade 285 = 3780 := by decide +kernel
private theorem grade_286 : grade 286 = 3516 := by decide +kernel
private theorem grade_287 : grade 287 = 3260 := by decide +kernel
private theorem grade_288 : grade 288 = 3020 := by decide +kernel
private theorem grade_289 : grade 289 = 2795 := by decide +kernel
private theorem grade_290 : grade 290 = 2575 := by decide +kernel
private theorem grade_291 : grade 291 = 2365 := by decide +kernel
private theorem grade_292 : grade 292 = 2169 := by decide +kernel
private theorem grade_293 : grade 293 = 1987 := by decide +kernel
private theorem grade_294 : grade 294 = 1811 := by decide +kernel
private theorem grade_295 : grade 295 = 1642 := by decide +kernel
private theorem grade_296 : grade 296 = 1486 := by decide +kernel
private theorem grade_297 : grade 297 = 1342 := by decide +kernel
private theorem grade_298 : grade 298 = 1210 := by decide +kernel
private theorem grade_299 : grade 299 = 1078 := by decide +kernel
private theorem grade_300 : grade 300 = 957 := by decide +kernel
private theorem grade_301 : grade 301 = 847 := by decide +kernel
private theorem grade_302 : grade 302 = 747 := by decide +kernel
private theorem grade_303 : grade 303 = 657 := by decide +kernel
private theorem grade_304 : grade 304 = 569 := by decide +kernel
private theorem grade_305 : grade 305 = 488 := by decide +kernel

private theorem grade_table (q : Fin 306) : grade q.val = gradeTable q := by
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
  · exact grade_288
  · exact grade_289
  · exact grade_290
  · exact grade_291
  · exact grade_292
  · exact grade_293
  · exact grade_294
  · exact grade_295
  · exact grade_296
  · exact grade_297
  · exact grade_298
  · exact grade_299
  · exact grade_300
  · exact grade_301
  · exact grade_302
  · exact grade_303
  · exact grade_304
  · exact grade_305

theorem prefix_bound : CJ0.prefixRank source 306 ≤ 41099608 := by
  change (∑ q ∈ range 306, ∑ u ∈ range (322 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 98)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 306, ∑ u ∈ range (322 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = ∑ q : Fin 306, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 306, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 41099608 := by decide +kernel
end Koala7000.ScalarCore
