import ProximityPrize.SubmissionLower.Rescue739Pure12
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bTables24k_GBase

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open K1_13 (Shape InBox)

/- Precomputed `globalOwnW` table (`555` rows `u = 0..554`, each length `14`, scaled by `10^6`). -/


















































































































































































































































































































































































































































































































































































































def goTree (u : ℕ) : List ℕ := (if Nat.ble u 277 then (if Nat.ble u 138 then (if Nat.ble u 69 then (if Nat.ble u 34 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 4 then (if Nat.ble u 2 then (if Nat.ble u 1 then (if Nat.ble u 0 then go_0 else go_1) else go_2) else (if Nat.ble u 3 then go_3 else go_4)) else (if Nat.ble u 6 then (if Nat.ble u 5 then go_5 else go_6) else (if Nat.ble u 7 then go_7 else go_8))) else (if Nat.ble u 13 then (if Nat.ble u 11 then (if Nat.ble u 10 then (if Nat.ble u 9 then go_9 else go_10) else go_11) else (if Nat.ble u 12 then go_12 else go_13)) else (if Nat.ble u 15 then (if Nat.ble u 14 then go_14 else go_15) else (if Nat.ble u 16 then go_16 else go_17)))) else (if Nat.ble u 26 then (if Nat.ble u 22 then (if Nat.ble u 20 then (if Nat.ble u 19 then (if Nat.ble u 18 then go_18 else go_19) else go_20) else (if Nat.ble u 21 then go_21 else go_22)) else (if Nat.ble u 24 then (if Nat.ble u 23 then go_23 else go_24) else (if Nat.ble u 25 then go_25 else go_26))) else (if Nat.ble u 30 then (if Nat.ble u 28 then (if Nat.ble u 27 then go_27 else go_28) else (if Nat.ble u 29 then go_29 else go_30)) else (if Nat.ble u 32 then (if Nat.ble u 31 then go_31 else go_32) else (if Nat.ble u 33 then go_33 else go_34))))) else (if Nat.ble u 52 then (if Nat.ble u 43 then (if Nat.ble u 39 then (if Nat.ble u 37 then (if Nat.ble u 36 then (if Nat.ble u 35 then go_35 else go_36) else go_37) else (if Nat.ble u 38 then go_38 else go_39)) else (if Nat.ble u 41 then (if Nat.ble u 40 then go_40 else go_41) else (if Nat.ble u 42 then go_42 else go_43))) else (if Nat.ble u 48 then (if Nat.ble u 46 then (if Nat.ble u 45 then (if Nat.ble u 44 then go_44 else go_45) else go_46) else (if Nat.ble u 47 then go_47 else go_48)) else (if Nat.ble u 50 then (if Nat.ble u 49 then go_49 else go_50) else (if Nat.ble u 51 then go_51 else go_52)))) else (if Nat.ble u 61 then (if Nat.ble u 57 then (if Nat.ble u 55 then (if Nat.ble u 54 then (if Nat.ble u 53 then go_53 else go_54) else go_55) else (if Nat.ble u 56 then go_56 else go_57)) else (if Nat.ble u 59 then (if Nat.ble u 58 then go_58 else go_59) else (if Nat.ble u 60 then go_60 else go_61))) else (if Nat.ble u 65 then (if Nat.ble u 63 then (if Nat.ble u 62 then go_62 else go_63) else (if Nat.ble u 64 then go_64 else go_65)) else (if Nat.ble u 67 then (if Nat.ble u 66 then go_66 else go_67) else (if Nat.ble u 68 then go_68 else go_69)))))) else (if Nat.ble u 104 then (if Nat.ble u 87 then (if Nat.ble u 78 then (if Nat.ble u 74 then (if Nat.ble u 72 then (if Nat.ble u 71 then (if Nat.ble u 70 then go_70 else go_71) else go_72) else (if Nat.ble u 73 then go_73 else go_74)) else (if Nat.ble u 76 then (if Nat.ble u 75 then go_75 else go_76) else (if Nat.ble u 77 then go_77 else go_78))) else (if Nat.ble u 83 then (if Nat.ble u 81 then (if Nat.ble u 80 then (if Nat.ble u 79 then go_79 else go_80) else go_81) else (if Nat.ble u 82 then go_82 else go_83)) else (if Nat.ble u 85 then (if Nat.ble u 84 then go_84 else go_85) else (if Nat.ble u 86 then go_86 else go_87)))) else (if Nat.ble u 96 then (if Nat.ble u 92 then (if Nat.ble u 90 then (if Nat.ble u 89 then (if Nat.ble u 88 then go_88 else go_89) else go_90) else (if Nat.ble u 91 then go_91 else go_92)) else (if Nat.ble u 94 then (if Nat.ble u 93 then go_93 else go_94) else (if Nat.ble u 95 then go_95 else go_96))) else (if Nat.ble u 100 then (if Nat.ble u 98 then (if Nat.ble u 97 then go_97 else go_98) else (if Nat.ble u 99 then go_99 else go_100)) else (if Nat.ble u 102 then (if Nat.ble u 101 then go_101 else go_102) else (if Nat.ble u 103 then go_103 else go_104))))) else (if Nat.ble u 121 then (if Nat.ble u 113 then (if Nat.ble u 109 then (if Nat.ble u 107 then (if Nat.ble u 106 then (if Nat.ble u 105 then go_105 else go_106) else go_107) else (if Nat.ble u 108 then go_108 else go_109)) else (if Nat.ble u 111 then (if Nat.ble u 110 then go_110 else go_111) else (if Nat.ble u 112 then go_112 else go_113))) else (if Nat.ble u 117 then (if Nat.ble u 115 then (if Nat.ble u 114 then go_114 else go_115) else (if Nat.ble u 116 then go_116 else go_117)) else (if Nat.ble u 119 then (if Nat.ble u 118 then go_118 else go_119) else (if Nat.ble u 120 then go_120 else go_121)))) else (if Nat.ble u 130 then (if Nat.ble u 126 then (if Nat.ble u 124 then (if Nat.ble u 123 then (if Nat.ble u 122 then go_122 else go_123) else go_124) else (if Nat.ble u 125 then go_125 else go_126)) else (if Nat.ble u 128 then (if Nat.ble u 127 then go_127 else go_128) else (if Nat.ble u 129 then go_129 else go_130))) else (if Nat.ble u 134 then (if Nat.ble u 132 then (if Nat.ble u 131 then go_131 else go_132) else (if Nat.ble u 133 then go_133 else go_134)) else (if Nat.ble u 136 then (if Nat.ble u 135 then go_135 else go_136) else (if Nat.ble u 137 then go_137 else go_138))))))) else (if Nat.ble u 208 then (if Nat.ble u 173 then (if Nat.ble u 156 then (if Nat.ble u 147 then (if Nat.ble u 143 then (if Nat.ble u 141 then (if Nat.ble u 140 then (if Nat.ble u 139 then go_139 else go_140) else go_141) else (if Nat.ble u 142 then go_142 else go_143)) else (if Nat.ble u 145 then (if Nat.ble u 144 then go_144 else go_145) else (if Nat.ble u 146 then go_146 else go_147))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then (if Nat.ble u 148 then go_148 else go_149) else go_150) else (if Nat.ble u 151 then go_151 else go_152)) else (if Nat.ble u 154 then (if Nat.ble u 153 then go_153 else go_154) else (if Nat.ble u 155 then go_155 else go_156)))) else (if Nat.ble u 165 then (if Nat.ble u 161 then (if Nat.ble u 159 then (if Nat.ble u 158 then (if Nat.ble u 157 then go_157 else go_158) else go_159) else (if Nat.ble u 160 then go_160 else go_161)) else (if Nat.ble u 163 then (if Nat.ble u 162 then go_162 else go_163) else (if Nat.ble u 164 then go_164 else go_165))) else (if Nat.ble u 169 then (if Nat.ble u 167 then (if Nat.ble u 166 then go_166 else go_167) else (if Nat.ble u 168 then go_168 else go_169)) else (if Nat.ble u 171 then (if Nat.ble u 170 then go_170 else go_171) else (if Nat.ble u 172 then go_172 else go_173))))) else (if Nat.ble u 191 then (if Nat.ble u 182 then (if Nat.ble u 178 then (if Nat.ble u 176 then (if Nat.ble u 175 then (if Nat.ble u 174 then go_174 else go_175) else go_176) else (if Nat.ble u 177 then go_177 else go_178)) else (if Nat.ble u 180 then (if Nat.ble u 179 then go_179 else go_180) else (if Nat.ble u 181 then go_181 else go_182))) else (if Nat.ble u 187 then (if Nat.ble u 185 then (if Nat.ble u 184 then (if Nat.ble u 183 then go_183 else go_184) else go_185) else (if Nat.ble u 186 then go_186 else go_187)) else (if Nat.ble u 189 then (if Nat.ble u 188 then go_188 else go_189) else (if Nat.ble u 190 then go_190 else go_191)))) else (if Nat.ble u 200 then (if Nat.ble u 196 then (if Nat.ble u 194 then (if Nat.ble u 193 then (if Nat.ble u 192 then go_192 else go_193) else go_194) else (if Nat.ble u 195 then go_195 else go_196)) else (if Nat.ble u 198 then (if Nat.ble u 197 then go_197 else go_198) else (if Nat.ble u 199 then go_199 else go_200))) else (if Nat.ble u 204 then (if Nat.ble u 202 then (if Nat.ble u 201 then go_201 else go_202) else (if Nat.ble u 203 then go_203 else go_204)) else (if Nat.ble u 206 then (if Nat.ble u 205 then go_205 else go_206) else (if Nat.ble u 207 then go_207 else go_208)))))) else (if Nat.ble u 243 then (if Nat.ble u 226 then (if Nat.ble u 217 then (if Nat.ble u 213 then (if Nat.ble u 211 then (if Nat.ble u 210 then (if Nat.ble u 209 then go_209 else go_210) else go_211) else (if Nat.ble u 212 then go_212 else go_213)) else (if Nat.ble u 215 then (if Nat.ble u 214 then go_214 else go_215) else (if Nat.ble u 216 then go_216 else go_217))) else (if Nat.ble u 222 then (if Nat.ble u 220 then (if Nat.ble u 219 then (if Nat.ble u 218 then go_218 else go_219) else go_220) else (if Nat.ble u 221 then go_221 else go_222)) else (if Nat.ble u 224 then (if Nat.ble u 223 then go_223 else go_224) else (if Nat.ble u 225 then go_225 else go_226)))) else (if Nat.ble u 235 then (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then (if Nat.ble u 227 then go_227 else go_228) else go_229) else (if Nat.ble u 230 then go_230 else go_231)) else (if Nat.ble u 233 then (if Nat.ble u 232 then go_232 else go_233) else (if Nat.ble u 234 then go_234 else go_235))) else (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then go_236 else go_237) else (if Nat.ble u 238 then go_238 else go_239)) else (if Nat.ble u 241 then (if Nat.ble u 240 then go_240 else go_241) else (if Nat.ble u 242 then go_242 else go_243))))) else (if Nat.ble u 260 then (if Nat.ble u 252 then (if Nat.ble u 248 then (if Nat.ble u 246 then (if Nat.ble u 245 then (if Nat.ble u 244 then go_244 else go_245) else go_246) else (if Nat.ble u 247 then go_247 else go_248)) else (if Nat.ble u 250 then (if Nat.ble u 249 then go_249 else go_250) else (if Nat.ble u 251 then go_251 else go_252))) else (if Nat.ble u 256 then (if Nat.ble u 254 then (if Nat.ble u 253 then go_253 else go_254) else (if Nat.ble u 255 then go_255 else go_256)) else (if Nat.ble u 258 then (if Nat.ble u 257 then go_257 else go_258) else (if Nat.ble u 259 then go_259 else go_260)))) else (if Nat.ble u 269 then (if Nat.ble u 265 then (if Nat.ble u 263 then (if Nat.ble u 262 then (if Nat.ble u 261 then go_261 else go_262) else go_263) else (if Nat.ble u 264 then go_264 else go_265)) else (if Nat.ble u 267 then (if Nat.ble u 266 then go_266 else go_267) else (if Nat.ble u 268 then go_268 else go_269))) else (if Nat.ble u 273 then (if Nat.ble u 271 then (if Nat.ble u 270 then go_270 else go_271) else (if Nat.ble u 272 then go_272 else go_273)) else (if Nat.ble u 275 then (if Nat.ble u 274 then go_274 else go_275) else (if Nat.ble u 276 then go_276 else go_277)))))))) else (if Nat.ble u 416 then (if Nat.ble u 347 then (if Nat.ble u 312 then (if Nat.ble u 295 then (if Nat.ble u 286 then (if Nat.ble u 282 then (if Nat.ble u 280 then (if Nat.ble u 279 then (if Nat.ble u 278 then go_278 else go_279) else go_280) else (if Nat.ble u 281 then go_281 else go_282)) else (if Nat.ble u 284 then (if Nat.ble u 283 then go_283 else go_284) else (if Nat.ble u 285 then go_285 else go_286))) else (if Nat.ble u 291 then (if Nat.ble u 289 then (if Nat.ble u 288 then (if Nat.ble u 287 then go_287 else go_288) else go_289) else (if Nat.ble u 290 then go_290 else go_291)) else (if Nat.ble u 293 then (if Nat.ble u 292 then go_292 else go_293) else (if Nat.ble u 294 then go_294 else go_295)))) else (if Nat.ble u 304 then (if Nat.ble u 300 then (if Nat.ble u 298 then (if Nat.ble u 297 then (if Nat.ble u 296 then go_296 else go_297) else go_298) else (if Nat.ble u 299 then go_299 else go_300)) else (if Nat.ble u 302 then (if Nat.ble u 301 then go_301 else go_302) else (if Nat.ble u 303 then go_303 else go_304))) else (if Nat.ble u 308 then (if Nat.ble u 306 then (if Nat.ble u 305 then go_305 else go_306) else (if Nat.ble u 307 then go_307 else go_308)) else (if Nat.ble u 310 then (if Nat.ble u 309 then go_309 else go_310) else (if Nat.ble u 311 then go_311 else go_312))))) else (if Nat.ble u 330 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then (if Nat.ble u 314 then (if Nat.ble u 313 then go_313 else go_314) else go_315) else (if Nat.ble u 316 then go_316 else go_317)) else (if Nat.ble u 319 then (if Nat.ble u 318 then go_318 else go_319) else (if Nat.ble u 320 then go_320 else go_321))) else (if Nat.ble u 326 then (if Nat.ble u 324 then (if Nat.ble u 323 then (if Nat.ble u 322 then go_322 else go_323) else go_324) else (if Nat.ble u 325 then go_325 else go_326)) else (if Nat.ble u 328 then (if Nat.ble u 327 then go_327 else go_328) else (if Nat.ble u 329 then go_329 else go_330)))) else (if Nat.ble u 339 then (if Nat.ble u 335 then (if Nat.ble u 333 then (if Nat.ble u 332 then (if Nat.ble u 331 then go_331 else go_332) else go_333) else (if Nat.ble u 334 then go_334 else go_335)) else (if Nat.ble u 337 then (if Nat.ble u 336 then go_336 else go_337) else (if Nat.ble u 338 then go_338 else go_339))) else (if Nat.ble u 343 then (if Nat.ble u 341 then (if Nat.ble u 340 then go_340 else go_341) else (if Nat.ble u 342 then go_342 else go_343)) else (if Nat.ble u 345 then (if Nat.ble u 344 then go_344 else go_345) else (if Nat.ble u 346 then go_346 else go_347)))))) else (if Nat.ble u 382 then (if Nat.ble u 365 then (if Nat.ble u 356 then (if Nat.ble u 352 then (if Nat.ble u 350 then (if Nat.ble u 349 then (if Nat.ble u 348 then go_348 else go_349) else go_350) else (if Nat.ble u 351 then go_351 else go_352)) else (if Nat.ble u 354 then (if Nat.ble u 353 then go_353 else go_354) else (if Nat.ble u 355 then go_355 else go_356))) else (if Nat.ble u 361 then (if Nat.ble u 359 then (if Nat.ble u 358 then (if Nat.ble u 357 then go_357 else go_358) else go_359) else (if Nat.ble u 360 then go_360 else go_361)) else (if Nat.ble u 363 then (if Nat.ble u 362 then go_362 else go_363) else (if Nat.ble u 364 then go_364 else go_365)))) else (if Nat.ble u 374 then (if Nat.ble u 370 then (if Nat.ble u 368 then (if Nat.ble u 367 then (if Nat.ble u 366 then go_366 else go_367) else go_368) else (if Nat.ble u 369 then go_369 else go_370)) else (if Nat.ble u 372 then (if Nat.ble u 371 then go_371 else go_372) else (if Nat.ble u 373 then go_373 else go_374))) else (if Nat.ble u 378 then (if Nat.ble u 376 then (if Nat.ble u 375 then go_375 else go_376) else (if Nat.ble u 377 then go_377 else go_378)) else (if Nat.ble u 380 then (if Nat.ble u 379 then go_379 else go_380) else (if Nat.ble u 381 then go_381 else go_382))))) else (if Nat.ble u 399 then (if Nat.ble u 391 then (if Nat.ble u 387 then (if Nat.ble u 385 then (if Nat.ble u 384 then (if Nat.ble u 383 then go_383 else go_384) else go_385) else (if Nat.ble u 386 then go_386 else go_387)) else (if Nat.ble u 389 then (if Nat.ble u 388 then go_388 else go_389) else (if Nat.ble u 390 then go_390 else go_391))) else (if Nat.ble u 395 then (if Nat.ble u 393 then (if Nat.ble u 392 then go_392 else go_393) else (if Nat.ble u 394 then go_394 else go_395)) else (if Nat.ble u 397 then (if Nat.ble u 396 then go_396 else go_397) else (if Nat.ble u 398 then go_398 else go_399)))) else (if Nat.ble u 408 then (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then (if Nat.ble u 400 then go_400 else go_401) else go_402) else (if Nat.ble u 403 then go_403 else go_404)) else (if Nat.ble u 406 then (if Nat.ble u 405 then go_405 else go_406) else (if Nat.ble u 407 then go_407 else go_408))) else (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then go_409 else go_410) else (if Nat.ble u 411 then go_411 else go_412)) else (if Nat.ble u 414 then (if Nat.ble u 413 then go_413 else go_414) else (if Nat.ble u 415 then go_415 else go_416))))))) else (if Nat.ble u 485 then (if Nat.ble u 451 then (if Nat.ble u 434 then (if Nat.ble u 425 then (if Nat.ble u 421 then (if Nat.ble u 419 then (if Nat.ble u 418 then (if Nat.ble u 417 then go_417 else go_418) else go_419) else (if Nat.ble u 420 then go_420 else go_421)) else (if Nat.ble u 423 then (if Nat.ble u 422 then go_422 else go_423) else (if Nat.ble u 424 then go_424 else go_425))) else (if Nat.ble u 430 then (if Nat.ble u 428 then (if Nat.ble u 427 then (if Nat.ble u 426 then go_426 else go_427) else go_428) else (if Nat.ble u 429 then go_429 else go_430)) else (if Nat.ble u 432 then (if Nat.ble u 431 then go_431 else go_432) else (if Nat.ble u 433 then go_433 else go_434)))) else (if Nat.ble u 443 then (if Nat.ble u 439 then (if Nat.ble u 437 then (if Nat.ble u 436 then (if Nat.ble u 435 then go_435 else go_436) else go_437) else (if Nat.ble u 438 then go_438 else go_439)) else (if Nat.ble u 441 then (if Nat.ble u 440 then go_440 else go_441) else (if Nat.ble u 442 then go_442 else go_443))) else (if Nat.ble u 447 then (if Nat.ble u 445 then (if Nat.ble u 444 then go_444 else go_445) else (if Nat.ble u 446 then go_446 else go_447)) else (if Nat.ble u 449 then (if Nat.ble u 448 then go_448 else go_449) else (if Nat.ble u 450 then go_450 else go_451))))) else (if Nat.ble u 468 then (if Nat.ble u 460 then (if Nat.ble u 456 then (if Nat.ble u 454 then (if Nat.ble u 453 then (if Nat.ble u 452 then go_452 else go_453) else go_454) else (if Nat.ble u 455 then go_455 else go_456)) else (if Nat.ble u 458 then (if Nat.ble u 457 then go_457 else go_458) else (if Nat.ble u 459 then go_459 else go_460))) else (if Nat.ble u 464 then (if Nat.ble u 462 then (if Nat.ble u 461 then go_461 else go_462) else (if Nat.ble u 463 then go_463 else go_464)) else (if Nat.ble u 466 then (if Nat.ble u 465 then go_465 else go_466) else (if Nat.ble u 467 then go_467 else go_468)))) else (if Nat.ble u 477 then (if Nat.ble u 473 then (if Nat.ble u 471 then (if Nat.ble u 470 then (if Nat.ble u 469 then go_469 else go_470) else go_471) else (if Nat.ble u 472 then go_472 else go_473)) else (if Nat.ble u 475 then (if Nat.ble u 474 then go_474 else go_475) else (if Nat.ble u 476 then go_476 else go_477))) else (if Nat.ble u 481 then (if Nat.ble u 479 then (if Nat.ble u 478 then go_478 else go_479) else (if Nat.ble u 480 then go_480 else go_481)) else (if Nat.ble u 483 then (if Nat.ble u 482 then go_482 else go_483) else (if Nat.ble u 484 then go_484 else go_485)))))) else (if Nat.ble u 520 then (if Nat.ble u 503 then (if Nat.ble u 494 then (if Nat.ble u 490 then (if Nat.ble u 488 then (if Nat.ble u 487 then (if Nat.ble u 486 then go_486 else go_487) else go_488) else (if Nat.ble u 489 then go_489 else go_490)) else (if Nat.ble u 492 then (if Nat.ble u 491 then go_491 else go_492) else (if Nat.ble u 493 then go_493 else go_494))) else (if Nat.ble u 499 then (if Nat.ble u 497 then (if Nat.ble u 496 then (if Nat.ble u 495 then go_495 else go_496) else go_497) else (if Nat.ble u 498 then go_498 else go_499)) else (if Nat.ble u 501 then (if Nat.ble u 500 then go_500 else go_501) else (if Nat.ble u 502 then go_502 else go_503)))) else (if Nat.ble u 512 then (if Nat.ble u 508 then (if Nat.ble u 506 then (if Nat.ble u 505 then (if Nat.ble u 504 then go_504 else go_505) else go_506) else (if Nat.ble u 507 then go_507 else go_508)) else (if Nat.ble u 510 then (if Nat.ble u 509 then go_509 else go_510) else (if Nat.ble u 511 then go_511 else go_512))) else (if Nat.ble u 516 then (if Nat.ble u 514 then (if Nat.ble u 513 then go_513 else go_514) else (if Nat.ble u 515 then go_515 else go_516)) else (if Nat.ble u 518 then (if Nat.ble u 517 then go_517 else go_518) else (if Nat.ble u 519 then go_519 else go_520))))) else (if Nat.ble u 537 then (if Nat.ble u 529 then (if Nat.ble u 525 then (if Nat.ble u 523 then (if Nat.ble u 522 then (if Nat.ble u 521 then go_521 else go_522) else go_523) else (if Nat.ble u 524 then go_524 else go_525)) else (if Nat.ble u 527 then (if Nat.ble u 526 then go_526 else go_527) else (if Nat.ble u 528 then go_528 else go_529))) else (if Nat.ble u 533 then (if Nat.ble u 531 then (if Nat.ble u 530 then go_530 else go_531) else (if Nat.ble u 532 then go_532 else go_533)) else (if Nat.ble u 535 then (if Nat.ble u 534 then go_534 else go_535) else (if Nat.ble u 536 then go_536 else go_537)))) else (if Nat.ble u 546 then (if Nat.ble u 542 then (if Nat.ble u 540 then (if Nat.ble u 539 then (if Nat.ble u 538 then go_538 else go_539) else go_540) else (if Nat.ble u 541 then go_541 else go_542)) else (if Nat.ble u 544 then (if Nat.ble u 543 then go_543 else go_544) else (if Nat.ble u 545 then go_545 else go_546))) else (if Nat.ble u 550 then (if Nat.ble u 548 then (if Nat.ble u 547 then go_547 else go_548) else (if Nat.ble u 549 then go_549 else go_550)) else (if Nat.ble u 552 then (if Nat.ble u 551 then go_551 else go_552) else (if Nat.ble u 553 then go_553 else go_554)))))))))
def capTree (u : ℕ) : ℕ := (if Nat.ble u 277 then (if Nat.ble u 138 then (if Nat.ble u 69 then (if Nat.ble u 34 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 4 then (if Nat.ble u 2 then (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 1) else 2) else (if Nat.ble u 3 then 3 else 4)) else (if Nat.ble u 6 then (if Nat.ble u 5 then 5 else 6) else (if Nat.ble u 7 then 7 else 8))) else (if Nat.ble u 13 then (if Nat.ble u 11 then (if Nat.ble u 10 then (if Nat.ble u 9 then 9 else 10) else 11) else (if Nat.ble u 12 then 12 else 13)) else (if Nat.ble u 15 then (if Nat.ble u 14 then 14 else 15) else (if Nat.ble u 16 then 16 else 17)))) else (if Nat.ble u 26 then (if Nat.ble u 22 then (if Nat.ble u 20 then (if Nat.ble u 19 then (if Nat.ble u 18 then 18 else 19) else 20) else (if Nat.ble u 21 then 21 else 22)) else (if Nat.ble u 24 then (if Nat.ble u 23 then 23 else 24) else (if Nat.ble u 25 then 25 else 26))) else (if Nat.ble u 30 then (if Nat.ble u 28 then (if Nat.ble u 27 then 27 else 28) else (if Nat.ble u 29 then 29 else 30)) else (if Nat.ble u 32 then (if Nat.ble u 31 then 31 else 32) else (if Nat.ble u 33 then 33 else 34))))) else (if Nat.ble u 52 then (if Nat.ble u 43 then (if Nat.ble u 39 then (if Nat.ble u 37 then (if Nat.ble u 36 then (if Nat.ble u 35 then 35 else 36) else 37) else (if Nat.ble u 38 then 38 else 39)) else (if Nat.ble u 41 then (if Nat.ble u 40 then 40 else 41) else (if Nat.ble u 42 then 42 else 43))) else (if Nat.ble u 48 then (if Nat.ble u 46 then (if Nat.ble u 45 then (if Nat.ble u 44 then 44 else 45) else 46) else (if Nat.ble u 47 then 47 else 48)) else (if Nat.ble u 50 then (if Nat.ble u 49 then 49 else 50) else (if Nat.ble u 51 then 51 else 52)))) else (if Nat.ble u 61 then (if Nat.ble u 57 then (if Nat.ble u 55 then (if Nat.ble u 54 then (if Nat.ble u 53 then 53 else 54) else 55) else (if Nat.ble u 56 then 56 else 57)) else (if Nat.ble u 59 then (if Nat.ble u 58 then 58 else 59) else (if Nat.ble u 60 then 60 else 140))) else (if Nat.ble u 65 then (if Nat.ble u 63 then (if Nat.ble u 62 then 220 else 300) else (if Nat.ble u 64 then 380 else 460)) else (if Nat.ble u 67 then (if Nat.ble u 66 then 540 else 620) else (if Nat.ble u 68 then 700 else 780)))))) else (if Nat.ble u 104 then (if Nat.ble u 87 then (if Nat.ble u 78 then (if Nat.ble u 74 then (if Nat.ble u 72 then (if Nat.ble u 71 then (if Nat.ble u 70 then 860 else 940) else 1020) else (if Nat.ble u 73 then 1100 else 1180)) else (if Nat.ble u 76 then (if Nat.ble u 75 then 1260 else 1340) else (if Nat.ble u 77 then 1420 else 1500))) else (if Nat.ble u 83 then (if Nat.ble u 81 then (if Nat.ble u 80 then (if Nat.ble u 79 then 1580 else 1660) else 1740) else (if Nat.ble u 82 then 1820 else 1900)) else (if Nat.ble u 85 then (if Nat.ble u 84 then 1980 else 2060) else (if Nat.ble u 86 then 2140 else 2178)))) else (if Nat.ble u 96 then (if Nat.ble u 92 then (if Nat.ble u 90 then (if Nat.ble u 89 then (if Nat.ble u 88 then 2216 else 2254) else 2292) else (if Nat.ble u 91 then 2293 else 2294)) else (if Nat.ble u 94 then (if Nat.ble u 93 then 2295 else 2296) else (if Nat.ble u 95 then 2297 else 2298))) else (if Nat.ble u 100 then (if Nat.ble u 98 then (if Nat.ble u 97 then 2299 else 2300) else (if Nat.ble u 99 then 2301 else 2302)) else (if Nat.ble u 102 then (if Nat.ble u 101 then 2303 else 2304) else (if Nat.ble u 103 then 2305 else 2306))))) else (if Nat.ble u 121 then (if Nat.ble u 113 then (if Nat.ble u 109 then (if Nat.ble u 107 then (if Nat.ble u 106 then (if Nat.ble u 105 then 2307 else 2308) else 2309) else (if Nat.ble u 108 then 2310 else 2311)) else (if Nat.ble u 111 then (if Nat.ble u 110 then 2312 else 2313) else (if Nat.ble u 112 then 2314 else 2315))) else (if Nat.ble u 117 then (if Nat.ble u 115 then (if Nat.ble u 114 then 2316 else 2317) else (if Nat.ble u 116 then 2318 else 2319)) else (if Nat.ble u 119 then (if Nat.ble u 118 then 2320 else 2321) else (if Nat.ble u 120 then 2322 else 2323)))) else (if Nat.ble u 130 then (if Nat.ble u 126 then (if Nat.ble u 124 then (if Nat.ble u 123 then (if Nat.ble u 122 then 2324 else 2325) else 2326) else (if Nat.ble u 125 then 2327 else 2328)) else (if Nat.ble u 128 then (if Nat.ble u 127 then 2329 else 2330) else (if Nat.ble u 129 then 2331 else 2332))) else (if Nat.ble u 134 then (if Nat.ble u 132 then (if Nat.ble u 131 then 2333 else 2334) else (if Nat.ble u 133 then 2335 else 2336)) else (if Nat.ble u 136 then (if Nat.ble u 135 then 2337 else 2338) else (if Nat.ble u 137 then 2339 else 2340))))))) else (if Nat.ble u 208 then (if Nat.ble u 173 then (if Nat.ble u 156 then (if Nat.ble u 147 then (if Nat.ble u 143 then (if Nat.ble u 141 then (if Nat.ble u 140 then (if Nat.ble u 139 then 2341 else 2342) else 2343) else (if Nat.ble u 142 then 2344 else 2345)) else (if Nat.ble u 145 then (if Nat.ble u 144 then 2346 else 2347) else (if Nat.ble u 146 then 2348 else 2349))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then (if Nat.ble u 148 then 2360 else 2440) else 2520) else (if Nat.ble u 151 then 2600 else 2680)) else (if Nat.ble u 154 then (if Nat.ble u 153 then 2760 else 2840) else (if Nat.ble u 155 then 2920 else 3000)))) else (if Nat.ble u 165 then (if Nat.ble u 161 then (if Nat.ble u 159 then (if Nat.ble u 158 then (if Nat.ble u 157 then 3080 else 3160) else 3240) else (if Nat.ble u 160 then 3320 else 3400)) else (if Nat.ble u 163 then (if Nat.ble u 162 then 3480 else 3560) else (if Nat.ble u 164 then 3640 else 3720))) else (if Nat.ble u 169 then (if Nat.ble u 167 then (if Nat.ble u 166 then 3800 else 3880) else (if Nat.ble u 168 then 3960 else 4040)) else (if Nat.ble u 171 then (if Nat.ble u 170 then 4120 else 4200) else (if Nat.ble u 172 then 4280 else 4318))))) else (if Nat.ble u 191 then (if Nat.ble u 182 then (if Nat.ble u 178 then (if Nat.ble u 176 then (if Nat.ble u 175 then (if Nat.ble u 174 then 4356 else 4394) else 4432) else (if Nat.ble u 177 then 4470 else 4508)) else (if Nat.ble u 180 then (if Nat.ble u 179 then 4546 else 4584) else (if Nat.ble u 181 then 4585 else 4586))) else (if Nat.ble u 187 then (if Nat.ble u 185 then (if Nat.ble u 184 then (if Nat.ble u 183 then 4587 else 4588) else 4589) else (if Nat.ble u 186 then 4590 else 4591)) else (if Nat.ble u 189 then (if Nat.ble u 188 then 4592 else 4593) else (if Nat.ble u 190 then 4594 else 4595)))) else (if Nat.ble u 200 then (if Nat.ble u 196 then (if Nat.ble u 194 then (if Nat.ble u 193 then (if Nat.ble u 192 then 4596 else 4597) else 4598) else (if Nat.ble u 195 then 4599 else 4600)) else (if Nat.ble u 198 then (if Nat.ble u 197 then 4601 else 4602) else (if Nat.ble u 199 then 4603 else 4604))) else (if Nat.ble u 204 then (if Nat.ble u 202 then (if Nat.ble u 201 then 4605 else 4606) else (if Nat.ble u 203 then 4607 else 4608)) else (if Nat.ble u 206 then (if Nat.ble u 205 then 4609 else 4610) else (if Nat.ble u 207 then 4630 else 4700)))))) else (if Nat.ble u 243 then (if Nat.ble u 226 then (if Nat.ble u 217 then (if Nat.ble u 213 then (if Nat.ble u 211 then (if Nat.ble u 210 then (if Nat.ble u 209 then 4767 else 4833) else 4902) else (if Nat.ble u 212 then 4969 else 5037)) else (if Nat.ble u 215 then (if Nat.ble u 214 then 5108 else 5183) else (if Nat.ble u 216 then 5257 else 5330))) else (if Nat.ble u 222 then (if Nat.ble u 220 then (if Nat.ble u 219 then (if Nat.ble u 218 then 5403 else 5476) else 5548) else (if Nat.ble u 221 then 5622 else 5696)) else (if Nat.ble u 224 then (if Nat.ble u 223 then 5777 else 5858) else (if Nat.ble u 225 then 5937 else 6017)))) else (if Nat.ble u 235 then (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then (if Nat.ble u 227 then 6096 else 6175) else 6254) else (if Nat.ble u 230 then 6334 else 6420)) else (if Nat.ble u 233 then (if Nat.ble u 232 then 6505 else 6591) else (if Nat.ble u 234 then 6677 else 6764))) else (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then 6849 else 6933) else (if Nat.ble u 238 then 7018 else 7109)) else (if Nat.ble u 241 then (if Nat.ble u 240 then 7200 else 7292) else (if Nat.ble u 242 then 7388 else 7479))))) else (if Nat.ble u 260 then (if Nat.ble u 252 then (if Nat.ble u 248 then (if Nat.ble u 246 then (if Nat.ble u 245 then (if Nat.ble u 244 then 7571 else 7663) else 7754) else (if Nat.ble u 247 then 7849 else 7949)) else (if Nat.ble u 250 then (if Nat.ble u 249 then 8046 else 8145) else (if Nat.ble u 251 then 8243 else 8342))) else (if Nat.ble u 256 then (if Nat.ble u 254 then (if Nat.ble u 253 then 8437 else 8533) else (if Nat.ble u 255 then 8632 else 8738)) else (if Nat.ble u 258 then (if Nat.ble u 257 then 8841 else 8945) else (if Nat.ble u 259 then 9047 else 9150)))) else (if Nat.ble u 269 then (if Nat.ble u 265 then (if Nat.ble u 263 then (if Nat.ble u 262 then (if Nat.ble u 261 then 9253 else 9358) else 9457) else (if Nat.ble u 264 then 9570 else 9684)) else (if Nat.ble u 267 then (if Nat.ble u 266 then 9794 else 9904) else (if Nat.ble u 268 then 10016 else 10124))) else (if Nat.ble u 273 then (if Nat.ble u 271 then (if Nat.ble u 270 then 10235 else 10343) else (if Nat.ble u 272 then 10457 else 10577)) else (if Nat.ble u 275 then (if Nat.ble u 274 then 10697 else 10816) else (if Nat.ble u 276 then 10936 else 11056)))))))) else (if Nat.ble u 416 then (if Nat.ble u 347 then (if Nat.ble u 312 then (if Nat.ble u 295 then (if Nat.ble u 286 then (if Nat.ble u 282 then (if Nat.ble u 280 then (if Nat.ble u 279 then (if Nat.ble u 278 then 11173 else 11286) else 11409) else (if Nat.ble u 281 then 12410 else 12459)) else (if Nat.ble u 284 then (if Nat.ble u 283 then 12460 else 12510) else (if Nat.ble u 285 then 12559 else 12560))) else (if Nat.ble u 291 then (if Nat.ble u 289 then (if Nat.ble u 288 then (if Nat.ble u 287 then 12609 else 12610) else 12659) else (if Nat.ble u 290 then 12660 else 12710)) else (if Nat.ble u 293 then (if Nat.ble u 292 then 12760 else 12809) else (if Nat.ble u 294 then 12810 else 12859)))) else (if Nat.ble u 304 then (if Nat.ble u 300 then (if Nat.ble u 298 then (if Nat.ble u 297 then (if Nat.ble u 296 then 12860 else 12910) else 12959) else (if Nat.ble u 299 then 12960 else 13010)) else (if Nat.ble u 302 then (if Nat.ble u 301 then 13060 else 13109) else (if Nat.ble u 303 then 13110 else 13160))) else (if Nat.ble u 308 then (if Nat.ble u 306 then (if Nat.ble u 305 then 13210 else 13258) else (if Nat.ble u 307 then 13259 else 13260)) else (if Nat.ble u 310 then (if Nat.ble u 309 then 13310 else 13360) else (if Nat.ble u 311 then 13409 else 13410))))) else (if Nat.ble u 330 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then (if Nat.ble u 314 then (if Nat.ble u 313 then 13460 else 13510) else 13559) else (if Nat.ble u 316 then 13560 else 13609)) else (if Nat.ble u 319 then (if Nat.ble u 318 then 13610 else 13660) else (if Nat.ble u 320 then 13709 else 13710))) else (if Nat.ble u 326 then (if Nat.ble u 324 then (if Nat.ble u 323 then (if Nat.ble u 322 then 13760 else 13810) else 13860) else (if Nat.ble u 325 then 13909 else 13910)) else (if Nat.ble u 328 then (if Nat.ble u 327 then 13960 else 14010) else (if Nat.ble u 329 then 14059 else 14060)))) else (if Nat.ble u 339 then (if Nat.ble u 335 then (if Nat.ble u 333 then (if Nat.ble u 332 then (if Nat.ble u 331 then 14110 else 14158) else 14159) else (if Nat.ble u 334 then 14160 else 14210)) else (if Nat.ble u 337 then (if Nat.ble u 336 then 14260 else 14310) else (if Nat.ble u 338 then 14360 else 14409))) else (if Nat.ble u 343 then (if Nat.ble u 341 then (if Nat.ble u 340 then 14410 else 17459) else (if Nat.ble u 342 then 17460 else 17510)) else (if Nat.ble u 345 then (if Nat.ble u 344 then 17559 else 17560) else (if Nat.ble u 346 then 17610 else 17659)))))) else (if Nat.ble u 382 then (if Nat.ble u 365 then (if Nat.ble u 356 then (if Nat.ble u 352 then (if Nat.ble u 350 then (if Nat.ble u 349 then (if Nat.ble u 348 then 17660 else 17710) else 17759) else (if Nat.ble u 351 then 17760 else 17809)) else (if Nat.ble u 354 then (if Nat.ble u 353 then 17810 else 17859) else (if Nat.ble u 355 then 17860 else 17909))) else (if Nat.ble u 361 then (if Nat.ble u 359 then (if Nat.ble u 358 then (if Nat.ble u 357 then 17910 else 17959) else 17960) else (if Nat.ble u 360 then 18009 else 18010)) else (if Nat.ble u 363 then (if Nat.ble u 362 then 18060 else 18109) else (if Nat.ble u 364 then 18110 else 18159)))) else (if Nat.ble u 374 then (if Nat.ble u 370 then (if Nat.ble u 368 then (if Nat.ble u 367 then (if Nat.ble u 366 then 18160 else 18209) else 18210) else (if Nat.ble u 369 then 18260 else 18310)) else (if Nat.ble u 372 then (if Nat.ble u 371 then 18359 else 18360) else (if Nat.ble u 373 then 18409 else 18410))) else (if Nat.ble u 378 then (if Nat.ble u 376 then (if Nat.ble u 375 then 20759 else 20760) else (if Nat.ble u 377 then 20810 else 20859)) else (if Nat.ble u 380 then (if Nat.ble u 379 then 20860 else 20907) else (if Nat.ble u 381 then 20908 else 20909))))) else (if Nat.ble u 399 then (if Nat.ble u 391 then (if Nat.ble u 387 then (if Nat.ble u 385 then (if Nat.ble u 384 then (if Nat.ble u 383 then 20910 else 20959) else 20960) else (if Nat.ble u 386 then 21009 else 21010)) else (if Nat.ble u 389 then (if Nat.ble u 388 then 21060 else 21109) else (if Nat.ble u 390 then 21110 else 21157))) else (if Nat.ble u 395 then (if Nat.ble u 393 then (if Nat.ble u 392 then 21158 else 21159) else (if Nat.ble u 394 then 21160 else 21210)) else (if Nat.ble u 397 then (if Nat.ble u 396 then 21260 else 21309) else (if Nat.ble u 398 then 21310 else 21360)))) else (if Nat.ble u 408 then (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then (if Nat.ble u 400 then 21409 else 21410) else 23059) else (if Nat.ble u 403 then 23060 else 23108)) else (if Nat.ble u 406 then (if Nat.ble u 405 then 23109 else 23110) else (if Nat.ble u 407 then 23158 else 23159))) else (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then 23160 else 23208) else (if Nat.ble u 411 then 23209 else 23210)) else (if Nat.ble u 414 then (if Nat.ble u 413 then 24107 else 24108) else (if Nat.ble u 415 then 24109 else 24110))))))) else (if Nat.ble u 485 then (if Nat.ble u 451 then (if Nat.ble u 434 then (if Nat.ble u 425 then (if Nat.ble u 421 then (if Nat.ble u 419 then (if Nat.ble u 418 then (if Nat.ble u 417 then 24157 else 24158) else 24159) else (if Nat.ble u 420 then 24160 else 24208)) else (if Nat.ble u 423 then (if Nat.ble u 422 then 24209 else 24210) else (if Nat.ble u 424 then 24258 else 24259))) else (if Nat.ble u 430 then (if Nat.ble u 428 then (if Nat.ble u 427 then (if Nat.ble u 426 then 24260 else 24308) else 24309) else (if Nat.ble u 429 then 24310 else 24358)) else (if Nat.ble u 432 then (if Nat.ble u 431 then 24359 else 24360) else (if Nat.ble u 433 then 24407 else 24408)))) else (if Nat.ble u 443 then (if Nat.ble u 439 then (if Nat.ble u 437 then (if Nat.ble u 436 then (if Nat.ble u 435 then 24409 else 24410) else 24950) else (if Nat.ble u 438 then 24956 else 24962)) else (if Nat.ble u 441 then (if Nat.ble u 440 then 24968 else 24974) else (if Nat.ble u 442 then 24980 else 24986))) else (if Nat.ble u 447 then (if Nat.ble u 445 then (if Nat.ble u 444 then 24992 else 24998) else (if Nat.ble u 446 then 25004 else 25010)) else (if Nat.ble u 449 then (if Nat.ble u 448 then 25016 else 25022) else (if Nat.ble u 450 then 25028 else 25034))))) else (if Nat.ble u 468 then (if Nat.ble u 460 then (if Nat.ble u 456 then (if Nat.ble u 454 then (if Nat.ble u 453 then (if Nat.ble u 452 then 25040 else 25046) else 25052) else (if Nat.ble u 455 then 25058 else 25064)) else (if Nat.ble u 458 then (if Nat.ble u 457 then 25070 else 25076) else (if Nat.ble u 459 then 25082 else 25088))) else (if Nat.ble u 464 then (if Nat.ble u 462 then (if Nat.ble u 461 then 25094 else 25100) else (if Nat.ble u 463 then 25106 else 25112)) else (if Nat.ble u 466 then (if Nat.ble u 465 then 25118 else 25124) else (if Nat.ble u 467 then 25130 else 25136)))) else (if Nat.ble u 477 then (if Nat.ble u 473 then (if Nat.ble u 471 then (if Nat.ble u 470 then (if Nat.ble u 469 then 25142 else 25148) else 25186) else (if Nat.ble u 472 then 25224 else 25262)) else (if Nat.ble u 475 then (if Nat.ble u 474 then 25300 else 25380) else (if Nat.ble u 476 then 25460 else 25540))) else (if Nat.ble u 481 then (if Nat.ble u 479 then (if Nat.ble u 478 then 25620 else 25700) else (if Nat.ble u 480 then 25780 else 25860)) else (if Nat.ble u 483 then (if Nat.ble u 482 then 25940 else 26020) else (if Nat.ble u 484 then 26100 else 26180)))))) else (if Nat.ble u 520 then (if Nat.ble u 503 then (if Nat.ble u 494 then (if Nat.ble u 490 then (if Nat.ble u 488 then (if Nat.ble u 487 then (if Nat.ble u 486 then 26260 else 26340) else 26420) else (if Nat.ble u 489 then 26500 else 26580)) else (if Nat.ble u 492 then (if Nat.ble u 491 then 26660 else 26740) else (if Nat.ble u 493 then 26820 else 26900))) else (if Nat.ble u 499 then (if Nat.ble u 497 then (if Nat.ble u 496 then (if Nat.ble u 495 then 26940 else 26968) else 26996) else (if Nat.ble u 498 then 27024 else 27052)) else (if Nat.ble u 501 then (if Nat.ble u 500 then 27080 else 27086) else (if Nat.ble u 502 then 27092 else 27098)))) else (if Nat.ble u 512 then (if Nat.ble u 508 then (if Nat.ble u 506 then (if Nat.ble u 505 then (if Nat.ble u 504 then 27104 else 27110) else 27116) else (if Nat.ble u 507 then 27122 else 27128)) else (if Nat.ble u 510 then (if Nat.ble u 509 then 27134 else 27140) else (if Nat.ble u 511 then 27146 else 27152))) else (if Nat.ble u 516 then (if Nat.ble u 514 then (if Nat.ble u 513 then 27158 else 27164) else (if Nat.ble u 515 then 27170 else 27176)) else (if Nat.ble u 518 then (if Nat.ble u 517 then 27182 else 27188) else (if Nat.ble u 519 then 27194 else 27200))))) else (if Nat.ble u 537 then (if Nat.ble u 529 then (if Nat.ble u 525 then (if Nat.ble u 523 then (if Nat.ble u 522 then (if Nat.ble u 521 then 27206 else 27212) else 27218) else (if Nat.ble u 524 then 27224 else 27230)) else (if Nat.ble u 527 then (if Nat.ble u 526 then 27236 else 27242) else (if Nat.ble u 528 then 27248 else 27254))) else (if Nat.ble u 533 then (if Nat.ble u 531 then (if Nat.ble u 530 then 27260 else 27266) else (if Nat.ble u 532 then 27272 else 27278)) else (if Nat.ble u 535 then (if Nat.ble u 534 then 27284 else 27290) else (if Nat.ble u 536 then 27296 else 27302)))) else (if Nat.ble u 546 then (if Nat.ble u 542 then (if Nat.ble u 540 then (if Nat.ble u 539 then (if Nat.ble u 538 then 27308 else 27314) else 27320) else (if Nat.ble u 541 then 27326 else 27332)) else (if Nat.ble u 544 then (if Nat.ble u 543 then 27338 else 27344) else (if Nat.ble u 545 then 27350 else 27356))) else (if Nat.ble u 550 then (if Nat.ble u 548 then (if Nat.ble u 547 then 27362 else 27368) else (if Nat.ble u 549 then 27374 else 27380)) else (if Nat.ble u 552 then (if Nat.ble u 551 then 27386 else 27392) else (if Nat.ble u 553 then 27398 else 27404)))))))))
def uHiTree (u : ℕ) : ℕ × ℕ × ℕ := (if Nat.ble u 277 then (if Nat.ble u 138 then (if Nat.ble u 69 then (if Nat.ble u 34 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 4 then (if Nat.ble u 2 then (if Nat.ble u 1 then (if Nat.ble u 0 then (0, 0, 0) else (1, 1, 0)) else (2, 2, 0)) else (if Nat.ble u 3 then (3, 3, 0) else (4, 4, 0))) else (if Nat.ble u 6 then (if Nat.ble u 5 then (5, 5, 0) else (6, 6, 0)) else (if Nat.ble u 7 then (7, 7, 0) else (8, 8, 0)))) else (if Nat.ble u 13 then (if Nat.ble u 11 then (if Nat.ble u 10 then (if Nat.ble u 9 then (9, 9, 0) else (10, 10, 0)) else (11, 11, 0)) else (if Nat.ble u 12 then (12, 12, 0) else (13, 13, 0))) else (if Nat.ble u 15 then (if Nat.ble u 14 then (14, 14, 0) else (15, 15, 0)) else (if Nat.ble u 16 then (16, 16, 0) else (28, 17, 0))))) else (if Nat.ble u 26 then (if Nat.ble u 22 then (if Nat.ble u 20 then (if Nat.ble u 19 then (if Nat.ble u 18 then (30, 18, 0) else (31, 19, 0)) else (33, 20, 0)) else (if Nat.ble u 21 then (35, 21, 0) else (47, 22, 0))) else (if Nat.ble u 24 then (if Nat.ble u 23 then (49, 23, 0) else (52, 24, 0)) else (if Nat.ble u 25 then (53, 25, 0) else (57, 26, 1)))) else (if Nat.ble u 30 then (if Nat.ble u 28 then (if Nat.ble u 27 then (60, 27, 2) else (74, 28, 3)) else (if Nat.ble u 29 then (77, 29, 4) else (82, 30, 5))) else (if Nat.ble u 32 then (if Nat.ble u 31 then (84, 31, 6) else (88, 32, 7)) else (if Nat.ble u 33 then (103, 33, 8) else (106, 34, 9)))))) else (if Nat.ble u 52 then (if Nat.ble u 43 then (if Nat.ble u 39 then (if Nat.ble u 37 then (if Nat.ble u 36 then (if Nat.ble u 35 then (110, 35, 10) else (115, 36, 11)) else (117, 37, 12)) else (if Nat.ble u 38 then (122, 38, 13) else (137, 39, 14))) else (if Nat.ble u 41 then (if Nat.ble u 40 then (141, 40, 15) else (144, 41, 16)) else (if Nat.ble u 42 then (150, 42, 17) else (153, 43, 18)))) else (if Nat.ble u 48 then (if Nat.ble u 46 then (if Nat.ble u 45 then (if Nat.ble u 44 then (168, 44, 19) else (173, 45, 20)) else (177, 46, 21)) else (if Nat.ble u 47 then (180, 47, 22) else (187, 48, 23))) else (if Nat.ble u 50 then (if Nat.ble u 49 then (190, 49, 24) else (206, 50, 25)) else (if Nat.ble u 51 then (210, 51, 26) else (214, 52, 27))))) else (if Nat.ble u 61 then (if Nat.ble u 57 then (if Nat.ble u 55 then (if Nat.ble u 54 then (if Nat.ble u 53 then (219, 53, 28) else (225, 54, 29)) else (239, 55, 30)) else (if Nat.ble u 56 then (245, 56, 31) else (249, 57, 32))) else (if Nat.ble u 59 then (if Nat.ble u 58 then (253, 58, 33) else (257, 59, 34)) else (if Nat.ble u 60 then (266, 60, 35) else (358, 140, 36)))) else (if Nat.ble u 65 then (if Nat.ble u 63 then (if Nat.ble u 62 then (441, 220, 37) else (527, 300, 38)) else (if Nat.ble u 64 then (610, 380, 39) else (694, 460, 40))) else (if Nat.ble u 67 then (if Nat.ble u 66 then (790, 540, 41) else (872, 620, 42)) else (if Nat.ble u 68 then (958, 700, 43) else (1041, 780, 44))))))) else (if Nat.ble u 104 then (if Nat.ble u 87 then (if Nat.ble u 78 then (if Nat.ble u 74 then (if Nat.ble u 72 then (if Nat.ble u 71 then (if Nat.ble u 70 then (1126, 860, 45) else (1208, 940, 46)) else (1307, 1020, 47)) else (if Nat.ble u 73 then (1389, 1100, 48) else (1473, 1180, 49))) else (if Nat.ble u 76 then (if Nat.ble u 75 then (1558, 1260, 50) else (1641, 1340, 51)) else (if Nat.ble u 77 then (1737, 1420, 52) else (1824, 1500, 53)))) else (if Nat.ble u 83 then (if Nat.ble u 81 then (if Nat.ble u 80 then (if Nat.ble u 79 then (1905, 1580, 54) else (1991, 1660, 55)) else (2076, 1740, 56)) else (if Nat.ble u 82 then (2158, 1820, 57) else (2253, 1900, 58))) else (if Nat.ble u 85 then (if Nat.ble u 84 then (2341, 1980, 59) else (2425, 2060, 60)) else (if Nat.ble u 86 then (2588, 2140, 140) else (2708, 2178, 220))))) else (if Nat.ble u 96 then (if Nat.ble u 92 then (if Nat.ble u 90 then (if Nat.ble u 89 then (if Nat.ble u 88 then (2842, 2216, 300) else (2961, 2254, 380)) else (3087, 2292, 460)) else (if Nat.ble u 91 then (3171, 2293, 540) else (3334, 2294, 620))) else (if Nat.ble u 94 then (if Nat.ble u 93 then (3497, 2295, 700) else (3591, 2296, 780)) else (if Nat.ble u 95 then (3756, 2297, 860) else (3922, 2298, 940)))) else (if Nat.ble u 100 then (if Nat.ble u 98 then (if Nat.ble u 97 then (4003, 2299, 1020) else (4170, 2300, 1100)) else (if Nat.ble u 99 then (4345, 2301, 1180) else (4430, 2302, 1260))) else (if Nat.ble u 102 then (if Nat.ble u 101 then (4591, 2303, 1340) else (4757, 2304, 1420)) else (if Nat.ble u 103 then (4839, 2305, 1500) else (5005, 2306, 1580)))))) else (if Nat.ble u 121 then (if Nat.ble u 113 then (if Nat.ble u 109 then (if Nat.ble u 107 then (if Nat.ble u 106 then (if Nat.ble u 105 then (5184, 2307, 1660) else (5266, 2308, 1740)) else (5427, 2309, 1820)) else (if Nat.ble u 108 then (5595, 2310, 1900) else (5677, 2311, 1980))) else (if Nat.ble u 111 then (if Nat.ble u 110 then (5853, 2312, 2060) else (6017, 2313, 2140)) else (if Nat.ble u 112 then (6061, 2314, 2178) else (6183, 2315, 2216)))) else (if Nat.ble u 117 then (if Nat.ble u 115 then (if Nat.ble u 114 then (6306, 2316, 2254) else (6347, 2317, 2292)) else (if Nat.ble u 116 then (6444, 2318, 2293) else (6530, 2319, 2294))) else (if Nat.ble u 119 then (if Nat.ble u 118 then (6534, 2320, 2295) else (6619, 2321, 2296)) else (if Nat.ble u 120 then (6710, 2322, 2297) else (6724, 2323, 2298))))) else (if Nat.ble u 130 then (if Nat.ble u 126 then (if Nat.ble u 124 then (if Nat.ble u 123 then (if Nat.ble u 122 then (6887, 2324, 2299) else (6972, 2325, 2300)) else (7057, 2326, 2301)) else (if Nat.ble u 125 then (7141, 2327, 2302) else (7310, 2328, 2303))) else (if Nat.ble u 128 then (if Nat.ble u 127 then (7324, 2329, 2304) else (7491, 2330, 2305)) else (if Nat.ble u 129 then (7574, 2331, 2306) else (7661, 2332, 2307)))) else (if Nat.ble u 134 then (if Nat.ble u 132 then (if Nat.ble u 131 then (7702, 2333, 2308) else (7838, 2334, 2309)) else (if Nat.ble u 133 then (7844, 2335, 2310) else (7964, 2336, 2311))) else (if Nat.ble u 136 then (if Nat.ble u 135 then (8010, 2337, 2312) else (8095, 2338, 2313)) else (if Nat.ble u 137 then (8101, 2339, 2314) else (8200, 2340, 2315)))))))) else (if Nat.ble u 208 then (if Nat.ble u 173 then (if Nat.ble u 156 then (if Nat.ble u 147 then (if Nat.ble u 143 then (if Nat.ble u 141 then (if Nat.ble u 140 then (if Nat.ble u 139 then (8202, 2341, 2316) else (8292, 2342, 2317)) else (8296, 2343, 2318)) else (if Nat.ble u 142 then (8378, 2344, 2319) else (8398, 2345, 2320))) else (if Nat.ble u 145 then (if Nat.ble u 144 then (8489, 2346, 2321) else (8494, 2347, 2322)) else (if Nat.ble u 146 then (8577, 2348, 2323) else (8584, 2349, 2324)))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then (if Nat.ble u 148 then (8678, 2360, 2325) else (8773, 2440, 2326)) else (8944, 2520, 2327)) else (if Nat.ble u 151 then (9026, 2600, 2328) else (9191, 2680, 2329))) else (if Nat.ble u 154 then (if Nat.ble u 153 then (9357, 2760, 2330) else (9533, 2840, 2331)) else (if Nat.ble u 155 then (9696, 2920, 2332) else (9864, 3000, 2333))))) else (if Nat.ble u 165 then (if Nat.ble u 161 then (if Nat.ble u 159 then (if Nat.ble u 158 then (if Nat.ble u 157 then (9945, 3080, 2334) else (10191, 3160, 2335)) else (10274, 3240, 2336)) else (if Nat.ble u 160 then (10531, 3320, 2337) else (10616, 3400, 2338))) else (if Nat.ble u 163 then (if Nat.ble u 162 then (10785, 3480, 2339) else (10948, 3560, 2340)) else (if Nat.ble u 164 then (11111, 3640, 2341) else (11290, 3720, 2342)))) else (if Nat.ble u 169 then (if Nat.ble u 167 then (if Nat.ble u 166 then (11451, 3800, 2343) else (11534, 3880, 2344)) else (if Nat.ble u 168 then (11785, 3960, 2345) else (11868, 4040, 2346))) else (if Nat.ble u 171 then (if Nat.ble u 170 then (12113, 4120, 2347) else (12211, 4200, 2348)) else (if Nat.ble u 172 then (12374, 4280, 2349) else (12506, 4318, 2360)))))) else (if Nat.ble u 191 then (if Nat.ble u 182 then (if Nat.ble u 178 then (if Nat.ble u 176 then (if Nat.ble u 175 then (if Nat.ble u 174 then (12666, 4356, 2440) else (12868, 4394, 2520)) else (13043, 4432, 2600)) else (if Nat.ble u 177 then (13163, 4470, 2680) else (13399, 4508, 2760))) else (if Nat.ble u 180 then (if Nat.ble u 179 then (13521, 4546, 2840) else (13768, 4584, 2920)) else (if Nat.ble u 181 then (13850, 4585, 3000) else (13950, 4586, 3080)))) else (if Nat.ble u 187 then (if Nat.ble u 185 then (if Nat.ble u 184 then (if Nat.ble u 183 then (14192, 4587, 3160) else (14277, 4588, 3240)) else (14441, 4589, 3320)) else (if Nat.ble u 186 then (14607, 4590, 3400) else (14702, 4591, 3480))) else (if Nat.ble u 189 then (if Nat.ble u 188 then (14868, 4592, 3560) else (15038, 4593, 3640)) else (if Nat.ble u 190 then (15203, 4594, 3720) else (15285, 4595, 3800))))) else (if Nat.ble u 200 then (if Nat.ble u 196 then (if Nat.ble u 194 then (if Nat.ble u 193 then (if Nat.ble u 192 then (15453, 4596, 3880) else (15627, 4597, 3960)) else (15711, 4598, 4040)) else (if Nat.ble u 195 then (15958, 4599, 4120) else (16046, 4600, 4200))) else (if Nat.ble u 198 then (if Nat.ble u 197 then (16128, 4601, 4280) else (16346, 4602, 4318)) else (if Nat.ble u 199 then (16385, 4603, 4356) else (16514, 4604, 4394)))) else (if Nat.ble u 204 then (if Nat.ble u 202 then (if Nat.ble u 201 then (16634, 4605, 4432) else (16676, 4606, 4470)) else (if Nat.ble u 203 then (16802, 4607, 4508) else (16940, 4608, 4546))) else (if Nat.ble u 206 then (if Nat.ble u 205 then (17060, 4609, 4584) else (17064, 4610, 4585)) else (if Nat.ble u 207 then (17170, 4630, 4586) else (17327, 4700, 4587))))))) else (if Nat.ble u 243 then (if Nat.ble u 226 then (if Nat.ble u 217 then (if Nat.ble u 213 then (if Nat.ble u 211 then (if Nat.ble u 210 then (if Nat.ble u 209 then (17410, 4767, 4588) else (17649, 4833, 4589)) else (17719, 4902, 4590)) else (if Nat.ble u 212 then (17791, 4969, 4591) else (18023, 5037, 4592))) else (if Nat.ble u 215 then (if Nat.ble u 214 then (18176, 5108, 4593) else (18348, 5183, 4594)) else (if Nat.ble u 216 then (18513, 5257, 4595) else (18669, 5330, 4596)))) else (if Nat.ble u 222 then (if Nat.ble u 220 then (if Nat.ble u 219 then (if Nat.ble u 218 then (18785, 5403, 4597) else (18942, 5476, 4598)) else (19070, 5548, 4599)) else (if Nat.ble u 221 then (19232, 5622, 4600) else (19401, 5696, 4601))) else (if Nat.ble u 224 then (if Nat.ble u 223 then (19521, 5777, 4602) else (19769, 5858, 4603)) else (if Nat.ble u 225 then (20053, 5937, 4604) else (20147, 6017, 4605))))) else (if Nat.ble u 235 then (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then (if Nat.ble u 227 then (20307, 6096, 4606) else (20636, 6175, 4607)) else (20716, 6254, 4608)) else (if Nat.ble u 230 then (20885, 6334, 4609) else (21228, 6420, 4610))) else (if Nat.ble u 233 then (if Nat.ble u 232 then (21337, 6505, 4630) else (21576, 6591, 4700)) else (if Nat.ble u 234 then (21897, 6677, 4767) else (22132, 6764, 4833)))) else (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then (22368, 6849, 4902) else (22691, 6933, 4969)) else (if Nat.ble u 238 then (22932, 7018, 5037) else (23175, 7109, 5108))) else (if Nat.ble u 241 then (if Nat.ble u 240 then (23513, 7200, 5183) else (23681, 7292, 5257)) else (if Nat.ble u 242 then (24026, 7388, 5330) else (24354, 7479, 5403)))))) else (if Nat.ble u 260 then (if Nat.ble u 252 then (if Nat.ble u 248 then (if Nat.ble u 246 then (if Nat.ble u 245 then (if Nat.ble u 244 then (24600, 7571, 5476) else (24928, 7663, 5548)) else (25256, 7754, 5622)) else (if Nat.ble u 247 then (25431, 7849, 5696) else (25791, 7949, 5777))) else (if Nat.ble u 250 then (if Nat.ble u 249 then (26209, 8046, 5858) else (26392, 8145, 5937)) else (if Nat.ble u 251 then (26650, 8243, 6017) else (27158, 8342, 6096)))) else (if Nat.ble u 256 then (if Nat.ble u 254 then (if Nat.ble u 253 then (27347, 8437, 6175) else (27605, 8533, 6254)) else (if Nat.ble u 255 then (27950, 8632, 6334) else (28305, 8738, 6420))) else (if Nat.ble u 258 then (if Nat.ble u 257 then (28576, 8841, 6505) else (28930, 8945, 6591)) else (if Nat.ble u 259 then (29212, 9047, 6677) else (29527, 9150, 6764))))) else (if Nat.ble u 269 then (if Nat.ble u 265 then (if Nat.ble u 263 then (if Nat.ble u 262 then (if Nat.ble u 261 then (29794, 9253, 6849) else (29984, 9358, 6933)) else (30291, 9457, 7018)) else (if Nat.ble u 264 then (30672, 9570, 7109) else (30880, 9684, 7200))) else (if Nat.ble u 267 then (if Nat.ble u 266 then (31206, 9794, 7292) else (31490, 9904, 7388)) else (if Nat.ble u 268 then (31775, 10016, 7479) else (32013, 10124, 7571)))) else (if Nat.ble u 273 then (if Nat.ble u 271 then (if Nat.ble u 270 then (32396, 10235, 7663) else (32595, 10343, 7754)) else (if Nat.ble u 272 then (32890, 10457, 7849) else (33199, 10577, 7949))) else (if Nat.ble u 275 then (if Nat.ble u 274 then (33417, 10697, 8046) else (33732, 10816, 8145)) else (if Nat.ble u 276 then (34039, 10936, 8243) else (34338, 11056, 8342))))))))) else (if Nat.ble u 416 then (if Nat.ble u 347 then (if Nat.ble u 312 then (if Nat.ble u 295 then (if Nat.ble u 286 then (if Nat.ble u 282 then (if Nat.ble u 280 then (if Nat.ble u 279 then (if Nat.ble u 278 then (34555, 11173, 8437) else (34848, 11286, 8533)) else (35241, 11409, 8632)) else (if Nat.ble u 281 then (36363, 12410, 8738) else (36520, 12459, 8841))) else (if Nat.ble u 284 then (if Nat.ble u 283 then (36626, 12460, 8945) else (37022, 12510, 9047)) else (if Nat.ble u 285 then (37182, 12559, 9150) else (37303, 12560, 9253)))) else (if Nat.ble u 291 then (if Nat.ble u 289 then (if Nat.ble u 288 then (if Nat.ble u 287 then (37540, 12609, 9358) else (37813, 12610, 9457)) else (37977, 12659, 9570)) else (if Nat.ble u 290 then (38098, 12660, 9684) else (38340, 12710, 9794))) else (if Nat.ble u 293 then (if Nat.ble u 292 then (38593, 12760, 9904) else (38840, 12809, 10016)) else (if Nat.ble u 294 then (39038, 12810, 10124) else (39202, 12859, 10235))))) else (if Nat.ble u 304 then (if Nat.ble u 300 then (if Nat.ble u 298 then (if Nat.ble u 297 then (if Nat.ble u 296 then (39405, 12860, 10343) else (39667, 12910, 10457)) else (39999, 12959, 10577)) else (if Nat.ble u 299 then (40125, 12960, 10697) else (40466, 13010, 10816))) else (if Nat.ble u 302 then (if Nat.ble u 301 then (40718, 13060, 10936) else (41048, 13109, 11056)) else (if Nat.ble u 303 then (41181, 13110, 11173) else (41508, 13160, 11286)))) else (if Nat.ble u 308 then (if Nat.ble u 306 then (if Nat.ble u 305 then (41803, 13210, 11409) else (43022, 13258, 12410)) else (if Nat.ble u 307 then (43072, 13259, 12459) else (43292, 13260, 12460))) else (if Nat.ble u 310 then (if Nat.ble u 309 then (43394, 13310, 12510) else (43656, 13360, 12559)) else (if Nat.ble u 311 then (43808, 13409, 12560) else (44135, 13410, 12609)))))) else (if Nat.ble u 330 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then (if Nat.ble u 314 then (if Nat.ble u 313 then (44188, 13460, 12610) else (44448, 13510, 12659)) else (44774, 13559, 12660)) else (if Nat.ble u 316 then (44985, 13560, 12710) else (45153, 13609, 12760))) else (if Nat.ble u 319 then (if Nat.ble u 318 then (45354, 13610, 12809) else (45422, 13660, 12810)) else (if Nat.ble u 320 then (45913, 13709, 12859) else (45987, 13710, 12860)))) else (if Nat.ble u 326 then (if Nat.ble u 324 then (if Nat.ble u 323 then (if Nat.ble u 322 then (46172, 13760, 12910) else (46353, 13810, 12959)) else (46725, 13860, 12960)) else (if Nat.ble u 325 then (46921, 13909, 13010) else (47128, 13910, 13060))) else (if Nat.ble u 328 then (if Nat.ble u 327 then (47301, 13960, 13109) else (47515, 14010, 13110)) else (if Nat.ble u 329 then (47770, 14059, 13160) else (48075, 14060, 13210))))) else (if Nat.ble u 339 then (if Nat.ble u 335 then (if Nat.ble u 333 then (if Nat.ble u 332 then (if Nat.ble u 331 then (48173, 14110, 13258) else (48460, 14158, 13259)) else (48623, 14159, 13260)) else (if Nat.ble u 334 then (48756, 14160, 13310) else (49018, 14210, 13360))) else (if Nat.ble u 337 then (if Nat.ble u 336 then (49461, 14260, 13409) else (49512, 14310, 13410)) else (if Nat.ble u 338 then (49859, 14360, 13460) else (50039, 14409, 13510)))) else (if Nat.ble u 343 then (if Nat.ble u 341 then (if Nat.ble u 340 then (50335, 14410, 13559) else (53557, 17459, 13560)) else (if Nat.ble u 342 then (53853, 17460, 13609) else (53908, 17510, 13610))) else (if Nat.ble u 345 then (if Nat.ble u 344 then (54248, 17559, 13660) else (54466, 17560, 13709)) else (if Nat.ble u 346 then (54555, 17610, 13710) else (54914, 17659, 13760))))))) else (if Nat.ble u 382 then (if Nat.ble u 365 then (if Nat.ble u 356 then (if Nat.ble u 352 then (if Nat.ble u 350 then (if Nat.ble u 349 then (if Nat.ble u 348 then (55132, 17660, 13810) else (55234, 17710, 13860)) else (55544, 17759, 13909)) else (if Nat.ble u 351 then (55719, 17760, 13910) else (55991, 17809, 13960))) else (if Nat.ble u 354 then (if Nat.ble u 353 then (56132, 17810, 14010) else (56357, 17859, 14059)) else (if Nat.ble u 355 then (56440, 17860, 14060) else (56779, 17909, 14110)))) else (if Nat.ble u 361 then (if Nat.ble u 359 then (if Nat.ble u 358 then (if Nat.ble u 357 then (56923, 17910, 14158) else (57105, 17959, 14159)) else (57198, 17960, 14160)) else (if Nat.ble u 360 then (57638, 18009, 14210) else (57692, 18010, 14260))) else (if Nat.ble u 363 then (if Nat.ble u 362 then (57885, 18060, 14310) else (58177, 18109, 14360)) else (if Nat.ble u 364 then (58236, 18110, 14409) else (58539, 18159, 14410))))) else (if Nat.ble u 374 then (if Nat.ble u 370 then (if Nat.ble u 368 then (if Nat.ble u 367 then (if Nat.ble u 366 then (61766, 18160, 17459) else (61816, 18209, 17460)) else (61971, 18210, 17510)) else (if Nat.ble u 369 then (62335, 18260, 17559) else (62480, 18310, 17560))) else (if Nat.ble u 372 then (if Nat.ble u 371 then (62681, 18359, 17610) else (62917, 18360, 17659)) else (if Nat.ble u 373 then (63047, 18409, 17660) else (63371, 18410, 17710)))) else (if Nat.ble u 378 then (if Nat.ble u 376 then (if Nat.ble u 375 then (66034, 20759, 17759) else (66040, 20760, 17760)) else (if Nat.ble u 377 then (66241, 20810, 17809) else (66642, 20859, 17810))) else (if Nat.ble u 380 then (if Nat.ble u 379 then (66692, 20860, 17859) else (67094, 20907, 17860)) else (if Nat.ble u 381 then (67241, 20908, 17909) else (67245, 20909, 17910)))))) else (if Nat.ble u 399 then (if Nat.ble u 391 then (if Nat.ble u 387 then (if Nat.ble u 385 then (if Nat.ble u 384 then (if Nat.ble u 383 then (67558, 20910, 17959) else (67804, 20959, 17960)) else (68110, 20960, 18009)) else (if Nat.ble u 386 then (68264, 21009, 18010) else (68502, 21010, 18060))) else (if Nat.ble u 389 then (if Nat.ble u 388 then (68685, 21060, 18109) else (68840, 21109, 18110)) else (if Nat.ble u 390 then (69246, 21110, 18159) else (69389, 21157, 18160)))) else (if Nat.ble u 395 then (if Nat.ble u 393 then (if Nat.ble u 392 then (69590, 21158, 18209) else (69778, 21159, 18210)) else (if Nat.ble u 394 then (69830, 21160, 18260) else (70189, 21210, 18310))) else (if Nat.ble u 397 then (if Nat.ble u 396 then (70621, 21260, 18359) else (70752, 21309, 18360)) else (if Nat.ble u 398 then (70999, 21310, 18409) else (71168, 21360, 18410))))) else (if Nat.ble u 408 then (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then (if Nat.ble u 400 then (73736, 21409, 20759) else (73886, 21410, 20760)) else (75871, 23059, 20810)) else (if Nat.ble u 403 then (76087, 23060, 20859) else (76246, 23108, 20860))) else (if Nat.ble u 406 then (if Nat.ble u 405 then (76610, 23109, 20907) else (76618, 23110, 20908)) else (if Nat.ble u 407 then (76868, 23158, 20909) else (77154, 23159, 20910)))) else (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then (77206, 23160, 20959) else (77623, 23208, 20960)) else (if Nat.ble u 411 then (77794, 23209, 21009) else (77798, 23210, 21010))) else (if Nat.ble u 414 then (if Nat.ble u 413 then (79042, 24107, 21060) else (79319, 24108, 21109)) else (if Nat.ble u 415 then (79481, 24109, 21110) else (79805, 24110, 21157)))))))) else (if Nat.ble u 485 then (if Nat.ble u 451 then (if Nat.ble u 434 then (if Nat.ble u 425 then (if Nat.ble u 421 then (if Nat.ble u 419 then (if Nat.ble u 418 then (if Nat.ble u 417 then (79974, 24157, 21158) else (80218, 24158, 21159)) else (80336, 24159, 21160)) else (if Nat.ble u 420 then (80832, 24160, 21210) else (80931, 24208, 21260))) else (if Nat.ble u 423 then (if Nat.ble u 422 then (82051, 24209, 21309) else (82267, 24210, 21310)) else (if Nat.ble u 424 then (82527, 24258, 21360) else (82742, 24259, 21409)))) else (if Nat.ble u 430 then (if Nat.ble u 428 then (if Nat.ble u 427 then (if Nat.ble u 426 then (82946, 24260, 21410) else (84725, 24308, 23059)) else (84933, 24309, 23060)) else (if Nat.ble u 429 then (85160, 24310, 23108) else (85446, 24358, 23109))) else (if Nat.ble u 432 then (if Nat.ble u 431 then (85500, 24359, 23110) else (85716, 24360, 23158)) else (if Nat.ble u 433 then (85802, 24407, 23159) else (86012, 24408, 23160))))) else (if Nat.ble u 443 then (if Nat.ble u 439 then (if Nat.ble u 437 then (if Nat.ble u 436 then (if Nat.ble u 435 then (86234, 24409, 23208) else (86391, 24410, 23209)) else (86987, 24950, 23210)) else (if Nat.ble u 438 then (88136, 24956, 24107) else (88143, 24962, 24108))) else (if Nat.ble u 441 then (if Nat.ble u 440 then (88445, 24968, 24109) else (88541, 24974, 24110)) else (if Nat.ble u 442 then (88753, 24980, 24157) else (88849, 24986, 24158)))) else (if Nat.ble u 447 then (if Nat.ble u 445 then (if Nat.ble u 444 then (89026, 24992, 24159) else (89110, 24998, 24160)) else (if Nat.ble u 446 then (89389, 25004, 24208) else (89527, 25010, 24209))) else (if Nat.ble u 449 then (if Nat.ble u 448 then (89740, 25016, 24210) else (89878, 25022, 24258)) else (if Nat.ble u 450 then (90263, 25028, 24259) else (90365, 25034, 24260)))))) else (if Nat.ble u 468 then (if Nat.ble u 460 then (if Nat.ble u 456 then (if Nat.ble u 454 then (if Nat.ble u 453 then (if Nat.ble u 452 then (90553, 25040, 24308) else (90690, 25046, 24309)) else (90776, 25052, 24310)) else (if Nat.ble u 455 then (90999, 25058, 24358) else (91303, 25064, 24359))) else (if Nat.ble u 458 then (if Nat.ble u 457 then (91401, 25070, 24360) else (91665, 25076, 24407)) else (if Nat.ble u 459 then (91808, 25082, 24408) else (91902, 25088, 24409)))) else (if Nat.ble u 464 then (if Nat.ble u 462 then (if Nat.ble u 461 then (91910, 25094, 24410) else (92964, 25100, 24950)) else (if Nat.ble u 463 then (92979, 25106, 24956) else (93132, 25112, 24962))) else (if Nat.ble u 466 then (if Nat.ble u 465 then (93359, 25118, 24968) else (93460, 25124, 24974)) else (if Nat.ble u 467 then (93521, 25130, 24980) else (93964, 25136, 24986))))) else (if Nat.ble u 477 then (if Nat.ble u 473 then (if Nat.ble u 471 then (if Nat.ble u 470 then (if Nat.ble u 469 then (94058, 25142, 24992) else (94211, 25148, 24998)) else (94385, 25186, 25004)) else (if Nat.ble u 472 then (94519, 25224, 25010) else (94793, 25262, 25016))) else (if Nat.ble u 475 then (if Nat.ble u 474 then (95083, 25300, 25022) else (95256, 25380, 25028)) else (if Nat.ble u 476 then (95563, 25460, 25034) else (95733, 25540, 25040)))) else (if Nat.ble u 481 then (if Nat.ble u 479 then (if Nat.ble u 478 then (95911, 25620, 25046) else (96098, 25700, 25052)) else (if Nat.ble u 480 then (96578, 25780, 25058) else (96748, 25860, 25064))) else (if Nat.ble u 483 then (if Nat.ble u 482 then (96928, 25940, 25070) else (97231, 26020, 25076)) else (if Nat.ble u 484 then (97465, 26100, 25082) else (97607, 26180, 25088))))))) else (if Nat.ble u 520 then (if Nat.ble u 503 then (if Nat.ble u 494 then (if Nat.ble u 490 then (if Nat.ble u 488 then (if Nat.ble u 487 then (if Nat.ble u 486 then (98000, 26260, 25094) else (98087, 26340, 25100)) else (98561, 26420, 25106)) else (if Nat.ble u 489 then (98728, 26500, 25112) else (99043, 26580, 25118))) else (if Nat.ble u 492 then (if Nat.ble u 491 then (99180, 26660, 25124) else (99571, 26740, 25130)) else (if Nat.ble u 493 then (99662, 26820, 25136) else (99980, 26900, 25142)))) else (if Nat.ble u 499 then (if Nat.ble u 497 then (if Nat.ble u 496 then (if Nat.ble u 495 then (100248, 26940, 25148) else (100498, 26968, 25186)) else (100696, 26996, 25224)) else (if Nat.ble u 498 then (101069, 27024, 25262) else (101135, 27052, 25300))) else (if Nat.ble u 501 then (if Nat.ble u 500 then (101353, 27080, 25380) else (101614, 27086, 25460)) else (if Nat.ble u 502 then (101800, 27092, 25540) else (102018, 27098, 25620))))) else (if Nat.ble u 512 then (if Nat.ble u 508 then (if Nat.ble u 506 then (if Nat.ble u 505 then (if Nat.ble u 504 then (102589, 27104, 25700) else (102677, 27110, 25780)) else (102924, 27116, 25860)) else (if Nat.ble u 507 then (103223, 27122, 25940) else (103410, 27128, 26020))) else (if Nat.ble u 510 then (if Nat.ble u 509 then (103546, 27134, 26100) else (103982, 27140, 26180)) else (if Nat.ble u 511 then (104150, 27146, 26260) else (107488, 27152, 26340)))) else (if Nat.ble u 516 then (if Nat.ble u 514 then (if Nat.ble u 513 then (107665, 27158, 26420) else (107935, 27164, 26500)) else (if Nat.ble u 515 then (108076, 27170, 26580) else (108479, 27176, 26660))) else (if Nat.ble u 518 then (if Nat.ble u 517 then (108579, 27182, 26740) else (108966, 27188, 26820)) else (if Nat.ble u 519 then (109221, 27194, 26900) else (109608, 27200, 26940)))))) else (if Nat.ble u 537 then (if Nat.ble u 529 then (if Nat.ble u 525 then (if Nat.ble u 523 then (if Nat.ble u 522 then (if Nat.ble u 521 then (109691, 27206, 26968) else (109991, 27212, 26996)) else (110106, 27218, 27024)) else (if Nat.ble u 524 then (110296, 27224, 27052) else (110732, 27230, 27080))) else (if Nat.ble u 527 then (if Nat.ble u 526 then (110843, 27236, 27086) else (111023, 27242, 27092)) else (if Nat.ble u 528 then (111443, 27248, 27098) else (111537, 27254, 27104)))) else (if Nat.ble u 533 then (if Nat.ble u 531 then (if Nat.ble u 530 then (111734, 27260, 27110) else (111836, 27266, 27116)) else (if Nat.ble u 532 then (112124, 27272, 27122) else (112369, 27278, 27128))) else (if Nat.ble u 535 then (if Nat.ble u 534 then (112629, 27284, 27134) else (112713, 27290, 27140)) else (if Nat.ble u 536 then (113084, 27296, 27146) else (113185, 27302, 27152))))) else (if Nat.ble u 546 then (if Nat.ble u 542 then (if Nat.ble u 540 then (if Nat.ble u 539 then (if Nat.ble u 538 then (113382, 27308, 27158) else (113570, 27314, 27164)) else (114068, 27320, 27170)) else (if Nat.ble u 541 then (114082, 27326, 27176) else (114205, 27332, 27182))) else (if Nat.ble u 544 then (if Nat.ble u 543 then (114423, 27338, 27188) else (114714, 27344, 27194)) else (if Nat.ble u 545 then (114863, 27350, 27200) else (115247, 27356, 27206)))) else (if Nat.ble u 550 then (if Nat.ble u 548 then (if Nat.ble u 547 then (115259, 27362, 27212) else (115595, 27368, 27218)) else (if Nat.ble u 549 then (115691, 27374, 27224) else (115993, 27380, 27230))) else (if Nat.ble u 552 then (if Nat.ble u 551 then (116058, 27386, 27236) else (116280, 27392, 27242)) else (if Nat.ble u 553 then (116689, 27398, 27248) else (116874, 27404, 27254))))))))))

private def checkGoTreeLoop : ℕ → List (Array ℕ) → Bool
  | _, [] => true
  | u, row :: rest => (goTree u == row.toList) && checkGoTreeLoop (u + 1) rest

private theorem checkGoTreeLoop_sound : ∀ rows u0 k,
    checkGoTreeLoop u0 rows = true → (hk : k < rows.length) → goTree (u0 + k) = rows[k].toList := by
  intro rows; induction rows with
  | nil => intro u0 k _ hk; simp at hk
  | cons hd tl ih =>
    intro u0 k h hk; unfold checkGoTreeLoop at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have h1 := ih (u0 + 1) k' h.2 (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h1

private theorem goTree_chk : (globalOwnW24k.size == 555) && checkGoTreeLoop 0 globalOwnW24k.toList = true := by decide +kernel

theorem goTree_eq {u : ℕ} (hu : u < 555) : goTree u = globalOwnW24k[u]!.toList := by
  have h := goTree_chk; simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : u < globalOwnW24k.size := by rw [h.1]; exact hu
  rw [getElem!_pos globalOwnW24k u hsz]
  have hlen : u < globalOwnW24k.toList.length := by simpa using hsz
  have h2 := checkGoTreeLoop_sound globalOwnW24k.toList 0 u h.2 hlen
  simpa using h2

private theorem capTree_chk : (List.range 555).all (fun u => capTree u == capW8000 u) = true := by decide +kernel
theorem capTree_eq {u : ℕ} (hu : u < 555) : capTree u = capW8000 u := by
  have h := List.all_eq_true.mp capTree_chk u (List.mem_range.mpr hu)
  exact beq_iff_eq.mp h

def r7OwnLoop (u : ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => r7OwnLoop u (m + 1) fuel (acc + capTree ((2 * u) / m))

def r7OwnSum (u : ℕ) : ℕ :=
  let base := capTree u + (if 25 ≤ u then capTree (u - 25) else 0)
  let mmax := (2 * u) / 11
  if mmax < 3 then base else r7OwnLoop u 3 (mmax - 2) base

private theorem uHiTree_chk : (List.range 555).all (fun u => uHiTree u == (r7OwnSum u, capTree u, if 25 ≤ u then capTree (u - 25) else 0)) = true := by decide +kernel
theorem uHiTree_eq {u : ℕ} (hu : u < 555) :
    uHiTree u = (r7OwnSum u, capW8000 u, if 25 ≤ u then capW8000 (u - 25) else 0) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp uHiTree_chk u (List.mem_range.mpr hu))
  rw [h, capTree_eq hu]
  congr 1; congr 1; split_ifs with h25
  · exact capTree_eq (by omega)
  · rfl

theorem r7OwnLoop_eq (u : ℕ) (hu : u < 555) : ∀ fuel m acc,
    3 ≤ m → r7OwnLoop u m fuel acc = acc + ∑ i ∈ Finset.Ico m (m + fuel), capW8000 ((2 * u) / i) := by
  intro fuel; induction fuel with
  | zero => intro m acc _; simp [r7OwnLoop]
  | succ f ih =>
    intro m acc hm; unfold r7OwnLoop; rw [ih (m + 1) _ (by omega)]
    have hdiv_lt : (2 * u) / m < 555 := by
      have : (2 * u) / m ≤ u := Nat.div_le_of_le_mul (by nlinarith)
      omega
    rw [capTree_eq hdiv_lt]
    have hsp : Finset.Ico m (m + (f + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + f)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]; omega

private def s3SelfNat (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℕ) : ℕ :=
  a1 * (b2 * c3 + b3 * c2) + a2 * (b1 * c3 + b3 * c1) + a3 * (b1 * c2 + b2 * c1)

private def s3SelfZ (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℤ) : ℤ :=
  a1 * (b2 * c3 + b3 * c2) + a2 * (b1 * c3 + b3 * c1) + a3 * (b1 * c2 + b2 * c1)

private def chamberMixZSelf (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3SelfZ v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3SelfZ v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3SelfZ u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3SelfZ v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3SelfZ u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

def baSelfNat (g0 : Shape) : ℕ :=
  let c2 := bentGraph77 g0
  let c3 := bentLift77 (K1_13.taylorLength - 4) g0
  let c4 := bentLift77 (K1_13.taylorLength - 3) g0
  let u2 := c2.1.b - c2.1.j; let v2 := c2.1.j - 3 * c2.1.t; let w2 := c2.1.t - 2 * c2.2; let h2 := c2.2
  let u3 := c3.1.b - c3.1.j; let v3 := c3.1.j - 3 * c3.1.t; let w3 := c3.1.t - 2 * c3.2; let h3 := c3.2
  let u4 := c4.1.b - c4.1.j; let v4 := c4.1.j - 3 * c4.1.t; let w4 := c4.1.t - 2 * c4.2; let h4 := c4.2
  let h234 := h2 * h3 * h4
  let w1 := w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3
  let w2h := w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2
  let v1 := v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3
  let v2h := v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2
  let u1 := u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3
  let svwh := s3SelfNat v2 v3 v4 w2 w3 w4 h2 h3 h4
  let suwh := s3SelfNat u2 u3 u4 w2 w3 w4 h2 h3 h4
  let suvh := s3SelfNat u2 u3 u4 v2 v3 v4 h2 h3 h4
  let cBJ := 15360 * h234 + 7680 * w1 + 2880 * w2h + 1920 * v1 + 960 * svwh
  let cBT := 3840 * h234 + 1920 * v1 + 960 * v2h
  let cBJJJ := 21120 * h234 + 10560 * w1 + 3360 * w2h + 960 * v1 + 480 * svwh + 1920 * u1 + 960 * suwh
  let cJT := 21120 * h234 + 3840 * w1 + 7680 * v1 + 1920 * svwh + 480 * v2h + 1920 * u1 + 960 * suvh
  let uq := g0.b - g0.j; let vq := g0.j - 3 * g0.t
  g0.b * (cBJ * g0.j + cBT * g0.t) +
  g0.j * (cBJ * uq + cBJJJ * g0.j + cJT * g0.t) +
  g0.t * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * g0.t)

private def dStepSelf (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStepSelf_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStepSelf b1 j1 t1 h1 (dStepSelf b2 j2 t2 h2 f) = dStepSelf b2 j2 t2 h2 (dStepSelf b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStepSelf
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem ambientMixZ_eq_d5Self (c0 c1 c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStepSelf c0.1.b c0.1.j c0.1.t c0.2
        (dStepSelf c1.1.b c1.1.j c1.1.t c1.2
          (dStepSelf c2.1.b c2.1.j c2.1.t c2.2
            (dStepSelf c3.1.b c3.1.j c3.1.t c3.2
              (dStepSelf c4.1.b c4.1.j c4.1.t c4.2 Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Low48Price.addBent, K1_13.Shape.plus, dStepSelf,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

theorem baSelfNat_eq_B_A {g0 : Shape} (hjb : g0.j ≤ g0.b) (ht1 : 1 ≤ g0.t) (h3t : 3 * g0.t + 3 ≤ g0.j) :
    baSelfNat g0 = B_A g0 g0 g0 := by
  unfold B_A; rw [ambientMix_eq_toNat]
  set c2 := bentGraph77 g0
  set c3 := bentLift77 (K1_13.taylorLength - 4) g0
  set c4 := bentLift77 (K1_13.taylorLength - 3) g0
  have hc2 : c2.1.j ≤ c2.1.b ∧ 3 * c2.1.t ≤ c2.1.j ∧ 2 * c2.2 ≤ c2.1.t := by
    dsimp only [c2, bentGraph77, Low48BentSupport.graph]; omega
  have hlift : ∀ k, 3 ≤ k → let c := bentLift77 k g0; c.1.j ≤ c.1.b ∧ 3 * c.1.t ≤ c.1.j ∧ 2 * c.2 ≤ c.1.t := by
    intro k hk; dsimp only [bentLift77, Low48BentSupport.lifted]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g0.j - 2 + 1 ≤ g0.b - 1 := by omega
      have : k * (g0.j - 2) + 3 ≤ k * (g0.b - 1) :=
        (by omega : k * (g0.j - 2) + 3 ≤ k * (g0.j - 2) + k).trans
          ((by ring : k * (g0.j - 2) + k = k * (g0.j - 2 + 1)).le.trans (Nat.mul_le_mul_left k h1))
      omega
    · have h1 : 3 * g0.t + 1 ≤ g0.j - 2 := by omega
      have : 3 * (k * g0.t) + 2 ≤ k * (g0.j - 2) :=
        (by nlinarith : 3 * (k * g0.t) + 2 ≤ k * (3 * g0.t) + k).trans
          ((by ring : k * (3 * g0.t) + k = k * (3 * g0.t + 1)).le.trans (Nat.mul_le_mul_left k h1))
      omega
    · have : min (1 + k) ((2 + k * g0.t) / 2) ≤ (2 + k * g0.t) / 2 := min_le_right _ _
      omega
  have hc3 := hlift (K1_13.taylorLength - 4) (by decide)
  have hc4 := hlift (K1_13.taylorLength - 3) (by decide)
  have hnat_z : ∀ (b j t b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℕ),
      j ≤ b → 3 * t ≤ j →
      j2 ≤ b2 → 3 * t2 ≤ j2 → 2 * h2 ≤ t2 →
      j3 ≤ b3 → 3 * t3 ≤ j3 → 2 * h3 ≤ t3 →
      j4 ≤ b4 → 3 * t4 ≤ j4 → 2 * h4 ≤ t4 →
      ((let u2 := b2 - j2; let v2 := j2 - 3 * t2; let w2 := t2 - 2 * h2
        let u3 := b3 - j3; let v3 := j3 - 3 * t3; let w3 := t3 - 2 * h3
        let u4 := b4 - j4; let v4 := j4 - 3 * t4; let w4 := t4 - 2 * h4
        let h234 := h2 * h3 * h4
        let w1 := w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3
        let w2h := w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2
        let v1 := v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3
        let v2h := v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2
        let u1 := u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3
        let svwh := s3SelfNat v2 v3 v4 w2 w3 w4 h2 h3 h4
        let suwh := s3SelfNat u2 u3 u4 w2 w3 w4 h2 h3 h4
        let suvh := s3SelfNat u2 u3 u4 v2 v3 v4 h2 h3 h4
        let cBJ := 15360 * h234 + 7680 * w1 + 2880 * w2h + 1920 * v1 + 960 * svwh
        let cBT := 3840 * h234 + 1920 * v1 + 960 * v2h
        let cBJJJ := 21120 * h234 + 10560 * w1 + 3360 * w2h + 960 * v1 + 480 * svwh + 1920 * u1 + 960 * suwh
        let cJT := 21120 * h234 + 3840 * w1 + 7680 * v1 + 1920 * svwh + 480 * v2h + 1920 * u1 + 960 * suvh
        let uq := b - j; let vq := j - 3 * t
        b * (cBJ * j + cBT * t) + j * (cBJ * uq + cBJJJ * j + cJT * t) + t * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * t) : ℕ) : ℤ) =
      chamberMixZSelf b j t b j t
        ((b2 : ℤ) - j2) ((j2 : ℤ) - 3 * t2) ((t2 : ℤ) - 2 * h2) h2
        ((b3 : ℤ) - j3) ((j3 : ℤ) - 3 * t3) ((t3 : ℤ) - 2 * h3) h3
        ((b4 : ℤ) - j4) ((j4 : ℤ) - 3 * t4) ((t4 : ℤ) - 2 * h4) h4 := by
    intro b j t b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 h1 h2' h3 h4 h5 h6 h7 h8 h9 h10 h11
    unfold chamberMixZSelf s3SelfNat s3SelfZ; dsimp only
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2', Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub h5,
      Nat.cast_sub h6, Nat.cast_sub h7, Nat.cast_sub h8, Nat.cast_sub h9, Nat.cast_sub h10, Nat.cast_sub h11]
    rfl
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStepSelf pb pj pt 0 (dStepSelf qb qj qt 0 (dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZSelf pb pj pt qb qj qt (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2 (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3 (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    have hcomm :
        dStepSelf pb pj pt 0 (dStepSelf qb qj qt 0 (dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 Low48Price.bentIntegral)))) =
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (dStepSelf pb pj pt 0 (dStepSelf qb qj qt 0 Low48Price.bentIntegral)))) := by
      rw [dStepSelf_comm qb qj qt 0 b2 j2 t2 h2, dStepSelf_comm qb qj qt 0 b3 j3 t3 h3, dStepSelf_comm qb qj qt 0 b4 j4 t4 h4]
      rw [dStepSelf_comm pb pj pt 0 b2 j2 t2 h2, dStepSelf_comm pb pj pt 0 b3 j3 t3 h3, dStepSelf_comm pb pj pt 0 b4 j4 t4 h4]
    rw [hcomm]
    have h2step : ∀ b j t h : ℤ,
        dStepSelf pb pj pt 0 (dStepSelf qb qj qt 0 Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        ((2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt - 240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt + 480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt + 840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj + 2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 + 1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 + 960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt - 720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj - 3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb + 840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt + 1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb - 240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 + 480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt + 480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj - 1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt + 960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt) * h +
         (-1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 - 2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj - 1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 + 960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj + 960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb - 1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt + 960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj) * h ^ 2 +
         (6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 + 8640 * pt * qb * qt - 2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj + 4320 * pt ^ 2 * qb - 3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 - 2880 * pj * qb * qt + 960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj - 2880 * pj * pt * qb + 1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb + 4320 * pb * qt ^ 2 - 2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt - 2880 * pb * pt * qj - 2880 * pb * pj * qt + 960 * pb * pj * qj) * t * h +
         (-3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 - 2880 * pt * qb * qt + 960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj - 1440 * pt ^ 2 * qb + 1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt + 3360 * pj * pt * qt - 1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt - 1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj + 960 * pb * pj * qt) * j * h +
         (4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 + 4320 * pt ^ 2 * qt - 1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt - 2880 * pj * pt * qt + 960 * pj * pt * qj + 480 * pj ^ 2 * qt) * b * h) := by
      intro b j t h; unfold dStepSelf Low48Price.bentIntegral; ring
    have hfun : dStepSelf pb pj pt 0 (dStepSelf qb qj qt 0 Low48Price.bentIntegral) = _ :=
      funext fun b => funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 f₂)) 0 0 0 0 := by simp only [dStepSelf]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 f₁)) 0 0 0 0 := by simp only [dStepSelf]; ring
    have hd3_rem (ch chh cth cjh cbh : ℤ) :
        dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by simp only [dStepSelf]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero, hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) + 7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 + (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3SelfZ (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by simp only [dStepSelf, s3SelfZ]; ring
    have hp2 : dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h + 480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) + 1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 + (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by simp only [dStepSelf]; ring
    have hp3 : dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) + 10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 + (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3SelfZ (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3SelfZ (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) + 7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 + (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3SelfZ (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by simp only [dStepSelf, s3SelfZ]; ring
    have hp4 : dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) + 3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3SelfZ (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 + (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3SelfZ (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by simp only [dStepSelf, s3SelfZ]; ring
    have hp5 : dStepSelf b2 j2 t2 h2 (dStepSelf b3 j3 t3 h3 (dStepSelf b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) + 1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 + (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) + 1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 + (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) + 3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3SelfZ (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 + (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3SelfZ (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by simp only [dStepSelf, s3SelfZ]; ring
    rw [hp1, hp2, hp3, hp4, hp5]; unfold chamberMixZSelf; ring
  rw [ambientMixZ_eq_d5Self]
  have hz_eq := hnat_z g0.b g0.j g0.t c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2
    hjb (by omega) hc2.1 hc2.2.1 hc2.2.2 hc3.1 hc3.2.1 hc3.2.2 hc4.1 hc4.2.1 hc4.2.2
  have hmix : dStepSelf g0.b g0.j g0.t (0 : ℕ) (dStepSelf g0.b g0.j g0.t (0 : ℕ)
      (dStepSelf c2.1.b c2.1.j c2.1.t c2.2 (dStepSelf c3.1.b c3.1.j c3.1.t c3.2
        (dStepSelf c4.1.b c4.1.j c4.1.t c4.2 Low48Price.bentIntegral)))) 0 0 0 0 =
      ((baSelfNat g0 : ℕ) : ℤ) := by
    have hg := hgen g0.b g0.j g0.t g0.b g0.j g0.t
      c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2
    unfold baSelfNat
    simpa only [Nat.cast_zero] using hg.trans hz_eq.symm
  dsimp only; rw [hmix, Int.toNat_natCast]

/- Direct single-pass `List ℕ` walk over the 14 slopes (ZERO `Array[k]!` indexing!). -/
def checkSlopes14 (blo jlo t r7 c1 ms Q : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, g :: rest =>
    let S := slopeVal k blo jlo t
    let ok :=
      if 1000000 * r7 ≤ g * S then true
      else if 1000000 * c1 ≤ g * S then
        let F := g * S - 1000000 * c1
        ms == 0 || decide (1000000 * 1000000 * ms * Q ≤ 1920 * CAP_UNIT * F * (F + 1000000 * ms))
      else false
    ok && checkSlopes14 blo jlo t r7 c1 ms Q (k + 1) rest

theorem checkSlopes14_sound (blo jlo t r7 c1 ms Q : ℕ) :
    ∀ rows k0 d, checkSlopes14 blo jlo t r7 c1 ms Q k0 rows = true → (hd : d < rows.length) →
      let g := rows[d]
      let S := slopeVal (k0 + d) blo jlo t
      (1000000 * r7 ≤ g * S) ∨
      (1000000 * c1 ≤ g * S ∧
        (ms = 0 ∨ 1000000 * 1000000 * ms * Q ≤
          1920 * CAP_UNIT * (g * S - 1000000 * c1) * ((g * S - 1000000 * c1) + 1000000 * ms))) := by
  intro rows; induction rows with
  | nil => intro k0 d _ hd; simp at hd
  | cons g rest ih =>
    intro k0 d h hd; unfold checkSlopes14 at h; dsimp only at h
    simp only [Bool.and_eq_true] at h
    cases d with
    | zero =>
      have h1 := h.1; dsimp only; rw [Nat.add_zero]
      by_cases hr7 : 1000000 * r7 ≤ g * slopeVal k0 blo jlo t
      · exact Or.inl hr7
      · rw [ite_eq_right hr7] at h1
        by_cases hc1 : 1000000 * c1 ≤ g * slopeVal k0 blo jlo t
        · rw [ite_eq_left hc1] at h1
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          exact Or.inr ⟨hc1, h1⟩
        · rw [ite_eq_right hc1] at h1; simp at h1
    | succ d' =>
      have h2 := ih (k0 + 1) d' h.2 (by simpa using hd)
      simpa [Nat.add_assoc, Nat.add_comm 1 d'] using h2

def checkGOwnBoxT (t : ℕ) (p : ℕ) : Bool :=
  let blo := p &&& 1023
  let bhi := (p >>> 10) &&& 1023
  let jlo := (p >>> 20) &&& 127
  let jhi := (p >>> 20) >>> 7
  let u_lo := blo + 5 * jlo + 9 * t
  let u_hi := min 554 (bhi + 5 * jhi + 9 * t)
  if u_lo > 554 then true
  else
    let (r7, c1, ms) := uHiTree u_hi
    let row := goTree u_lo
    let g0 := g0Box bhi jhi t
    let Q := baSelfNat g0
    checkSlopes14 blo jlo t r7 c1 ms Q 0 row

def checkPacked16 (t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, w =>
    let p := w &&& 17179869183
    if p == 0 then true
    else checkGOwnBoxT t p && checkPacked16 t k (w >>> 34)

def sweepBWord (j bmax : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, reach => some reach
  | k + 1, w, reach =>
    let p := w &&& 17179869183
    if p == 0 then some reach
    else
      let blo := p &&& 1023
      let bhi := (p >>> 10) &&& 1023
      let jlo := (p >>> 20) &&& 127
      let jhi := (p >>> 20) >>> 7
      if jlo ≤ j && j ≤ jhi then
        if blo ≤ reach then
          let r' := max reach (bhi + 1)
          if bmax < r' then some r'
          else sweepBWord j bmax k (w >>> 34) r'
        else none
      else sweepBWord j bmax k (w >>> 34) reach

theorem sweepBWord_sound (t j bmax : ℕ) :
    ∀ k w reach r',
      checkPacked16 t k w = true →
      sweepBWord j bmax k w reach = some r' →
      reach ≤ r' ∧
      ∀ b, reach ≤ b → b < r' →
        ∃ p, checkGOwnBoxT t p = true ∧
          (p &&& 1023) ≤ b ∧ b ≤ ((p >>> 10) &&& 1023) ∧
          ((p >>> 20) &&& 127) ≤ j ∧ j ≤ ((p >>> 20) >>> 7) := by
  intro k; induction k with
  | zero =>
    intro w reach r' _ h; unfold sweepBWord at h; simp at h; subst h
    exact ⟨le_rfl, fun b h1 h2 => by omega⟩
  | succ k ih =>
    intro w reach r' hchk hsweep
    unfold checkPacked16 at hchk; unfold sweepBWord at hsweep; dsimp only at hchk hsweep
    set p := w &&& 17179869183
    by_cases hp0 : p = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte] at hsweep
      simp at hsweep; subst hsweep; exact ⟨le_rfl, fun b h1 h2 => by omega⟩
    · have hp_ne : (p == 0) = false := beq_false_of_ne hp0
      simp only [hp_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk hsweep
      by_cases hj : ((p >>> 20) &&& 127) ≤ j ∧ j ≤ ((p >>> 20) >>> 7)
      · rw [ite_eq_left hj] at hsweep
        by_cases hblo : (p &&& 1023) ≤ reach
        · rw [ite_eq_left hblo] at hsweep
          set r1 := max reach (((p >>> 10) &&& 1023) + 1)
          by_cases hdone : bmax < r1
          · rw [ite_eq_left hdone] at hsweep; simp at hsweep; subst hsweep
            refine ⟨le_max_left _ _, fun b hb1 hb2 => ?_⟩
            exact ⟨p, hchk.1, hblo.trans hb1, by omega, hj.1, hj.2⟩
          · rw [ite_eq_right hdone] at hsweep
            obtain ⟨hr1_le, hrec⟩ := ih (w >>> 34) r1 r' hchk.2 hsweep
            refine ⟨(le_max_left _ _).trans hr1_le, fun b hb1 hb2 => ?_⟩
            by_cases hb_in : b < r1
            · exact ⟨p, hchk.1, hblo.trans hb1, by omega, hj.1, hj.2⟩
            · exact hrec b (by omega) hb2
        · rw [ite_eq_right hblo] at hsweep; simp at hsweep
      · rw [ite_eq_right hj] at hsweep
        exact ih (w >>> 34) reach r' hchk.2 hsweep

def sweepBPacked (ws : List ℕ) (j reach bmax : ℕ) : Bool :=
  match ws with
  | [] => decide (bmax < reach)
  | w :: rest =>
    match sweepBWord j bmax 16 w reach with
    | none => false
    | some r' => if bmax < r' then true else sweepBPacked rest j r' bmax

theorem sweepBPacked_sound (t j bmax : ℕ) :
    ∀ ws reach b,
      ws.all (checkPacked16 t 16) = true →
      sweepBPacked ws j reach bmax = true →
      reach ≤ b → b ≤ bmax →
      ∃ p, checkGOwnBoxT t p = true ∧
        (p &&& 1023) ≤ b ∧ b ≤ ((p >>> 10) &&& 1023) ∧
        ((p >>> 20) &&& 127) ≤ j ∧ j ≤ ((p >>> 20) >>> 7) := by
  intro ws; induction ws with
  | nil => intro reach b _ h h1 h2; unfold sweepBPacked at h; simp only [decide_eq_true_eq] at h; omega
  | cons w rest ih =>
    intro reach b hall hsweep h1 h2
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold sweepBPacked at hsweep
    cases hw : sweepBWord j bmax 16 w reach with
    | none => rw [hw] at hsweep; simp at hsweep
    | some r' =>
      rw [hw] at hsweep; dsimp only at hsweep
      obtain ⟨hreach_le, hcov⟩ := sweepBWord_sound t j bmax 16 w reach r' hall.1 hw
      by_cases hb : b < r'
      · exact hcov b h1 hb
      · by_cases hdone : bmax < r'
        · omega
        · rw [ite_eq_right hdone] at hsweep
          exact ih r' b hall.2 hsweep (by omega) h2

def checkGOwnCoverT (t : ℕ) (ws : List ℕ) : Bool :=
  let jmax := (554 - 9 * t) / 5
  (List.range (jmax + 1)).all fun j =>
    if j < 3 * t then true
    else
      let bmin := (j - t + 1) / 2
      let bmax := 554 - 5 * j - 9 * t
      if bmax < bmin then true else sweepBPacked ws j bmin bmax

private def checkListMono : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: xs, b :: ys => decide (a ≤ b) && checkListMono xs ys
  | _, _ => false

private theorem checkListMono_sound : ∀ xs ys k,
    checkListMono xs ys = true → (hkx : k < xs.length) → (hky : k < ys.length) → xs[k] ≤ ys[k] := by
  intro xs; induction xs with
  | nil => intro ys k _ hkx _; simp at hkx
  | cons a xs ih =>
    intro ys k h hkx hky; cases ys with
    | nil => simp at hky
    | cons b ys =>
      unfold checkListMono at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases k with
      | zero => exact h.1
      | succ k' => exact ih ys k' h.2 (by simpa using hkx) (by simpa using hky)

private def checkT0Row (u jhi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, g :: rest =>
    let s1 := slopeVal k (u - 5) 1 0
    let s2 := slopeVal k (u - 5 * jhi) jhi 0
    decide (1000000 * capTree u ≤ g * min s1 s2) && checkT0Row u jhi (k + 1) rest

private theorem checkT0Row_sound (u jhi : ℕ) : ∀ rows k0 d,
    checkT0Row u jhi k0 rows = true → (hd : d < rows.length) →
      1000000 * capTree u ≤ rows[d] * min (slopeVal (k0 + d) (u - 5) 1 0) (slopeVal (k0 + d) (u - 5 * jhi) jhi 0) := by
  intro rows; induction rows with
  | nil => intro k0 d _ hd; simp at hd
  | cons g rest ih =>
    intro k0 d h hd; unfold checkT0Row at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases d with
    | zero => simpa using h.1
    | succ d' =>
      have h2 := ih (k0 + 1) d' h.2 (by simpa using hd)
      simpa [Nat.add_assoc, Nat.add_comm 1 d'] using h2

def checkGOwnMeta : Bool :=
  ((List.range 555).all fun u => (goTree u).length == 14) &&
  ((List.range 554).all fun u => checkListMono (goTree u) (goTree (u + 1))) &&
  ((List.range 555).all fun u =>
    if u < 6 then true
    else
      let jhi := min ((u - 1) / 5) ((2 * u) / 11)
      checkT0Row u jhi 0 (goTree u))

theorem gown_meta_chk : checkGOwnMeta = true := by decide +kernel

theorem globalOwnW24k_row_size {u : ℕ} (hu : u < 555) : globalOwnW24k[u]!.size = 14 := by
  have hm := gown_meta_chk; unfold checkGOwnMeta at hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hm
  have hlen := hm.1.1 u hu; rw [goTree_eq hu, Array.length_toList] at hlen; exact hlen

theorem globalOwnW24k_mono {u₁ u₂ k : ℕ} (h12 : u₁ ≤ u₂) (h2 : u₂ < 555) (hk : k < 14) :
    (globalOwnW24k[u₁]!)[k]! ≤ (globalOwnW24k[u₂]!)[k]! := by
  have hm := gown_meta_chk; unfold checkGOwnMeta at hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hm
  obtain ⟨⟨_, hstep⟩, _⟩ := hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hs := hstep (u₁ + d) (by omega)
    have hsz1 : k < (goTree (u₁ + d)).length := by rw [goTree_eq (by omega), Array.length_toList, globalOwnW24k_row_size (by omega)]; exact hk
    have hsz2 : k < (goTree (u₁ + d + 1)).length := by rw [goTree_eq (by omega), Array.length_toList, globalOwnW24k_row_size (by omega)]; exact hk
    have hle := checkListMono_sound _ _ k hs hsz1 hsz2
    have hget1 : (goTree (u₁ + d))[k] = (globalOwnW24k[u₁ + d]!)[k]! := by
      rw [getElem!_pos (globalOwnW24k[u₁ + d]!) k (by rw [globalOwnW24k_row_size (by omega)]; exact hk)]
      simp only [goTree_eq (by omega : u₁ + d < 555)]; rfl
    have hget2 : (goTree (u₁ + d + 1))[k] = (globalOwnW24k[u₁ + d + 1]!)[k]! := by
      rw [getElem!_pos (globalOwnW24k[u₁ + d + 1]!) k (by rw [globalOwnW24k_row_size (by omega)]; exact hk)]
      simp only [goTree_eq (by omega : u₁ + d + 1 < 555)]; rfl
    rw [hget1, hget2] at hle
    exact hprev.trans (by simpa only [Nat.add_assoc] using hle)

theorem globalOwnW24k_t0_bound {u k : ℕ} (hu6 : 6 ≤ u) (hu : u < 555) (hk : k < 14) :
    let jhi := min ((u - 1) / 5) ((2 * u) / 11)
    1000000 * capW8000 u ≤ (globalOwnW24k[u]!)[k]! * min (slopeVal k (u - 5) 1 0) (slopeVal k (u - 5 * jhi) jhi 0) := by
  have hm := gown_meta_chk; unfold checkGOwnMeta at hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hm
  have hchk := hm.2 u hu
  rw [ite_eq_right (by omega : ¬ u < 6)] at hchk
  have hlen : k < (goTree u).length := by rw [goTree_eq hu, Array.length_toList, globalOwnW24k_row_size hu]; exact hk
  have h1 := checkT0Row_sound u (min ((u - 1) / 5) ((2 * u) / 11)) (goTree u) 0 k hchk hlen
  rw [Nat.zero_add, capTree_eq hu] at h1
  have hget : (goTree u)[k] = (globalOwnW24k[u]!)[k]! := by
    rw [getElem!_pos (globalOwnW24k[u]!) k (by rw [globalOwnW24k_row_size hu]; exact hk)]
    simp only [goTree_eq hu]; rfl
  simpa only [hget] using h1

end Koala6978.Jet4.Subcase2bTables24k_GBase
