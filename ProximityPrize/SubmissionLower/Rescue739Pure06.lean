import ProximityPrize.SubmissionLower.Rescue739Pure00
import ProximityPrize.SubmissionLower.Rescue739Pure04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bCertBase
open K1_13
open Koala6978.Jet4.Subcase2bCore

abbrev CAP_UNIT : ℕ := 10000000000000

abbrev SCALE_A : ℕ := 1000000000

abbrev EX_DEN : ℕ := 10000

def capW_blk0 (w : ℕ) : ℕ := (if w ≤ 15 then (if w ≤ 7 then (if w ≤ 3 then (if w ≤ 1 then (if w ≤ 0 then 0 else 1) else (if w ≤ 2 then 2 else 3)) else (if w ≤ 5 then (if w ≤ 4 then 4 else 5) else (if w ≤ 6 then 6 else 7))) else (if w ≤ 11 then (if w ≤ 9 then (if w ≤ 8 then 8 else 9) else (if w ≤ 10 then 10 else 11)) else (if w ≤ 13 then (if w ≤ 12 then 12 else 13) else (if w ≤ 14 then 14 else 15)))) else (if w ≤ 23 then (if w ≤ 19 then (if w ≤ 17 then (if w ≤ 16 then 16 else 17) else (if w ≤ 18 then 18 else 19)) else (if w ≤ 21 then (if w ≤ 20 then 20 else 21) else (if w ≤ 22 then 22 else 23))) else (if w ≤ 27 then (if w ≤ 25 then (if w ≤ 24 then 24 else 25) else (if w ≤ 26 then 26 else 27)) else (if w ≤ 29 then (if w ≤ 28 then 28 else 29) else (if w ≤ 30 then 30 else 31)))))

def capW_blk1 (w : ℕ) : ℕ := (if w ≤ 47 then (if w ≤ 39 then (if w ≤ 35 then (if w ≤ 33 then (if w ≤ 32 then 32 else 33) else (if w ≤ 34 then 34 else 35)) else (if w ≤ 37 then (if w ≤ 36 then 36 else 37) else (if w ≤ 38 then 38 else 39))) else (if w ≤ 43 then (if w ≤ 41 then (if w ≤ 40 then 40 else 41) else (if w ≤ 42 then 42 else 43)) else (if w ≤ 45 then (if w ≤ 44 then 44 else 45) else (if w ≤ 46 then 46 else 47)))) else (if w ≤ 55 then (if w ≤ 51 then (if w ≤ 49 then (if w ≤ 48 then 48 else 49) else (if w ≤ 50 then 50 else 51)) else (if w ≤ 53 then (if w ≤ 52 then 52 else 53) else (if w ≤ 54 then 54 else 55))) else (if w ≤ 59 then (if w ≤ 57 then (if w ≤ 56 then 56 else 57) else (if w ≤ 58 then 58 else 59)) else (if w ≤ 61 then (if w ≤ 60 then 60 else 140) else (if w ≤ 62 then 220 else 300)))))

def capW_blk2 (w : ℕ) : ℕ := (if w ≤ 79 then (if w ≤ 71 then (if w ≤ 67 then (if w ≤ 65 then (if w ≤ 64 then 380 else 460) else (if w ≤ 66 then 540 else 620)) else (if w ≤ 69 then (if w ≤ 68 then 700 else 780) else (if w ≤ 70 then 860 else 940))) else (if w ≤ 75 then (if w ≤ 73 then (if w ≤ 72 then 1020 else 1100) else (if w ≤ 74 then 1180 else 1260)) else (if w ≤ 77 then (if w ≤ 76 then 1340 else 1420) else (if w ≤ 78 then 1500 else 1580)))) else (if w ≤ 87 then (if w ≤ 83 then (if w ≤ 81 then (if w ≤ 80 then 1660 else 1740) else (if w ≤ 82 then 1820 else 1900)) else (if w ≤ 85 then (if w ≤ 84 then 1980 else 2060) else (if w ≤ 86 then 2140 else 2178))) else (if w ≤ 91 then (if w ≤ 89 then (if w ≤ 88 then 2216 else 2254) else (if w ≤ 90 then 2292 else 2293)) else (if w ≤ 93 then (if w ≤ 92 then 2294 else 2295) else (if w ≤ 94 then 2296 else 2297)))))

def capW_blk3 (w : ℕ) : ℕ := (if w ≤ 111 then (if w ≤ 103 then (if w ≤ 99 then (if w ≤ 97 then (if w ≤ 96 then 2298 else 2299) else (if w ≤ 98 then 2300 else 2301)) else (if w ≤ 101 then (if w ≤ 100 then 2302 else 2303) else (if w ≤ 102 then 2304 else 2305))) else (if w ≤ 107 then (if w ≤ 105 then (if w ≤ 104 then 2306 else 2307) else (if w ≤ 106 then 2308 else 2309)) else (if w ≤ 109 then (if w ≤ 108 then 2310 else 2311) else (if w ≤ 110 then 2312 else 2313)))) else (if w ≤ 119 then (if w ≤ 115 then (if w ≤ 113 then (if w ≤ 112 then 2314 else 2315) else (if w ≤ 114 then 2316 else 2317)) else (if w ≤ 117 then (if w ≤ 116 then 2318 else 2319) else (if w ≤ 118 then 2320 else 2321))) else (if w ≤ 123 then (if w ≤ 121 then (if w ≤ 120 then 2322 else 2323) else (if w ≤ 122 then 2324 else 2325)) else (if w ≤ 125 then (if w ≤ 124 then 2326 else 2327) else (if w ≤ 126 then 2328 else 2329)))))

def capW_blk4 (w : ℕ) : ℕ := (if w ≤ 143 then (if w ≤ 135 then (if w ≤ 131 then (if w ≤ 129 then (if w ≤ 128 then 2330 else 2331) else (if w ≤ 130 then 2332 else 2333)) else (if w ≤ 133 then (if w ≤ 132 then 2334 else 2335) else (if w ≤ 134 then 2336 else 2337))) else (if w ≤ 139 then (if w ≤ 137 then (if w ≤ 136 then 2338 else 2339) else (if w ≤ 138 then 2340 else 2341)) else (if w ≤ 141 then (if w ≤ 140 then 2342 else 2343) else (if w ≤ 142 then 2344 else 2345)))) else (if w ≤ 151 then (if w ≤ 147 then (if w ≤ 145 then (if w ≤ 144 then 2346 else 2347) else (if w ≤ 146 then 2348 else 2349)) else (if w ≤ 149 then (if w ≤ 148 then 2360 else 2440) else (if w ≤ 150 then 2520 else 2600))) else (if w ≤ 155 then (if w ≤ 153 then (if w ≤ 152 then 2680 else 2760) else (if w ≤ 154 then 2840 else 2920)) else (if w ≤ 157 then (if w ≤ 156 then 3000 else 3080) else (if w ≤ 158 then 3160 else 3240)))))

def capW_blk5 (w : ℕ) : ℕ := (if w ≤ 175 then (if w ≤ 167 then (if w ≤ 163 then (if w ≤ 161 then (if w ≤ 160 then 3320 else 3400) else (if w ≤ 162 then 3480 else 3560)) else (if w ≤ 165 then (if w ≤ 164 then 3640 else 3720) else (if w ≤ 166 then 3800 else 3880))) else (if w ≤ 171 then (if w ≤ 169 then (if w ≤ 168 then 3960 else 4040) else (if w ≤ 170 then 4120 else 4200)) else (if w ≤ 173 then (if w ≤ 172 then 4280 else 4318) else (if w ≤ 174 then 4356 else 4394)))) else (if w ≤ 183 then (if w ≤ 179 then (if w ≤ 177 then (if w ≤ 176 then 4432 else 4470) else (if w ≤ 178 then 4508 else 4546)) else (if w ≤ 181 then (if w ≤ 180 then 4584 else 4585) else (if w ≤ 182 then 4586 else 4587))) else (if w ≤ 187 then (if w ≤ 185 then (if w ≤ 184 then 4588 else 4589) else (if w ≤ 186 then 4590 else 4591)) else (if w ≤ 189 then (if w ≤ 188 then 4592 else 4593) else (if w ≤ 190 then 4594 else 4595)))))

def capW_blk6 (w : ℕ) : ℕ := (if w ≤ 207 then (if w ≤ 199 then (if w ≤ 195 then (if w ≤ 193 then (if w ≤ 192 then 4596 else 4597) else (if w ≤ 194 then 4598 else 4599)) else (if w ≤ 197 then (if w ≤ 196 then 4600 else 4601) else (if w ≤ 198 then 4602 else 4603))) else (if w ≤ 203 then (if w ≤ 201 then (if w ≤ 200 then 4604 else 4605) else (if w ≤ 202 then 4606 else 4607)) else (if w ≤ 205 then (if w ≤ 204 then 4608 else 4609) else (if w ≤ 206 then 4610 else 4630)))) else (if w ≤ 215 then (if w ≤ 211 then (if w ≤ 209 then (if w ≤ 208 then 4700 else 4767) else (if w ≤ 210 then 4833 else 4902)) else (if w ≤ 213 then (if w ≤ 212 then 4969 else 5037) else (if w ≤ 214 then 5108 else 5183))) else (if w ≤ 219 then (if w ≤ 217 then (if w ≤ 216 then 5257 else 5330) else (if w ≤ 218 then 5403 else 5476)) else (if w ≤ 221 then (if w ≤ 220 then 5548 else 5622) else (if w ≤ 222 then 5696 else 5777)))))

def capW_blk7 (w : ℕ) : ℕ := (if w ≤ 239 then (if w ≤ 231 then (if w ≤ 227 then (if w ≤ 225 then (if w ≤ 224 then 5858 else 5937) else (if w ≤ 226 then 6017 else 6096)) else (if w ≤ 229 then (if w ≤ 228 then 6175 else 6254) else (if w ≤ 230 then 6334 else 6420))) else (if w ≤ 235 then (if w ≤ 233 then (if w ≤ 232 then 6505 else 6591) else (if w ≤ 234 then 6677 else 6764)) else (if w ≤ 237 then (if w ≤ 236 then 6849 else 6933) else (if w ≤ 238 then 7018 else 7109)))) else (if w ≤ 247 then (if w ≤ 243 then (if w ≤ 241 then (if w ≤ 240 then 7200 else 7292) else (if w ≤ 242 then 7388 else 7479)) else (if w ≤ 245 then (if w ≤ 244 then 7571 else 7663) else (if w ≤ 246 then 7754 else 7849))) else (if w ≤ 251 then (if w ≤ 249 then (if w ≤ 248 then 7949 else 8046) else (if w ≤ 250 then 8145 else 8243)) else (if w ≤ 253 then (if w ≤ 252 then 8342 else 8437) else (if w ≤ 254 then 8533 else 8632)))))

def capW_blk8 (w : ℕ) : ℕ := (if w ≤ 271 then (if w ≤ 263 then (if w ≤ 259 then (if w ≤ 257 then (if w ≤ 256 then 8738 else 8841) else (if w ≤ 258 then 8945 else 9047)) else (if w ≤ 261 then (if w ≤ 260 then 9150 else 9253) else (if w ≤ 262 then 9358 else 9457))) else (if w ≤ 267 then (if w ≤ 265 then (if w ≤ 264 then 9570 else 9684) else (if w ≤ 266 then 9794 else 9904)) else (if w ≤ 269 then (if w ≤ 268 then 10016 else 10124) else (if w ≤ 270 then 10235 else 10343)))) else (if w ≤ 279 then (if w ≤ 275 then (if w ≤ 273 then (if w ≤ 272 then 10457 else 10577) else (if w ≤ 274 then 10697 else 10816)) else (if w ≤ 277 then (if w ≤ 276 then 10936 else 11056) else (if w ≤ 278 then 11173 else 11286))) else (if w ≤ 283 then (if w ≤ 281 then (if w ≤ 280 then 11409 else 12410) else (if w ≤ 282 then 12459 else 12460)) else (if w ≤ 285 then (if w ≤ 284 then 12510 else 12559) else (if w ≤ 286 then 12560 else 12609)))))

def capW_blk9 (w : ℕ) : ℕ := (if w ≤ 303 then (if w ≤ 295 then (if w ≤ 291 then (if w ≤ 289 then (if w ≤ 288 then 12610 else 12659) else (if w ≤ 290 then 12660 else 12710)) else (if w ≤ 293 then (if w ≤ 292 then 12760 else 12809) else (if w ≤ 294 then 12810 else 12859))) else (if w ≤ 299 then (if w ≤ 297 then (if w ≤ 296 then 12860 else 12910) else (if w ≤ 298 then 12959 else 12960)) else (if w ≤ 301 then (if w ≤ 300 then 13010 else 13060) else (if w ≤ 302 then 13109 else 13110)))) else (if w ≤ 311 then (if w ≤ 307 then (if w ≤ 305 then (if w ≤ 304 then 13160 else 13210) else (if w ≤ 306 then 13258 else 13259)) else (if w ≤ 309 then (if w ≤ 308 then 13260 else 13310) else (if w ≤ 310 then 13360 else 13409))) else (if w ≤ 315 then (if w ≤ 313 then (if w ≤ 312 then 13410 else 13460) else (if w ≤ 314 then 13510 else 13559)) else (if w ≤ 317 then (if w ≤ 316 then 13560 else 13609) else (if w ≤ 318 then 13610 else 13660)))))

def capW_blk10 (w : ℕ) : ℕ := (if w ≤ 335 then (if w ≤ 327 then (if w ≤ 323 then (if w ≤ 321 then (if w ≤ 320 then 13709 else 13710) else (if w ≤ 322 then 13760 else 13810)) else (if w ≤ 325 then (if w ≤ 324 then 13860 else 13909) else (if w ≤ 326 then 13910 else 13960))) else (if w ≤ 331 then (if w ≤ 329 then (if w ≤ 328 then 14010 else 14059) else (if w ≤ 330 then 14060 else 14110)) else (if w ≤ 333 then (if w ≤ 332 then 14158 else 14159) else (if w ≤ 334 then 14160 else 14210)))) else (if w ≤ 343 then (if w ≤ 339 then (if w ≤ 337 then (if w ≤ 336 then 14260 else 14310) else (if w ≤ 338 then 14360 else 14409)) else (if w ≤ 341 then (if w ≤ 340 then 14410 else 17459) else (if w ≤ 342 then 17460 else 17510))) else (if w ≤ 347 then (if w ≤ 345 then (if w ≤ 344 then 17559 else 17560) else (if w ≤ 346 then 17610 else 17659)) else (if w ≤ 349 then (if w ≤ 348 then 17660 else 17710) else (if w ≤ 350 then 17759 else 17760)))))

def capW_blk11 (w : ℕ) : ℕ := (if w ≤ 367 then (if w ≤ 359 then (if w ≤ 355 then (if w ≤ 353 then (if w ≤ 352 then 17809 else 17810) else (if w ≤ 354 then 17859 else 17860)) else (if w ≤ 357 then (if w ≤ 356 then 17909 else 17910) else (if w ≤ 358 then 17959 else 17960))) else (if w ≤ 363 then (if w ≤ 361 then (if w ≤ 360 then 18009 else 18010) else (if w ≤ 362 then 18060 else 18109)) else (if w ≤ 365 then (if w ≤ 364 then 18110 else 18159) else (if w ≤ 366 then 18160 else 18209)))) else (if w ≤ 375 then (if w ≤ 371 then (if w ≤ 369 then (if w ≤ 368 then 18210 else 18260) else (if w ≤ 370 then 18310 else 18359)) else (if w ≤ 373 then (if w ≤ 372 then 18360 else 18409) else (if w ≤ 374 then 18410 else 20759))) else (if w ≤ 379 then (if w ≤ 377 then (if w ≤ 376 then 20760 else 20810) else (if w ≤ 378 then 20859 else 20860)) else (if w ≤ 381 then (if w ≤ 380 then 20907 else 20908) else (if w ≤ 382 then 20909 else 20910)))))

def capW_blk12 (w : ℕ) : ℕ := (if w ≤ 399 then (if w ≤ 391 then (if w ≤ 387 then (if w ≤ 385 then (if w ≤ 384 then 20959 else 20960) else (if w ≤ 386 then 21009 else 21010)) else (if w ≤ 389 then (if w ≤ 388 then 21060 else 21109) else (if w ≤ 390 then 21110 else 21157))) else (if w ≤ 395 then (if w ≤ 393 then (if w ≤ 392 then 21158 else 21159) else (if w ≤ 394 then 21160 else 21210)) else (if w ≤ 397 then (if w ≤ 396 then 21260 else 21309) else (if w ≤ 398 then 21310 else 21360)))) else (if w ≤ 407 then (if w ≤ 403 then (if w ≤ 401 then (if w ≤ 400 then 21409 else 21410) else (if w ≤ 402 then 23059 else 23060)) else (if w ≤ 405 then (if w ≤ 404 then 23108 else 23109) else (if w ≤ 406 then 23110 else 23158))) else (if w ≤ 411 then (if w ≤ 409 then (if w ≤ 408 then 23159 else 23160) else (if w ≤ 410 then 23208 else 23209)) else (if w ≤ 413 then (if w ≤ 412 then 23210 else 24107) else (if w ≤ 414 then 24108 else 24109)))))

def capW_blk13 (w : ℕ) : ℕ := (if w ≤ 431 then (if w ≤ 423 then (if w ≤ 419 then (if w ≤ 417 then (if w ≤ 416 then 24110 else 24157) else (if w ≤ 418 then 24158 else 24159)) else (if w ≤ 421 then (if w ≤ 420 then 24160 else 24208) else (if w ≤ 422 then 24209 else 24210))) else (if w ≤ 427 then (if w ≤ 425 then (if w ≤ 424 then 24258 else 24259) else (if w ≤ 426 then 24260 else 24308)) else (if w ≤ 429 then (if w ≤ 428 then 24309 else 24310) else (if w ≤ 430 then 24358 else 24359)))) else (if w ≤ 439 then (if w ≤ 435 then (if w ≤ 433 then (if w ≤ 432 then 24360 else 24407) else (if w ≤ 434 then 24408 else 24409)) else (if w ≤ 437 then (if w ≤ 436 then 24410 else 24950) else (if w ≤ 438 then 24956 else 24962))) else (if w ≤ 443 then (if w ≤ 441 then (if w ≤ 440 then 24968 else 24974) else (if w ≤ 442 then 24980 else 24986)) else (if w ≤ 445 then (if w ≤ 444 then 24992 else 24998) else (if w ≤ 446 then 25004 else 25010)))))

def capW_blk14 (w : ℕ) : ℕ := (if w ≤ 463 then (if w ≤ 455 then (if w ≤ 451 then (if w ≤ 449 then (if w ≤ 448 then 25016 else 25022) else (if w ≤ 450 then 25028 else 25034)) else (if w ≤ 453 then (if w ≤ 452 then 25040 else 25046) else (if w ≤ 454 then 25052 else 25058))) else (if w ≤ 459 then (if w ≤ 457 then (if w ≤ 456 then 25064 else 25070) else (if w ≤ 458 then 25076 else 25082)) else (if w ≤ 461 then (if w ≤ 460 then 25088 else 25094) else (if w ≤ 462 then 25100 else 25106)))) else (if w ≤ 471 then (if w ≤ 467 then (if w ≤ 465 then (if w ≤ 464 then 25112 else 25118) else (if w ≤ 466 then 25124 else 25130)) else (if w ≤ 469 then (if w ≤ 468 then 25136 else 25142) else (if w ≤ 470 then 25148 else 25186))) else (if w ≤ 475 then (if w ≤ 473 then (if w ≤ 472 then 25224 else 25262) else (if w ≤ 474 then 25300 else 25380)) else (if w ≤ 477 then (if w ≤ 476 then 25460 else 25540) else (if w ≤ 478 then 25620 else 25700)))))

def capW_blk15 (w : ℕ) : ℕ := (if w ≤ 495 then (if w ≤ 487 then (if w ≤ 483 then (if w ≤ 481 then (if w ≤ 480 then 25780 else 25860) else (if w ≤ 482 then 25940 else 26020)) else (if w ≤ 485 then (if w ≤ 484 then 26100 else 26180) else (if w ≤ 486 then 26260 else 26340))) else (if w ≤ 491 then (if w ≤ 489 then (if w ≤ 488 then 26420 else 26500) else (if w ≤ 490 then 26580 else 26660)) else (if w ≤ 493 then (if w ≤ 492 then 26740 else 26820) else (if w ≤ 494 then 26900 else 26940)))) else (if w ≤ 503 then (if w ≤ 499 then (if w ≤ 497 then (if w ≤ 496 then 26968 else 26996) else (if w ≤ 498 then 27024 else 27052)) else (if w ≤ 501 then (if w ≤ 500 then 27080 else 27086) else (if w ≤ 502 then 27092 else 27098))) else (if w ≤ 507 then (if w ≤ 505 then (if w ≤ 504 then 27104 else 27110) else (if w ≤ 506 then 27116 else 27122)) else (if w ≤ 509 then (if w ≤ 508 then 27128 else 27134) else (if w ≤ 510 then 27140 else 27146)))))

def capW_blk16 (w : ℕ) : ℕ := (if w ≤ 527 then (if w ≤ 519 then (if w ≤ 515 then (if w ≤ 513 then (if w ≤ 512 then 27152 else 27158) else (if w ≤ 514 then 27164 else 27170)) else (if w ≤ 517 then (if w ≤ 516 then 27176 else 27182) else (if w ≤ 518 then 27188 else 27194))) else (if w ≤ 523 then (if w ≤ 521 then (if w ≤ 520 then 27200 else 27206) else (if w ≤ 522 then 27212 else 27218)) else (if w ≤ 525 then (if w ≤ 524 then 27224 else 27230) else (if w ≤ 526 then 27236 else 27242)))) else (if w ≤ 535 then (if w ≤ 531 then (if w ≤ 529 then (if w ≤ 528 then 27248 else 27254) else (if w ≤ 530 then 27260 else 27266)) else (if w ≤ 533 then (if w ≤ 532 then 27272 else 27278) else (if w ≤ 534 then 27284 else 27290))) else (if w ≤ 539 then (if w ≤ 537 then (if w ≤ 536 then 27296 else 27302) else (if w ≤ 538 then 27308 else 27314)) else (if w ≤ 541 then (if w ≤ 540 then 27320 else 27326) else (if w ≤ 542 then 27332 else 27338)))))

def capW_blk17 (w : ℕ) : ℕ := (if w ≤ 551 then (if w ≤ 547 then (if w ≤ 545 then (if w ≤ 544 then 27344 else 27350) else (if w ≤ 546 then 27356 else 27362)) else (if w ≤ 549 then (if w ≤ 548 then 27368 else 27374) else (if w ≤ 550 then 27380 else 27386))) else (if w ≤ 555 then (if w ≤ 553 then (if w ≤ 552 then 27392 else 27398) else (if w ≤ 554 then 27404 else 27410)) else (if w ≤ 557 then (if w ≤ 556 then 27416 else 27422) else (if w ≤ 558 then 27428 else 27434))))

def capW8000 (w : ℕ) : ℕ :=
  if w ≤ 559 then (if w ≤ 287 then (if w ≤ 159 then (if w ≤ 95 then (if w ≤ 63 then (if w ≤ 31 then capW_blk0 w else capW_blk1 w) else capW_blk2 w) else (if w ≤ 127 then capW_blk3 w else capW_blk4 w)) else (if w ≤ 223 then (if w ≤ 191 then capW_blk5 w else capW_blk6 w) else (if w ≤ 255 then capW_blk7 w else capW_blk8 w))) else (if w ≤ 447 then (if w ≤ 383 then (if w ≤ 351 then (if w ≤ 319 then capW_blk9 w else capW_blk10 w) else capW_blk11 w) else (if w ≤ 415 then capW_blk12 w else capW_blk13 w)) else (if w ≤ 511 then (if w ≤ 479 then capW_blk14 w else capW_blk15 w) else (if w ≤ 543 then capW_blk16 w else capW_blk17 w)))) else 27440

def capInvGo (v lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let m := (lo + hi) / 2
      if v ≤ capW8000 m then capInvGo v lo m fuel
      else capInvGo v (m + 1) hi fuel

def capInv8000 (v : ℕ) : ℕ :=
  if 27440 < v then 561 else capInvGo v 0 561 12

def exact4dO1_8000 (b j t : ℕ) : ℕ :=
  let K := min (min t b) (j / 3) + 1
  let d1 := K * (K - 1) / 2
  let d2 := K * (K - 1) * (2 * K - 1) / 6
  let d3 := d1 * d1
  let C := j + 2
  let C2 := C * C
  let bb2 := 2 * b + 2
  let pos := bb2 * C2 * K + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * d3
  let neg := j * C2 * K + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2
  let jpar := j % 2
  let k0 := 1 - jpar
  let cntOdd := (K + jpar) / 2
  let sumK := cntOdd * (k0 + cntOdd - 1)
  let oddCorr := (bb2 - j) * cntOdd + sumK
  (pos - neg - oddCorr) / 8

def denomNat (u : ℕ) : ℕ :=
  let q := u / 6
  let r := u % 6
  let qm1 := q - 1
  let qm2 := q - 2
  1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * qm1 / 2) + 6 * q * qm1 * qm2

def denomSub (v sub : ℕ) : ℕ :=
  if v < sub then 0 else denomNat (v - sub)

def cumulNatPure (d u : ℕ) : ℕ :=
  let v := min u (3 * d)
  let pos := denomNat v + denomSub v (2 * d + 3) + denomSub v (2 * d + 4) + denomSub v (2 * d + 5)
  let neg := denomSub v (d + 1) + denomSub v (d + 2) + denomSub v (d + 3) + denomSub v (3 * d + 6)
  pos - neg

def cappedNatPure (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPure d u
  let s := 3 * (cap + 1)
  if d < cap + 1 || u < s then c1
  else c1 - cumulNatPure (d - cap - 1) (u - s)

def checkCopos3One (d0 d1 d2 b01 b02 b12 : ℤ) : Bool :=
  if d0 == 0 then
    decide (0 ≤ b01 ∧ 0 ≤ b02 ∧ (0 ≤ b12 ∨ b12 * b12 ≤ d1 * d2))
  else
    let n01 := min b01 0
    let n02 := min b02 0
    let c11 := d0 * d1 - n01 * n01
    let c22 := d0 * d2 - n02 * n02
    let c12 := d0 * b12 - n01 * n02
    decide (0 ≤ c11 ∧ 0 ≤ c22 ∧ (0 ≤ c12 ∨ c12 * c12 ≤ c11 * c22))

def checkCopos3 (a00 a11 a22 a01 a02 a12 : ℤ) : Bool :=
  if a00 < 0 || a11 < 0 || a22 < 0 then false
  else
    checkCopos3One a00 a11 a22 a01 a02 a12 ||
    checkCopos3One a11 a22 a00 a12 a01 a02 ||
    checkCopos3One a22 a00 a11 a02 a12 a01

def subcones27 : Array (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := #[
  (0, (7, 6, 2), (7, 7, 2), (9, 9, 3)),
  (0, (5, 4, 1), (7, 6, 2), (7, 7, 2)),
  (0, (5, 4, 1), (5, 5, 1), (7, 7, 2)),
  (0, (3, 2, 0), (5, 4, 1), (5, 5, 1)),
  (0, (3, 2, 0), (3, 3, 0), (5, 5, 1)),
  (0, (5, 3, 1), (5, 4, 1), (7, 6, 2)),
  (0, (3, 1, 0), (5, 3, 1), (5, 4, 1)),
  (0, (3, 1, 0), (3, 2, 0), (5, 4, 1)),
  (0, (3, 0, 0), (3, 1, 0), (5, 3, 1)),
  (1, (3, 8, 2), (3, 7, 2), (3, 9, 3)),
  (1, (3, 6, 1), (3, 8, 2), (3, 7, 2)),
  (1, (3, 6, 1), (3, 5, 1), (3, 7, 2)),
  (1, (3, 4, 0), (3, 6, 1), (3, 5, 1)),
  (1, (3, 4, 0), (3, 3, 0), (3, 5, 1)),
  (1, (3, 7, 1), (3, 6, 1), (3, 8, 2)),
  (1, (3, 5, 0), (3, 7, 1), (3, 6, 1)),
  (1, (3, 5, 0), (3, 4, 0), (3, 6, 1)),
  (1, (3, 6, 0), (3, 5, 0), (3, 7, 1)),
  (2, (7, 7, 2), (7, 9, 3), (9, 9, 3)),
  (2, (5, 7, 2), (7, 7, 2), (7, 9, 3)),
  (2, (5, 7, 2), (5, 9, 3), (7, 9, 3)),
  (2, (3, 7, 2), (5, 7, 2), (5, 9, 3)),
  (2, (3, 7, 2), (3, 9, 3), (5, 9, 3)),
  (2, (5, 5, 1), (5, 7, 2), (7, 7, 2)),
  (2, (3, 5, 1), (5, 5, 1), (5, 7, 2)),
  (2, (3, 5, 1), (3, 7, 2), (5, 7, 2)),
  (2, (3, 3, 0), (3, 5, 1), (5, 5, 1))
]

def g0Box (b_hi j_hi t_hi : ℕ) : Shape :=
  let j' := max j_hi (3 * t_hi + 3)
  ⟨max b_hi j', j', t_hi⟩

structure BAGram where
  g00 : ℕ
  g01 : ℕ
  g02 : ℕ
  g11 : ℕ
  g12 : ℕ
  g22 : ℕ

def evalBAGram (G : BAGram) (pb pj pt qb qj qt : ℕ) : ℕ :=
  let up := pb - pj
  let vp := pj - 3 * pt
  let uq := qb - qj
  let vq := qj - 3 * qt
  up * (G.g00 * uq + G.g01 * vq + G.g02 * qt) +
  vp * (G.g01 * uq + G.g11 * vq + G.g12 * qt) +
  pt * (G.g02 * uq + G.g12 * vq + G.g22 * qt)

def baLinWeights (G : BAGram) (qb qj qt : ℕ) : ℕ × ℕ × ℕ :=
  let qbb := max qb qj
  let qtt := min qt (qj / 3)
  let uq := qbb - qj
  let vq := qj - 3 * qtt
  let l0 := G.g00 * uq + G.g01 * vq + G.g02 * qtt
  let l1 := G.g01 * uq + G.g11 * vq + G.g12 * qtt
  let l2 := G.g02 * uq + G.g12 * vq + G.g22 * qtt
  (l0, l1 - l0, l2 - 3 * l1)

def evalBALin (w : ℕ × ℕ × ℕ) (b j t : ℕ) : ℕ :=
  w.1 * max b j + w.2.1 * j + w.2.2 * t

def BAGram.beq (G1 G2 : BAGram) : Bool :=
  G1.g00 == G2.g00 && G1.g01 == G2.g01 && G1.g02 == G2.g02 &&
  G1.g11 == G2.g11 && G1.g12 == G2.g12 && G1.g22 == G2.g22

def slopeVal (k b j t : ℕ) : ℕ :=
  match k with
  | 0 => b + 5 * j + 9 * t
  | 1 => b + 10 * j + 18 * t
  | 2 => b + 20 * j + 35 * t
  | 3 => 2 * b + 5 * j + 10 * t
  | 4 => b + 3 * j + 18 * t
  | 5 => b + 8 * j + 5 * t
  | 6 => b + 5 * j
  | 7 => b + 10 * j
  | 8 => b + 16 * j
  | 9 => b + 25 * j
  | 10 => b + 40 * j
  | 11 => b + 70 * j
  | 12 => b + 2 * j
  | _ => b

structure TileCert where
  b_lo : ℕ
  b_hi : ℕ
  j_lo : ℕ
  j_hi : ℕ
  t_lo : ℕ
  t_hi : ℕ
  ex_num : ℕ
  gram : BAGram
  alpha_N : Array ℕ                                       
  isTypeA : Bool
                                                                                      
  bps : Array (ℕ × ℕ × ℤ × ℤ × List ℕ)

def exR7Loop (W_hi t_lo MA_u : ℕ) (v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    let drop := if v ≤ t_lo + 1 then 25 * (v - 1) else 25
    let w1 := W_hi - drop
    let w2 := (2 * W_hi) / v
    let wu := min w1 w2
    exR7Loop W_hi t_lo MA_u (v + 1) fuel (acc + min (capW8000 wu) MA_u)

def checkExNumN (W_lo W_hi t_lo : ℕ) (g0 : Shape) (G : BAGram) (ex_num : ℕ) : Bool :=
  let MA_u := capW8000 W_lo
  let vmax := (2 * W_hi) / 11
  let r7sum := if vmax < 2 then 0 else exR7Loop W_hi t_lo MA_u 2 (vmax - 1) 0
  if EX_DEN * r7sum ≤ ex_num * MA_u then true
  else
    let Ms_u := if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0
    let Q_self := evalBAGram G g0.b g0.j g0.t g0.b g0.j g0.t
    decide (EX_DEN * EX_DEN * Ms_u * Q_self ≤
      1920 * CAP_UNIT * ex_num * MA_u * (ex_num * MA_u + EX_DEN * Ms_u))

def tailCapU (MA_u B J T j : ℕ) : ℕ :=
  if 2 * J < j then 0
  else min (capW8000 ((2 * (B + 5 * J + 9 * T)) / j)) MA_u

def tailCapSumLoop (MA_u B J T : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, j, acc => tailCapSumLoop MA_u B J T fuel (j + 1) (acc + tailCapU MA_u B J T j)

def tailCapSum (MA_u B J T n : ℕ) : ℕ := tailCapSumLoop MA_u B J T n 1 0

def slopesCheckLoop (alpha_N : Array ℕ) (rb rj rt lhs rhs : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if lhs ≤ rhs * alpha_N[k]! * slopeVal k rb rj rt then
      slopesCheckLoop alpha_N rb rj rt lhs rhs k
    else false

def slopesEndpointReject (alpha_N : Array ℕ) (b0 j0 t0 rem0 b1 j1 t1 rem1 : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let a := alpha_N[k]!
    if (4 * EX_DEN) * a * slopeVal k b0 j0 t0 < rem0 * SCALE_A &&
       (4 * EX_DEN) * a * slopeVal k b1 j1 t1 < rem1 * SCALE_A then
      true
    else
      slopesEndpointReject alpha_N b0 j0 t0 rem0 b1 j1 t1 rem1 k

def canFitE0Loop (b_lo j_lo t_lo MA_u MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e0 =>
    let rb := B - e0 * b_lo
    let rj := J - e0 * j_lo
    let rt := T - e0 * t_lo
    let sub := 4 * e0 * (EX_DEN + ex_num)
    let hit :=
      if s_lo * EX_DEN ≤ sub then true
      else if rj == 0 then false
      else
        let rem4E := s_lo * EX_DEN - sub
        if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
        else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
        else
          let r_rem := max 1 (r_max - e0)
          let ksum_r := tailCapSum MA_u rb rj rt (min (2 * rj) r_rem)
          !(4 * EX_DEN * ksum_r < rem4E * MA_u)
    if hit then true else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel (e0 + 1)

def canFitN (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : Bool :=
  if s_lo == 0 then true
  else if J == 0 then false
  else
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
    let sub1 := 4 * emax * (EX_DEN + ex_num)
    if sub1 < s_lo * EX_DEN then
      let rem0 := s_lo * EX_DEN
      let rem1 := s_lo * EX_DEN - sub1
      let b1 := B - emax * b_lo
      let j1 := J - emax * j_lo
      let t1 := T - emax * t_lo
      if evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 &&
         evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 then
        false
      else if slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 then
        false
      else
        let ksum := tailCapSum MA_u B J T (min (2 * J) r_max)
        if 4 * ksum < s_lo * MA_u then false
        else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0
    else
      let ksum := tailCapSum MA_u B J T (min (2 * J) r_max)
      if 4 * ksum < s_lo * MA_u then false
      else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0

def s3Pers (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

def chamberMixZPers (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

def baFast (g0 p q : Shape) : ℕ :=
  let c2 := bentGraph77 g0
  let c3 := bentLift77 (K1_13.taylorLength - 4) g0
  let c4 := bentLift77 (K1_13.taylorLength - 3) g0
  (chamberMixZPers p.b p.j p.t q.b q.j q.t
    ((c2.1.b : ℤ) - c2.1.j) ((c2.1.j : ℤ) - 3 * c2.1.t) ((c2.1.t : ℤ) - 2 * c2.2) c2.2
    ((c3.1.b : ℤ) - c3.1.j) ((c3.1.j : ℤ) - 3 * c3.1.t) ((c3.1.t : ℤ) - 2 * c3.2) c3.2
    ((c4.1.b : ℤ) - c4.1.j) ((c4.1.j : ℤ) - 3 * c4.1.t) ((c4.1.t : ℤ) - 2 * c4.2) c4.2).toNat

end Koala6978.Jet4.Subcase2bCertBase
