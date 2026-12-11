import ProximityPrize.SubmissionLower.Rescue739Pure00
import ProximityPrize.SubmissionLower.Rescue739Pure06
import ProximityPrize.SubmissionLower.Rescue739Pure07
import ProximityPrize.SubmissionLower.Rescue739Pure09
import ProximityPrize.SubmissionLower.Rescue739Pure10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bSound24k_V4
open K1_13
open Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound24k_V2
open Koala6978.Jet4.Subcase2bSound24k_Alpha

def NEED_EFF_SHIFT1 : ℕ := 727758890175462557

def W_CAP_EFF_MAX : ℕ := 546

@[inline] def nmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

@[inline] def nmax (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

@[inline] def nlt (a b : ℕ) : Bool := Nat.ble (Nat.add a 1) b

def capW_blk0F (w : ℕ) : ℕ := (match Nat.ble w 15 with | true => (match Nat.ble w 7 with | true => (match Nat.ble w 3 with | true => (match Nat.ble w 1 with | true => (match Nat.ble w 0 with | true => 0 | false => 1) | false => (match Nat.ble w 2 with | true => 2 | false => 3)) | false => (match Nat.ble w 5 with | true => (match Nat.ble w 4 with | true => 4 | false => 5) | false => (match Nat.ble w 6 with | true => 6 | false => 7))) | false => (match Nat.ble w 11 with | true => (match Nat.ble w 9 with | true => (match Nat.ble w 8 with | true => 8 | false => 9) | false => (match Nat.ble w 10 with | true => 10 | false => 11)) | false => (match Nat.ble w 13 with | true => (match Nat.ble w 12 with | true => 12 | false => 13) | false => (match Nat.ble w 14 with | true => 14 | false => 15)))) | false => (match Nat.ble w 23 with | true => (match Nat.ble w 19 with | true => (match Nat.ble w 17 with | true => (match Nat.ble w 16 with | true => 16 | false => 17) | false => (match Nat.ble w 18 with | true => 18 | false => 19)) | false => (match Nat.ble w 21 with | true => (match Nat.ble w 20 with | true => 20 | false => 21) | false => (match Nat.ble w 22 with | true => 22 | false => 23))) | false => (match Nat.ble w 27 with | true => (match Nat.ble w 25 with | true => (match Nat.ble w 24 with | true => 24 | false => 25) | false => (match Nat.ble w 26 with | true => 26 | false => 27)) | false => (match Nat.ble w 29 with | true => (match Nat.ble w 28 with | true => 28 | false => 29) | false => (match Nat.ble w 30 with | true => 30 | false => 31)))))

def capW_blk1F (w : ℕ) : ℕ := (match Nat.ble w 47 with | true => (match Nat.ble w 39 with | true => (match Nat.ble w 35 with | true => (match Nat.ble w 33 with | true => (match Nat.ble w 32 with | true => 32 | false => 33) | false => (match Nat.ble w 34 with | true => 34 | false => 35)) | false => (match Nat.ble w 37 with | true => (match Nat.ble w 36 with | true => 36 | false => 37) | false => (match Nat.ble w 38 with | true => 38 | false => 39))) | false => (match Nat.ble w 43 with | true => (match Nat.ble w 41 with | true => (match Nat.ble w 40 with | true => 40 | false => 41) | false => (match Nat.ble w 42 with | true => 42 | false => 43)) | false => (match Nat.ble w 45 with | true => (match Nat.ble w 44 with | true => 44 | false => 45) | false => (match Nat.ble w 46 with | true => 46 | false => 47)))) | false => (match Nat.ble w 55 with | true => (match Nat.ble w 51 with | true => (match Nat.ble w 49 with | true => (match Nat.ble w 48 with | true => 48 | false => 49) | false => (match Nat.ble w 50 with | true => 50 | false => 51)) | false => (match Nat.ble w 53 with | true => (match Nat.ble w 52 with | true => 52 | false => 53) | false => (match Nat.ble w 54 with | true => 54 | false => 55))) | false => (match Nat.ble w 59 with | true => (match Nat.ble w 57 with | true => (match Nat.ble w 56 with | true => 56 | false => 57) | false => (match Nat.ble w 58 with | true => 58 | false => 59)) | false => (match Nat.ble w 61 with | true => (match Nat.ble w 60 with | true => 60 | false => 140) | false => (match Nat.ble w 62 with | true => 220 | false => 300)))))

def capW_blk2F (w : ℕ) : ℕ := (match Nat.ble w 79 with | true => (match Nat.ble w 71 with | true => (match Nat.ble w 67 with | true => (match Nat.ble w 65 with | true => (match Nat.ble w 64 with | true => 380 | false => 460) | false => (match Nat.ble w 66 with | true => 540 | false => 620)) | false => (match Nat.ble w 69 with | true => (match Nat.ble w 68 with | true => 700 | false => 780) | false => (match Nat.ble w 70 with | true => 860 | false => 940))) | false => (match Nat.ble w 75 with | true => (match Nat.ble w 73 with | true => (match Nat.ble w 72 with | true => 1020 | false => 1100) | false => (match Nat.ble w 74 with | true => 1180 | false => 1260)) | false => (match Nat.ble w 77 with | true => (match Nat.ble w 76 with | true => 1340 | false => 1420) | false => (match Nat.ble w 78 with | true => 1500 | false => 1580)))) | false => (match Nat.ble w 87 with | true => (match Nat.ble w 83 with | true => (match Nat.ble w 81 with | true => (match Nat.ble w 80 with | true => 1660 | false => 1740) | false => (match Nat.ble w 82 with | true => 1820 | false => 1900)) | false => (match Nat.ble w 85 with | true => (match Nat.ble w 84 with | true => 1980 | false => 2060) | false => (match Nat.ble w 86 with | true => 2140 | false => 2178))) | false => (match Nat.ble w 91 with | true => (match Nat.ble w 89 with | true => (match Nat.ble w 88 with | true => 2216 | false => 2254) | false => (match Nat.ble w 90 with | true => 2292 | false => 2293)) | false => (match Nat.ble w 93 with | true => (match Nat.ble w 92 with | true => 2294 | false => 2295) | false => (match Nat.ble w 94 with | true => 2296 | false => 2297)))))

def capW_blk3F (w : ℕ) : ℕ := (match Nat.ble w 111 with | true => (match Nat.ble w 103 with | true => (match Nat.ble w 99 with | true => (match Nat.ble w 97 with | true => (match Nat.ble w 96 with | true => 2298 | false => 2299) | false => (match Nat.ble w 98 with | true => 2300 | false => 2301)) | false => (match Nat.ble w 101 with | true => (match Nat.ble w 100 with | true => 2302 | false => 2303) | false => (match Nat.ble w 102 with | true => 2304 | false => 2305))) | false => (match Nat.ble w 107 with | true => (match Nat.ble w 105 with | true => (match Nat.ble w 104 with | true => 2306 | false => 2307) | false => (match Nat.ble w 106 with | true => 2308 | false => 2309)) | false => (match Nat.ble w 109 with | true => (match Nat.ble w 108 with | true => 2310 | false => 2311) | false => (match Nat.ble w 110 with | true => 2312 | false => 2313)))) | false => (match Nat.ble w 119 with | true => (match Nat.ble w 115 with | true => (match Nat.ble w 113 with | true => (match Nat.ble w 112 with | true => 2314 | false => 2315) | false => (match Nat.ble w 114 with | true => 2316 | false => 2317)) | false => (match Nat.ble w 117 with | true => (match Nat.ble w 116 with | true => 2318 | false => 2319) | false => (match Nat.ble w 118 with | true => 2320 | false => 2321))) | false => (match Nat.ble w 123 with | true => (match Nat.ble w 121 with | true => (match Nat.ble w 120 with | true => 2322 | false => 2323) | false => (match Nat.ble w 122 with | true => 2324 | false => 2325)) | false => (match Nat.ble w 125 with | true => (match Nat.ble w 124 with | true => 2326 | false => 2327) | false => (match Nat.ble w 126 with | true => 2328 | false => 2329)))))

def capW_blk4F (w : ℕ) : ℕ := (match Nat.ble w 143 with | true => (match Nat.ble w 135 with | true => (match Nat.ble w 131 with | true => (match Nat.ble w 129 with | true => (match Nat.ble w 128 with | true => 2330 | false => 2331) | false => (match Nat.ble w 130 with | true => 2332 | false => 2333)) | false => (match Nat.ble w 133 with | true => (match Nat.ble w 132 with | true => 2334 | false => 2335) | false => (match Nat.ble w 134 with | true => 2336 | false => 2337))) | false => (match Nat.ble w 139 with | true => (match Nat.ble w 137 with | true => (match Nat.ble w 136 with | true => 2338 | false => 2339) | false => (match Nat.ble w 138 with | true => 2340 | false => 2341)) | false => (match Nat.ble w 141 with | true => (match Nat.ble w 140 with | true => 2342 | false => 2343) | false => (match Nat.ble w 142 with | true => 2344 | false => 2345)))) | false => (match Nat.ble w 151 with | true => (match Nat.ble w 147 with | true => (match Nat.ble w 145 with | true => (match Nat.ble w 144 with | true => 2346 | false => 2347) | false => (match Nat.ble w 146 with | true => 2348 | false => 2349)) | false => (match Nat.ble w 149 with | true => (match Nat.ble w 148 with | true => 2360 | false => 2440) | false => (match Nat.ble w 150 with | true => 2520 | false => 2600))) | false => (match Nat.ble w 155 with | true => (match Nat.ble w 153 with | true => (match Nat.ble w 152 with | true => 2680 | false => 2760) | false => (match Nat.ble w 154 with | true => 2840 | false => 2920)) | false => (match Nat.ble w 157 with | true => (match Nat.ble w 156 with | true => 3000 | false => 3080) | false => (match Nat.ble w 158 with | true => 3160 | false => 3240)))))

def capW_blk5F (w : ℕ) : ℕ := (match Nat.ble w 175 with | true => (match Nat.ble w 167 with | true => (match Nat.ble w 163 with | true => (match Nat.ble w 161 with | true => (match Nat.ble w 160 with | true => 3320 | false => 3400) | false => (match Nat.ble w 162 with | true => 3480 | false => 3560)) | false => (match Nat.ble w 165 with | true => (match Nat.ble w 164 with | true => 3640 | false => 3720) | false => (match Nat.ble w 166 with | true => 3800 | false => 3880))) | false => (match Nat.ble w 171 with | true => (match Nat.ble w 169 with | true => (match Nat.ble w 168 with | true => 3960 | false => 4040) | false => (match Nat.ble w 170 with | true => 4120 | false => 4200)) | false => (match Nat.ble w 173 with | true => (match Nat.ble w 172 with | true => 4280 | false => 4318) | false => (match Nat.ble w 174 with | true => 4356 | false => 4394)))) | false => (match Nat.ble w 183 with | true => (match Nat.ble w 179 with | true => (match Nat.ble w 177 with | true => (match Nat.ble w 176 with | true => 4432 | false => 4470) | false => (match Nat.ble w 178 with | true => 4508 | false => 4546)) | false => (match Nat.ble w 181 with | true => (match Nat.ble w 180 with | true => 4584 | false => 4585) | false => (match Nat.ble w 182 with | true => 4586 | false => 4587))) | false => (match Nat.ble w 187 with | true => (match Nat.ble w 185 with | true => (match Nat.ble w 184 with | true => 4588 | false => 4589) | false => (match Nat.ble w 186 with | true => 4590 | false => 4591)) | false => (match Nat.ble w 189 with | true => (match Nat.ble w 188 with | true => 4592 | false => 4593) | false => (match Nat.ble w 190 with | true => 4594 | false => 4595)))))

def capW_blk6F (w : ℕ) : ℕ := (match Nat.ble w 207 with | true => (match Nat.ble w 199 with | true => (match Nat.ble w 195 with | true => (match Nat.ble w 193 with | true => (match Nat.ble w 192 with | true => 4596 | false => 4597) | false => (match Nat.ble w 194 with | true => 4598 | false => 4599)) | false => (match Nat.ble w 197 with | true => (match Nat.ble w 196 with | true => 4600 | false => 4601) | false => (match Nat.ble w 198 with | true => 4602 | false => 4603))) | false => (match Nat.ble w 203 with | true => (match Nat.ble w 201 with | true => (match Nat.ble w 200 with | true => 4604 | false => 4605) | false => (match Nat.ble w 202 with | true => 4606 | false => 4607)) | false => (match Nat.ble w 205 with | true => (match Nat.ble w 204 with | true => 4608 | false => 4609) | false => (match Nat.ble w 206 with | true => 4610 | false => 4630)))) | false => (match Nat.ble w 215 with | true => (match Nat.ble w 211 with | true => (match Nat.ble w 209 with | true => (match Nat.ble w 208 with | true => 4700 | false => 4767) | false => (match Nat.ble w 210 with | true => 4833 | false => 4902)) | false => (match Nat.ble w 213 with | true => (match Nat.ble w 212 with | true => 4969 | false => 5037) | false => (match Nat.ble w 214 with | true => 5108 | false => 5183))) | false => (match Nat.ble w 219 with | true => (match Nat.ble w 217 with | true => (match Nat.ble w 216 with | true => 5257 | false => 5330) | false => (match Nat.ble w 218 with | true => 5403 | false => 5476)) | false => (match Nat.ble w 221 with | true => (match Nat.ble w 220 with | true => 5548 | false => 5622) | false => (match Nat.ble w 222 with | true => 5696 | false => 5777)))))

def capW_blk7F (w : ℕ) : ℕ := (match Nat.ble w 239 with | true => (match Nat.ble w 231 with | true => (match Nat.ble w 227 with | true => (match Nat.ble w 225 with | true => (match Nat.ble w 224 with | true => 5858 | false => 5937) | false => (match Nat.ble w 226 with | true => 6017 | false => 6096)) | false => (match Nat.ble w 229 with | true => (match Nat.ble w 228 with | true => 6175 | false => 6254) | false => (match Nat.ble w 230 with | true => 6334 | false => 6420))) | false => (match Nat.ble w 235 with | true => (match Nat.ble w 233 with | true => (match Nat.ble w 232 with | true => 6505 | false => 6591) | false => (match Nat.ble w 234 with | true => 6677 | false => 6764)) | false => (match Nat.ble w 237 with | true => (match Nat.ble w 236 with | true => 6849 | false => 6933) | false => (match Nat.ble w 238 with | true => 7018 | false => 7109)))) | false => (match Nat.ble w 247 with | true => (match Nat.ble w 243 with | true => (match Nat.ble w 241 with | true => (match Nat.ble w 240 with | true => 7200 | false => 7292) | false => (match Nat.ble w 242 with | true => 7388 | false => 7479)) | false => (match Nat.ble w 245 with | true => (match Nat.ble w 244 with | true => 7571 | false => 7663) | false => (match Nat.ble w 246 with | true => 7754 | false => 7849))) | false => (match Nat.ble w 251 with | true => (match Nat.ble w 249 with | true => (match Nat.ble w 248 with | true => 7949 | false => 8046) | false => (match Nat.ble w 250 with | true => 8145 | false => 8243)) | false => (match Nat.ble w 253 with | true => (match Nat.ble w 252 with | true => 8342 | false => 8437) | false => (match Nat.ble w 254 with | true => 8533 | false => 8632)))))

def capW_blk8F (w : ℕ) : ℕ := (match Nat.ble w 271 with | true => (match Nat.ble w 263 with | true => (match Nat.ble w 259 with | true => (match Nat.ble w 257 with | true => (match Nat.ble w 256 with | true => 8738 | false => 8841) | false => (match Nat.ble w 258 with | true => 8945 | false => 9047)) | false => (match Nat.ble w 261 with | true => (match Nat.ble w 260 with | true => 9150 | false => 9253) | false => (match Nat.ble w 262 with | true => 9358 | false => 9457))) | false => (match Nat.ble w 267 with | true => (match Nat.ble w 265 with | true => (match Nat.ble w 264 with | true => 9570 | false => 9684) | false => (match Nat.ble w 266 with | true => 9794 | false => 9904)) | false => (match Nat.ble w 269 with | true => (match Nat.ble w 268 with | true => 10016 | false => 10124) | false => (match Nat.ble w 270 with | true => 10235 | false => 10343)))) | false => (match Nat.ble w 279 with | true => (match Nat.ble w 275 with | true => (match Nat.ble w 273 with | true => (match Nat.ble w 272 with | true => 10457 | false => 10577) | false => (match Nat.ble w 274 with | true => 10697 | false => 10816)) | false => (match Nat.ble w 277 with | true => (match Nat.ble w 276 with | true => 10936 | false => 11056) | false => (match Nat.ble w 278 with | true => 11173 | false => 11286))) | false => (match Nat.ble w 283 with | true => (match Nat.ble w 281 with | true => (match Nat.ble w 280 with | true => 11409 | false => 12410) | false => (match Nat.ble w 282 with | true => 12459 | false => 12460)) | false => (match Nat.ble w 285 with | true => (match Nat.ble w 284 with | true => 12510 | false => 12559) | false => (match Nat.ble w 286 with | true => 12560 | false => 12609)))))

def capW_blk9F (w : ℕ) : ℕ := (match Nat.ble w 303 with | true => (match Nat.ble w 295 with | true => (match Nat.ble w 291 with | true => (match Nat.ble w 289 with | true => (match Nat.ble w 288 with | true => 12610 | false => 12659) | false => (match Nat.ble w 290 with | true => 12660 | false => 12710)) | false => (match Nat.ble w 293 with | true => (match Nat.ble w 292 with | true => 12760 | false => 12809) | false => (match Nat.ble w 294 with | true => 12810 | false => 12859))) | false => (match Nat.ble w 299 with | true => (match Nat.ble w 297 with | true => (match Nat.ble w 296 with | true => 12860 | false => 12910) | false => (match Nat.ble w 298 with | true => 12959 | false => 12960)) | false => (match Nat.ble w 301 with | true => (match Nat.ble w 300 with | true => 13010 | false => 13060) | false => (match Nat.ble w 302 with | true => 13109 | false => 13110)))) | false => (match Nat.ble w 311 with | true => (match Nat.ble w 307 with | true => (match Nat.ble w 305 with | true => (match Nat.ble w 304 with | true => 13160 | false => 13210) | false => (match Nat.ble w 306 with | true => 13258 | false => 13259)) | false => (match Nat.ble w 309 with | true => (match Nat.ble w 308 with | true => 13260 | false => 13310) | false => (match Nat.ble w 310 with | true => 13360 | false => 13409))) | false => (match Nat.ble w 315 with | true => (match Nat.ble w 313 with | true => (match Nat.ble w 312 with | true => 13410 | false => 13460) | false => (match Nat.ble w 314 with | true => 13510 | false => 13559)) | false => (match Nat.ble w 317 with | true => (match Nat.ble w 316 with | true => 13560 | false => 13609) | false => (match Nat.ble w 318 with | true => 13610 | false => 13660)))))

def capW_blk10F (w : ℕ) : ℕ := (match Nat.ble w 335 with | true => (match Nat.ble w 327 with | true => (match Nat.ble w 323 with | true => (match Nat.ble w 321 with | true => (match Nat.ble w 320 with | true => 13709 | false => 13710) | false => (match Nat.ble w 322 with | true => 13760 | false => 13810)) | false => (match Nat.ble w 325 with | true => (match Nat.ble w 324 with | true => 13860 | false => 13909) | false => (match Nat.ble w 326 with | true => 13910 | false => 13960))) | false => (match Nat.ble w 331 with | true => (match Nat.ble w 329 with | true => (match Nat.ble w 328 with | true => 14010 | false => 14059) | false => (match Nat.ble w 330 with | true => 14060 | false => 14110)) | false => (match Nat.ble w 333 with | true => (match Nat.ble w 332 with | true => 14158 | false => 14159) | false => (match Nat.ble w 334 with | true => 14160 | false => 14210)))) | false => (match Nat.ble w 343 with | true => (match Nat.ble w 339 with | true => (match Nat.ble w 337 with | true => (match Nat.ble w 336 with | true => 14260 | false => 14310) | false => (match Nat.ble w 338 with | true => 14360 | false => 14409)) | false => (match Nat.ble w 341 with | true => (match Nat.ble w 340 with | true => 14410 | false => 17459) | false => (match Nat.ble w 342 with | true => 17460 | false => 17510))) | false => (match Nat.ble w 347 with | true => (match Nat.ble w 345 with | true => (match Nat.ble w 344 with | true => 17559 | false => 17560) | false => (match Nat.ble w 346 with | true => 17610 | false => 17659)) | false => (match Nat.ble w 349 with | true => (match Nat.ble w 348 with | true => 17660 | false => 17710) | false => (match Nat.ble w 350 with | true => 17759 | false => 17760)))))

def capW_blk11F (w : ℕ) : ℕ := (match Nat.ble w 367 with | true => (match Nat.ble w 359 with | true => (match Nat.ble w 355 with | true => (match Nat.ble w 353 with | true => (match Nat.ble w 352 with | true => 17809 | false => 17810) | false => (match Nat.ble w 354 with | true => 17859 | false => 17860)) | false => (match Nat.ble w 357 with | true => (match Nat.ble w 356 with | true => 17909 | false => 17910) | false => (match Nat.ble w 358 with | true => 17959 | false => 17960))) | false => (match Nat.ble w 363 with | true => (match Nat.ble w 361 with | true => (match Nat.ble w 360 with | true => 18009 | false => 18010) | false => (match Nat.ble w 362 with | true => 18060 | false => 18109)) | false => (match Nat.ble w 365 with | true => (match Nat.ble w 364 with | true => 18110 | false => 18159) | false => (match Nat.ble w 366 with | true => 18160 | false => 18209)))) | false => (match Nat.ble w 375 with | true => (match Nat.ble w 371 with | true => (match Nat.ble w 369 with | true => (match Nat.ble w 368 with | true => 18210 | false => 18260) | false => (match Nat.ble w 370 with | true => 18310 | false => 18359)) | false => (match Nat.ble w 373 with | true => (match Nat.ble w 372 with | true => 18360 | false => 18409) | false => (match Nat.ble w 374 with | true => 18410 | false => 20759))) | false => (match Nat.ble w 379 with | true => (match Nat.ble w 377 with | true => (match Nat.ble w 376 with | true => 20760 | false => 20810) | false => (match Nat.ble w 378 with | true => 20859 | false => 20860)) | false => (match Nat.ble w 381 with | true => (match Nat.ble w 380 with | true => 20907 | false => 20908) | false => (match Nat.ble w 382 with | true => 20909 | false => 20910)))))

def capW_blk12F (w : ℕ) : ℕ := (match Nat.ble w 399 with | true => (match Nat.ble w 391 with | true => (match Nat.ble w 387 with | true => (match Nat.ble w 385 with | true => (match Nat.ble w 384 with | true => 20959 | false => 20960) | false => (match Nat.ble w 386 with | true => 21009 | false => 21010)) | false => (match Nat.ble w 389 with | true => (match Nat.ble w 388 with | true => 21060 | false => 21109) | false => (match Nat.ble w 390 with | true => 21110 | false => 21157))) | false => (match Nat.ble w 395 with | true => (match Nat.ble w 393 with | true => (match Nat.ble w 392 with | true => 21158 | false => 21159) | false => (match Nat.ble w 394 with | true => 21160 | false => 21210)) | false => (match Nat.ble w 397 with | true => (match Nat.ble w 396 with | true => 21260 | false => 21309) | false => (match Nat.ble w 398 with | true => 21310 | false => 21360)))) | false => (match Nat.ble w 407 with | true => (match Nat.ble w 403 with | true => (match Nat.ble w 401 with | true => (match Nat.ble w 400 with | true => 21409 | false => 21410) | false => (match Nat.ble w 402 with | true => 23059 | false => 23060)) | false => (match Nat.ble w 405 with | true => (match Nat.ble w 404 with | true => 23108 | false => 23109) | false => (match Nat.ble w 406 with | true => 23110 | false => 23158))) | false => (match Nat.ble w 411 with | true => (match Nat.ble w 409 with | true => (match Nat.ble w 408 with | true => 23159 | false => 23160) | false => (match Nat.ble w 410 with | true => 23208 | false => 23209)) | false => (match Nat.ble w 413 with | true => (match Nat.ble w 412 with | true => 23210 | false => 24107) | false => (match Nat.ble w 414 with | true => 24108 | false => 24109)))))

def capW_blk13F (w : ℕ) : ℕ := (match Nat.ble w 431 with | true => (match Nat.ble w 423 with | true => (match Nat.ble w 419 with | true => (match Nat.ble w 417 with | true => (match Nat.ble w 416 with | true => 24110 | false => 24157) | false => (match Nat.ble w 418 with | true => 24158 | false => 24159)) | false => (match Nat.ble w 421 with | true => (match Nat.ble w 420 with | true => 24160 | false => 24208) | false => (match Nat.ble w 422 with | true => 24209 | false => 24210))) | false => (match Nat.ble w 427 with | true => (match Nat.ble w 425 with | true => (match Nat.ble w 424 with | true => 24258 | false => 24259) | false => (match Nat.ble w 426 with | true => 24260 | false => 24308)) | false => (match Nat.ble w 429 with | true => (match Nat.ble w 428 with | true => 24309 | false => 24310) | false => (match Nat.ble w 430 with | true => 24358 | false => 24359)))) | false => (match Nat.ble w 439 with | true => (match Nat.ble w 435 with | true => (match Nat.ble w 433 with | true => (match Nat.ble w 432 with | true => 24360 | false => 24407) | false => (match Nat.ble w 434 with | true => 24408 | false => 24409)) | false => (match Nat.ble w 437 with | true => (match Nat.ble w 436 with | true => 24410 | false => 24950) | false => (match Nat.ble w 438 with | true => 24956 | false => 24962))) | false => (match Nat.ble w 443 with | true => (match Nat.ble w 441 with | true => (match Nat.ble w 440 with | true => 24968 | false => 24974) | false => (match Nat.ble w 442 with | true => 24980 | false => 24986)) | false => (match Nat.ble w 445 with | true => (match Nat.ble w 444 with | true => 24992 | false => 24998) | false => (match Nat.ble w 446 with | true => 25004 | false => 25010)))))

def capW_blk14F (w : ℕ) : ℕ := (match Nat.ble w 463 with | true => (match Nat.ble w 455 with | true => (match Nat.ble w 451 with | true => (match Nat.ble w 449 with | true => (match Nat.ble w 448 with | true => 25016 | false => 25022) | false => (match Nat.ble w 450 with | true => 25028 | false => 25034)) | false => (match Nat.ble w 453 with | true => (match Nat.ble w 452 with | true => 25040 | false => 25046) | false => (match Nat.ble w 454 with | true => 25052 | false => 25058))) | false => (match Nat.ble w 459 with | true => (match Nat.ble w 457 with | true => (match Nat.ble w 456 with | true => 25064 | false => 25070) | false => (match Nat.ble w 458 with | true => 25076 | false => 25082)) | false => (match Nat.ble w 461 with | true => (match Nat.ble w 460 with | true => 25088 | false => 25094) | false => (match Nat.ble w 462 with | true => 25100 | false => 25106)))) | false => (match Nat.ble w 471 with | true => (match Nat.ble w 467 with | true => (match Nat.ble w 465 with | true => (match Nat.ble w 464 with | true => 25112 | false => 25118) | false => (match Nat.ble w 466 with | true => 25124 | false => 25130)) | false => (match Nat.ble w 469 with | true => (match Nat.ble w 468 with | true => 25136 | false => 25142) | false => (match Nat.ble w 470 with | true => 25148 | false => 25186))) | false => (match Nat.ble w 475 with | true => (match Nat.ble w 473 with | true => (match Nat.ble w 472 with | true => 25224 | false => 25262) | false => (match Nat.ble w 474 with | true => 25300 | false => 25380)) | false => (match Nat.ble w 477 with | true => (match Nat.ble w 476 with | true => 25460 | false => 25540) | false => (match Nat.ble w 478 with | true => 25620 | false => 25700)))))

def capW_blk15F (w : ℕ) : ℕ := (match Nat.ble w 495 with | true => (match Nat.ble w 487 with | true => (match Nat.ble w 483 with | true => (match Nat.ble w 481 with | true => (match Nat.ble w 480 with | true => 25780 | false => 25860) | false => (match Nat.ble w 482 with | true => 25940 | false => 26020)) | false => (match Nat.ble w 485 with | true => (match Nat.ble w 484 with | true => 26100 | false => 26180) | false => (match Nat.ble w 486 with | true => 26260 | false => 26340))) | false => (match Nat.ble w 491 with | true => (match Nat.ble w 489 with | true => (match Nat.ble w 488 with | true => 26420 | false => 26500) | false => (match Nat.ble w 490 with | true => 26580 | false => 26660)) | false => (match Nat.ble w 493 with | true => (match Nat.ble w 492 with | true => 26740 | false => 26820) | false => (match Nat.ble w 494 with | true => 26900 | false => 26940)))) | false => (match Nat.ble w 503 with | true => (match Nat.ble w 499 with | true => (match Nat.ble w 497 with | true => (match Nat.ble w 496 with | true => 26968 | false => 26996) | false => (match Nat.ble w 498 with | true => 27024 | false => 27052)) | false => (match Nat.ble w 501 with | true => (match Nat.ble w 500 with | true => 27080 | false => 27086) | false => (match Nat.ble w 502 with | true => 27092 | false => 27098))) | false => (match Nat.ble w 507 with | true => (match Nat.ble w 505 with | true => (match Nat.ble w 504 with | true => 27104 | false => 27110) | false => (match Nat.ble w 506 with | true => 27116 | false => 27122)) | false => (match Nat.ble w 509 with | true => (match Nat.ble w 508 with | true => 27128 | false => 27134) | false => (match Nat.ble w 510 with | true => 27140 | false => 27146)))))

def capW_blk16F (w : ℕ) : ℕ := (match Nat.ble w 527 with | true => (match Nat.ble w 519 with | true => (match Nat.ble w 515 with | true => (match Nat.ble w 513 with | true => (match Nat.ble w 512 with | true => 27152 | false => 27158) | false => (match Nat.ble w 514 with | true => 27164 | false => 27170)) | false => (match Nat.ble w 517 with | true => (match Nat.ble w 516 with | true => 27176 | false => 27182) | false => (match Nat.ble w 518 with | true => 27188 | false => 27194))) | false => (match Nat.ble w 523 with | true => (match Nat.ble w 521 with | true => (match Nat.ble w 520 with | true => 27200 | false => 27206) | false => (match Nat.ble w 522 with | true => 27212 | false => 27218)) | false => (match Nat.ble w 525 with | true => (match Nat.ble w 524 with | true => 27224 | false => 27230) | false => (match Nat.ble w 526 with | true => 27236 | false => 27242)))) | false => (match Nat.ble w 535 with | true => (match Nat.ble w 531 with | true => (match Nat.ble w 529 with | true => (match Nat.ble w 528 with | true => 27248 | false => 27254) | false => (match Nat.ble w 530 with | true => 27260 | false => 27266)) | false => (match Nat.ble w 533 with | true => (match Nat.ble w 532 with | true => 27272 | false => 27278) | false => (match Nat.ble w 534 with | true => 27284 | false => 27290))) | false => (match Nat.ble w 539 with | true => (match Nat.ble w 537 with | true => (match Nat.ble w 536 with | true => 27296 | false => 27302) | false => (match Nat.ble w 538 with | true => 27308 | false => 27314)) | false => (match Nat.ble w 541 with | true => (match Nat.ble w 540 with | true => 27320 | false => 27326) | false => (match Nat.ble w 542 with | true => 27332 | false => 27338)))))

def capW_blk17F (w : ℕ) : ℕ := (match Nat.ble w 551 with | true => (match Nat.ble w 547 with | true => (match Nat.ble w 545 with | true => (match Nat.ble w 544 with | true => 27344 | false => 27350) | false => (match Nat.ble w 546 with | true => 27356 | false => 27362)) | false => (match Nat.ble w 549 with | true => (match Nat.ble w 548 with | true => 27368 | false => 27374) | false => (match Nat.ble w 550 with | true => 27380 | false => 27386))) | false => (match Nat.ble w 555 with | true => (match Nat.ble w 553 with | true => (match Nat.ble w 552 with | true => 27392 | false => 27398) | false => (match Nat.ble w 554 with | true => 27404 | false => 27410)) | false => (match Nat.ble w 557 with | true => (match Nat.ble w 556 with | true => 27416 | false => 27422) | false => (match Nat.ble w 558 with | true => 27428 | false => 27434))))

def capW8000F (w : ℕ) : ℕ := (match Nat.ble w 559 with | true => (match Nat.ble w 287 with | true => (match Nat.ble w 159 with | true => (match Nat.ble w 95 with | true => (match Nat.ble w 63 with | true => (match Nat.ble w 31 with | true => capW_blk0F w | false => capW_blk1F w) | false => capW_blk2F w) | false => (match Nat.ble w 127 with | true => capW_blk3F w | false => capW_blk4F w)) | false => (match Nat.ble w 223 with | true => (match Nat.ble w 191 with | true => capW_blk5F w | false => capW_blk6F w) | false => (match Nat.ble w 255 with | true => capW_blk7F w | false => capW_blk8F w))) | false => (match Nat.ble w 447 with | true => (match Nat.ble w 383 with | true => (match Nat.ble w 351 with | true => (match Nat.ble w 319 with | true => capW_blk9F w | false => capW_blk10F w) | false => capW_blk11F w) | false => (match Nat.ble w 415 with | true => capW_blk12F w | false => capW_blk13F w)) | false => (match Nat.ble w 511 with | true => (match Nat.ble w 479 with | true => capW_blk14F w | false => capW_blk15F w) | false => (match Nat.ble w 543 with | true => capW_blk16F w | false => capW_blk17F w)))) | false => 27440)

structure Alpha14 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ

def Alpha14.ofList : List ℕ → Alpha14
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] =>
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Alpha14.get (a : Alpha14) : ℕ → ℕ
  | 0 => a.a0 | 1 => a.a1 | 2 => a.a2 | 3 => a.a3 | 4 => a.a4 | 5 => a.a5 | 6 => a.a6
  | 7 => a.a7 | 8 => a.a8 | 9 => a.a9 | 10 => a.a10 | 11 => a.a11 | 12 => a.a12 | _ => a.a13

def slopeCoeffsF : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 5, 9)   | 1 => (1, 10, 18) | 2 => (1, 20, 35) | 3 => (2, 5, 10)
  | 4 => (1, 3, 18)  | 5 => (1, 8, 5)   | 6 => (1, 5, 0)   | 7 => (1, 10, 0)
  | 8 => (1, 16, 0)  | 9 => (1, 25, 0)  | 10 => (1, 40, 0) | 11 => (1, 70, 0)
  | 12 => (1, 2, 0)  | _ => (1, 0, 0)

@[inline] def denomNatFast (u : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul u (Nat.add (Nat.mul u (Nat.add (Nat.mul 2 u) 21)) 66)) 72) 72

@[inline] def denomSubFast (v sub : ℕ) : ℕ :=
  bif Nat.ble sub v then denomNatFast (Nat.sub v sub) else 0

def cumulNatPureFast (d u : ℕ) : ℕ :=
  let v := nmin u (Nat.mul 3 d)
  bif Nat.ble v d then denomNatFast v else
  let neg := Nat.add (Nat.add (denomNatFast (Nat.sub v (Nat.add d 1))) (denomSubFast v (Nat.add d 2)))
                     (denomSubFast v (Nat.add d 3))
  let d2 := Nat.mul 2 d
  bif Nat.ble v (Nat.add d2 2) then Nat.sub (denomNatFast v) neg else
  let pos := Nat.add (Nat.add (denomNatFast v) (denomNatFast (Nat.sub v (Nat.add d2 3))))
                     (Nat.add (denomSubFast v (Nat.add d2 4)) (denomSubFast v (Nat.add d2 5)))
  Nat.sub pos neg

def cappedNatPureFast (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPureFast d u
  let cp1 := Nat.add cap 1
  let s := Nat.mul 3 cp1
  match Nat.ble cp1 d with
  | false => c1
  | true => bif Nat.ble s u then Nat.sub c1 (cumulNatPureFast (Nat.sub d cp1) (Nat.sub u s)) else c1

def exact4dO1Fast (b j t : ℕ) : ℕ :=
  let K := Nat.add (nmin (nmin t b) (Nat.div j 3)) 1
  let Km1 := Nat.sub K 1
  let d1 := Nat.div (Nat.mul K Km1) 2
  let d2 := Nat.div (Nat.mul (Nat.mul K Km1) (Nat.sub (Nat.mul 2 K) 1)) 6
  let d3 := Nat.mul d1 d1
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) K)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) K)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  let jpar := Nat.mod j 2
  let k0 := Nat.sub 1 jpar
  let cntOdd := Nat.div (Nat.add K jpar) 2
  let sumK := Nat.mul cntOdd (Nat.sub (Nat.add k0 cntOdd) 1)
  let oddCorr := Nat.add (Nat.mul (Nat.sub bb2 j) cntOdd) sumK
  Nat.div (Nat.sub (Nat.sub pos neg) oddCorr) 8

def exact4dO1NoOdd (b j t : ℕ) : ℕ :=
  let K := Nat.add (nmin (nmin t b) (Nat.div j 3)) 1
  let Km1 := Nat.sub K 1
  let d1 := Nat.div (Nat.mul K Km1) 2
  let d2 := Nat.div (Nat.mul (Nat.mul K Km1) (Nat.sub (Nat.mul 2 K) 1)) 6
  let d3 := Nat.mul d1 d1
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) K)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) K)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  Nat.div (Nat.sub pos neg) 8

def exact4dUltraFast (b j t : ℕ) : ℕ :=
  let K := nmin (nmin t b) (Nat.div j 3); let n := Nat.add K 1
  let d1_2 := Nat.mul n K; let d2_6 := Nat.mul d1_2 (Nat.add (Nat.mul 2 K) 1); let d3_4 := Nat.mul d1_2 d1_2
  let C := Nat.add j 2; let C2 := Nat.mul C C; let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos12 := Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 bb2) C2) n)
                                (Nat.mul (Nat.mul 6 (Nat.add C2 (Nat.mul (Nat.mul 6 j) C))) d1_2))
                       (Nat.add (Nat.mul (Nat.mul 18 bb2) d2_6) (Nat.mul 27 d3_4))
  let neg12 := Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 j) C2) n)
                                (Nat.mul (Nat.mul (Nat.mul 36 bb2) C) d1_2))
                       (Nat.add (Nat.mul (Nat.mul 2 (Nat.add (Nat.mul 9 j) (Nat.mul 6 C))) d2_6)
                                (Nat.mul (Nat.mul 12 n) (Nat.add (Nat.sub bb2 j) n)))
  Nat.div (Nat.sub pos12 neg12) 96

def polyJUltraFast (u T : ℕ) : ℕ :=
  let K := nmin T (Nat.div u 3); let n := Nat.add K 1; let up2 := Nat.add u 2
  let pos := Nat.add (Nat.mul (Nat.mul (Nat.mul 6 up2) up2) n) (Nat.mul 9 (Nat.mul (Nat.mul n K) (Nat.add (Nat.mul 2 K) 1)))
  let neg := Nat.add (Nat.mul (Nat.mul 18 up2) (Nat.mul n K)) (Nat.mul 6 n)
  Nat.div (Nat.sub pos neg) 24

def puNatUltraFast (u T : ℕ) : ℕ :=
  let K := nmin T (Nat.div u 3); let n := Nat.add K 1
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 (Nat.add u 2)) n) (Nat.add (Nat.mul (Nat.mul 3 n) K) (Nat.mul 2 n))) 4

@[inline] def cap24kFast (q : ℕ) : ℕ :=
  bif Nat.ble 28800 q then Nat.div (Nat.sub 1041100 (Nat.mul 26 q)) 25 else 13920

@[inline] def capLinShiftFast (q shift : ℕ) : ℕ :=
  nmax (nmin 13920 (Nat.div (Nat.sub (Nat.sub 211601797 (Nat.mul 5723 shift)) (Nat.mul 5723 q)) 3361)) (cap24kFast q)

def ambUb4Fast (rb rj rt shift : ℕ) : ℕ :=
  let Bb := nmin rb 32160; let Jj := nmin rj 13920; let Tt := nmin rt 4320
  match Nat.ble 28800 Bb with
  | false => match Nat.ble Jj Bb with
    | true => exact4dO1Fast Bb Jj Tt
    | false =>
      let base := cappedNatPureFast 0 Jj Tt
      match Nat.beq Bb 0 with
      | true => nmin base S4_24000
      | false =>
        let nblk := nmin Bb 4; let c1 := Nat.div Bb nblk; let t1 := Nat.mul c1 (cappedNatPureFast c1 Jj Tt)
        let tail := match nblk with
          | 1 => t1
          | 2 => Nat.add t1 (Nat.mul (Nat.sub Bb c1) (cappedNatPureFast Bb Jj Tt))
          | 3 => let c2 := Nat.div (Nat.mul Bb 2) 3
                 Nat.add (Nat.add t1 (Nat.mul (Nat.sub c2 c1) (cappedNatPureFast c2 Jj Tt)))
                         (Nat.mul (Nat.sub Bb c2) (cappedNatPureFast Bb Jj Tt))
          | _ => let c2 := Nat.div (Nat.mul Bb 2) 4; let c3 := Nat.div (Nat.mul Bb 3) 4
                 Nat.add (Nat.add t1 (Nat.mul (Nat.sub c2 c1) (cappedNatPureFast c2 Jj Tt)))
                         (Nat.add (Nat.mul (Nat.sub c3 c2) (cappedNatPureFast c3 Jj Tt))
                                  (Nat.mul (Nat.sub Bb c3) (cappedNatPureFast Bb Jj Tt)))
        nmin (Nat.add base tail) S4_24000
  | true =>
    let rem := Nat.sub Bb 28799
    let p1 := Nat.add 28799 (Nat.div rem 4)
    let p2 := Nat.add 28799 (Nat.div (Nat.mul rem 2) 4)
    let p3 := Nat.add 28799 (Nat.div (Nat.mul rem 3) 4)
    Nat.add (exact4dO1Fast 28799 Jj Tt)
      (Nat.add (Nat.add (Nat.mul (Nat.sub p1 28799) (cappedNatPureFast (capLinShiftFast 28800 shift) Jj Tt))
                        (Nat.mul (Nat.sub p2 p1) (cappedNatPureFast (capLinShiftFast (Nat.add p1 1) shift) Jj Tt)))
               (Nat.add (Nat.mul (Nat.sub p3 p2) (cappedNatPureFast (capLinShiftFast (Nat.add p2 1) shift) Jj Tt))
                        (Nat.mul (Nat.sub Bb p3) (cappedNatPureFast (capLinShiftFast (Nat.add p3 1) shift) Jj Tt))))

def ambUb1Fast (rb rj rt shift : ℕ) : ℕ :=
  let Bb := nmin rb 32160; let Jj := nmin rj 13920; let Tt := nmin rt 4320
  match Nat.ble 28800 Bb with
  | false => match Nat.ble Jj Bb with
    | true => exact4dO1NoOdd Bb Jj Tt
    | false => nmin (Nat.add (cappedNatPureFast 0 Jj Tt) (Nat.mul Bb (cappedNatPureFast Bb Jj Tt))) S4_24000
  | true =>
    Nat.add (exact4dO1NoOdd 28799 Jj Tt) (Nat.mul (Nat.sub Bb 28799) (cappedNatPureFast (capLinShiftFast 28800 shift) Jj Tt))

def ambLbFast (B J T : ℕ) : ℕ :=
  let Bb := nmin B 32160; let Jj := nmin J 13920; let Tt := nmin T 4320
  match Nat.ble Jj Bb with
  | false => exact4dUltraFast Bb Bb Tt
  | true =>
    let q2 := nmin Bb (nmax 28799 (Nat.div (Nat.sub 1041100 (Nat.mul 25 Jj)) 26))
    let base := exact4dUltraFast q2 Jj Tt
    match Nat.ble Bb q2 with
    | true => base
    | false =>
      let qm := Nat.div (Nat.add q2 Bb) 2
      Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (cap24kFast qm) Jj) Tt)))
              (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (cap24kFast Bb) Jj) Tt))

def ambLbShiftFast (B J T shift : ℕ) : ℕ :=
  let Bb := nmin (nmin B 32160) (Nat.sub 32160 shift); let Jj := nmin J 13920; let Tt := nmin T 4320
  match Nat.ble Jj Bb with
  | false => match Nat.ble 28800 (Nat.add Bb shift) with
    | false => exact4dUltraFast Bb Bb Tt
    | true =>
      let q2 := nmin Bb (Nat.sub 28799 shift); let base := exact4dUltraFast q2 q2 Tt
      match Nat.ble Bb q2 with
      | true => base
      | false =>
        let qm := Nat.div (Nat.add q2 Bb) 2
        Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add qm shift)) Jj) q2) Tt)))
                (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add Bb shift)) Jj) qm) Tt))
  | true =>
    let q2 := nmin Bb (Nat.sub (nmax 28799 (Nat.div (Nat.sub 1041100 (Nat.mul 25 Jj)) 26)) shift)
    let base := bif Nat.ble Jj q2 then exact4dUltraFast q2 Jj Tt else exact4dUltraFast q2 q2 Tt
    match Nat.ble Bb q2 with
    | true => base
    | false =>
      let qm := Nat.div (Nat.add q2 Bb) 2
      Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add qm shift)) Jj) q2) Tt)))
              (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add Bb shift)) Jj) qm) Tt))

def cutSlopesFast (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
  let B1 := Nat.sub B2b hb_hi; let J1 := Nat.sub B2j hj_hi; let T1 := Nat.sub B2t ht_hi
  let mb := bif Nat.ble b_cut B1 then polyJUltraFast (nmin (nmin (Nat.add B1 1) (cap24kFast B2b)) J1) T1 else 0
  let mj := match Nat.ble J0 13920 with
    | false => 0
    | true =>
      let qf := nmin 32160 (Nat.div (Nat.sub 1041100 (Nat.mul 25 J0)) 26)
      let q_lo := bif Nat.ble j_cut J1 then J0 else nmax J0 (Nat.add b_cut 1)
      match Nat.ble (Nat.add hb_lo q_lo) qf with
      | false => 0
      | true => match Nat.ble q_lo B1 with
        | false => 0
        | true => Nat.mul (Nat.add (Nat.sub (nmin B1 (Nat.sub qf hb_lo)) q_lo) 1) (puNatUltraFast (Nat.add J1 1) T1)
  let mt := match Nat.ble (Nat.mul 3 T0) J1 with
    | false => 0
    | true => match Nat.ble J1 13920 with
      | false => 0
      | true =>
        let qf := nmin 32160 (Nat.div (Nat.sub 1041100 (Nat.mul 25 J1)) 26)
        let q_lo := bif Nat.ble t_cut T1 then J1 else nmax J1 (Nat.add b_cut 1)
        match Nat.ble (Nat.add hb_lo q_lo) qf with
        | false => 0
        | true => match Nat.ble q_lo B1 with
          | false => 0
          | true =>
            let r := Nat.sub J1 (Nat.mul 3 T0); let h2 := Nat.div r 2
            Nat.mul (Nat.mul (Nat.add (Nat.sub (nmin B1 (Nat.sub qf hb_lo)) q_lo) 1) (Nat.add h2 1)) (Nat.sub (Nat.add r 1) h2)
  (mb, mj, mt)

@[inline] def tailCapUFast (MA_u B J T j : ℕ) : ℕ :=
  bif Nat.ble j (Nat.mul 2 J) then nmin (capW8000F (Nat.div (Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))) j)) MA_u else 0

def tailCapSumBlkFast (MA_u W_lo B J T n : ℕ) : ℕ :=
  match Nat.beq n 0 with
  | true => 0
  | false =>
    let W_h := Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)
    let jf := nmin n (bif Nat.beq W_lo 0 then 0 else Nat.div (Nat.mul 2 W_h) W_lo)
    let acc0 := Nat.mul jf MA_u
    let span := Nat.sub n jf
    match Nat.beq span 0 with
    | true => acc0
    | false =>
      let b1 := Nat.add jf (Nat.div span 8)
      let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 8)
      let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 8)
      let b4 := Nat.add jf (Nat.div (Nat.mul 4 span) 8)
      let b5 := Nat.add jf (Nat.div (Nat.mul 5 span) 8)
      let b6 := Nat.add jf (Nat.div (Nat.mul 6 span) 8)
      let b7 := Nat.add jf (Nat.div (Nat.mul 7 span) 8)
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc0
        (Nat.mul (Nat.sub b1 jf) (tailCapUFast MA_u B J T (Nat.add jf 1))))
        (Nat.mul (Nat.sub b2 b1) (tailCapUFast MA_u B J T (Nat.add b1 1))))
        (Nat.mul (Nat.sub b3 b2) (tailCapUFast MA_u B J T (Nat.add b2 1))))
        (Nat.mul (Nat.sub b4 b3) (tailCapUFast MA_u B J T (Nat.add b3 1))))
        (Nat.mul (Nat.sub b5 b4) (tailCapUFast MA_u B J T (Nat.add b4 1))))
        (Nat.mul (Nat.sub b6 b5) (tailCapUFast MA_u B J T (Nat.add b5 1))))
        (Nat.mul (Nat.sub b7 b6) (tailCapUFast MA_u B J T (Nat.add b6 1))))
        (Nat.mul (Nat.sub n b7) (tailCapUFast MA_u B J T (Nat.add b7 1)))

def greedyBlockStepFast (r a b cap4 rem lin : ℕ) : ℕ × ℕ :=
  match Nat.beq rem 0 with
  | true => (rem, lin)
  | false => match Nat.ble b a with
    | true => (rem, lin)
    | false => match Nat.beq cap4 0 with
      | true => (rem, lin)
      | false =>
        let len := Nat.sub b a; let use := nmin rem (Nat.mul len cap4)
        let q := Nat.div use cap4; let remStep := Nat.mod use cap4
        let fullSum := Nat.mul (Nat.mul cap4 q) (Nat.sub (Nat.mul 2 (Nat.sub r a)) q)
        let partSum := bif Nat.beq remStep 0 then 0 else Nat.mul remStep (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub r a) q) 1)) 1)
        (Nat.sub rem use, Nat.add (Nat.add lin fullSum) partSum)

def greedySqAndSlopeFast (MA_u W_lo B J T r s_hi : ℕ) : ℕ × ℕ :=
  let J2 := Nat.mul 2 J
  let L := bif Nat.ble J2 r then J2 else r
  let Wh2 := Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))
  let jf0 := bif Nat.beq W_lo 0 then 0 else Nat.div Wh2 W_lo
  let jf := bif Nat.ble L jf0 then L else jf0
  let tot := Nat.mul (Nat.mul (Nat.mul 4 r) r) MA_u
  bif Nat.ble s_hi (Nat.mul 4 jf) then
    let q := Nat.div s_hi 4; let rs := Nat.mod s_hi 4
    let lin1 := Nat.mul MA_u (Nat.add (Nat.mul (Nat.mul 4 q) (Nat.sub (Nat.mul 2 r) q))
      (bif Nat.beq rs 0 then 0 else Nat.mul rs (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub r q) 1)) 1)))
    let je0 := Nat.div (Nat.add s_hi 3) 4
    let je := bif Nat.ble 1 je0 then je0 else 1
    let r2p1 := Nat.add (Nat.mul 2 r) 1
    let sl := bif Nat.ble lin1 tot then (bif Nat.ble (Nat.mul 2 je) r2p1 then Nat.mul (Nat.sub r2p1 (Nat.mul 2 je)) MA_u else 0) else 0
    (Nat.sub tot lin1, sl)
  else
    let (rem1, lin1) := greedyBlockStepFast r 0 jf (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0
    let (j_end, final_rem, final_lin) :=
      match Nat.beq rem1 0 with
      | true => (nmin (Nat.div (Nat.add s_hi 3) 4) jf, 0, lin1)
      | false => match Nat.ble L jf with
        | true => (L, rem1, lin1)
        | false =>
          let span := Nat.sub L jf
          let b1 := Nat.add jf (Nat.div span 4); let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 4); let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 4)
          let c1 := Nat.mul 4 (bif Nat.ble (Nat.add jf 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add jf 1))) MA_u else 0)
          let (rem2, lin2) := greedyBlockStepFast r jf b1 c1 rem1 lin1
          bif Nat.beq rem2 0 then (b1, 0, lin2) else
            let c2 := Nat.mul 4 (bif Nat.ble (Nat.add b1 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b1 1))) MA_u else 0)
            let (rem3, lin3) := greedyBlockStepFast r b1 b2 c2 rem2 lin2
            bif Nat.beq rem3 0 then (b2, 0, lin3) else
              let c3 := Nat.mul 4 (bif Nat.ble (Nat.add b2 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b2 1))) MA_u else 0)
              let (rem4, lin4) := greedyBlockStepFast r b2 b3 c3 rem3 lin3
              bif Nat.beq rem4 0 then (b3, 0, lin4) else
                let c4 := Nat.mul 4 (bif Nat.ble (Nat.add b3 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b3 1))) MA_u else 0)
                let (rem5, lin5) := greedyBlockStepFast r b3 L c4 rem4 lin4
                (L, rem5, lin5)
    let sl := match Nat.ble 1 final_rem with
      | true => 0
      | false => match Nat.ble final_lin tot with
        | false => 0
        | true =>
          let je := nmax 1 j_end; let r2p1 := Nat.add (Nat.mul 2 r) 1
          bif Nat.ble (Nat.mul 2 je) r2p1 then Nat.mul (Nat.sub r2p1 (Nat.mul 2 je)) MA_u else 0
    (Nat.sub tot final_lin, sl)

def greedySqFastOnly (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let J2 := Nat.mul 2 J
  let L := bif Nat.ble J2 r then J2 else r
  let Wh2 := Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))
  let jf0 := bif Nat.beq W_lo 0 then 0 else Nat.div Wh2 W_lo
  let jf := bif Nat.ble L jf0 then L else jf0
  let tot := Nat.mul (Nat.mul (Nat.mul 4 r) r) MA_u
  bif Nat.ble s_hi (Nat.mul 4 jf) then
    let q := Nat.div s_hi 4; let rs := Nat.mod s_hi 4
    let lin1 := Nat.mul MA_u (Nat.add (Nat.mul (Nat.mul 4 q) (Nat.sub (Nat.mul 2 r) q))
      (bif Nat.beq rs 0 then 0 else Nat.mul rs (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub r q) 1)) 1)))
    Nat.sub tot lin1
  else
    let (rem1, lin1) := greedyBlockStepFast r 0 jf (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0
    bif Nat.beq rem1 0 || Nat.ble L jf then Nat.sub tot lin1
    else
      let span := Nat.sub L jf
      let b1 := Nat.add jf (Nat.div span 4); let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 4); let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 4)
      let c1 := Nat.mul 4 (bif Nat.ble (Nat.add jf 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add jf 1))) MA_u else 0)
      let (rem2, lin2) := greedyBlockStepFast r jf b1 c1 rem1 lin1
      bif Nat.beq rem2 0 then Nat.sub tot lin2 else
        let c2 := Nat.mul 4 (bif Nat.ble (Nat.add b1 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b1 1))) MA_u else 0)
        let (rem3, lin3) := greedyBlockStepFast r b1 b2 c2 rem2 lin2
        bif Nat.beq rem3 0 then Nat.sub tot lin3 else
          let c3 := Nat.mul 4 (bif Nat.ble (Nat.add b2 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b2 1))) MA_u else 0)
          let (rem4, lin4) := greedyBlockStepFast r b2 b3 c3 rem3 lin3
          bif Nat.beq rem4 0 then Nat.sub tot lin4 else
            let c4 := Nat.mul 4 (bif Nat.ble (Nat.add b3 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b3 1))) MA_u else 0)
            let (_, lin5) := greedyBlockStepFast r b3 L c4 rem4 lin4
            Nat.sub tot lin5

@[inline] def baLinWeightsFast (G : BAGram) (qb qj qt : ℕ) : ℕ × ℕ × ℕ :=
  let qbb := nmax qb qj; let qtt := nmin qt (Nat.div qj 3)
  let uq := Nat.sub qbb qj; let vq := Nat.sub qj (Nat.mul 3 qtt)
  let l0 := Nat.add (Nat.add (Nat.mul G.g00 uq) (Nat.mul G.g01 vq)) (Nat.mul G.g02 qtt)
  let l1 := Nat.add (Nat.add (Nat.mul G.g01 uq) (Nat.mul G.g11 vq)) (Nat.mul G.g12 qtt)
  let l2 := Nat.add (Nat.add (Nat.mul G.g02 uq) (Nat.mul G.g12 vq)) (Nat.mul G.g22 qtt)
  (l0, Nat.sub l1 l0, Nat.sub l2 (Nat.mul 3 l1))

@[inline] def evalBALinFast (p : ℕ × ℕ × ℕ) (B J T : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul p.1 (nmax B J)) (Nat.mul p.2.1 J)) (Nat.mul p.2.2 T)

@[inline] def chkEndOne (ak v0 v1 s0 s1 : ℕ) : Bool :=
  bif nlt (Nat.mul 40000 (Nat.mul ak v0)) s0 then nlt (Nat.mul 40000 (Nat.mul ak v1)) s1 else false

def slopesEndFastP (a : Alpha14) (B J T r0 b1 j1 t1 r1 : ℕ) : Bool :=
  let s0 := Nat.mul 1000000000 r0; let s1 := Nat.mul 1000000000 r1
  bif chkEndOne a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) (Nat.add (Nat.add b1 (Nat.mul 5 j1)) (Nat.mul 9 t1)) s0 s1 then true else
  bif chkEndOne a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) (Nat.add (Nat.add b1 (Nat.mul 10 j1)) (Nat.mul 18 t1)) s0 s1 then true else
  bif chkEndOne a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) (Nat.add (Nat.add b1 (Nat.mul 20 j1)) (Nat.mul 35 t1)) s0 s1 then true else
  bif chkEndOne a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) (Nat.add (Nat.add (Nat.mul 2 b1) (Nat.mul 5 j1)) (Nat.mul 10 t1)) s0 s1 then true else
  bif chkEndOne a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) (Nat.add (Nat.add b1 (Nat.mul 3 j1)) (Nat.mul 18 t1)) s0 s1 then true else
  bif chkEndOne a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) (Nat.add (Nat.add b1 (Nat.mul 8 j1)) (Nat.mul 5 t1)) s0 s1 then true else
  bif chkEndOne a.a6 (Nat.add B (Nat.mul 5 J)) (Nat.add b1 (Nat.mul 5 j1)) s0 s1 then true else
  bif chkEndOne a.a7 (Nat.add B (Nat.mul 10 J)) (Nat.add b1 (Nat.mul 10 j1)) s0 s1 then true else
  bif chkEndOne a.a8 (Nat.add B (Nat.mul 16 J)) (Nat.add b1 (Nat.mul 16 j1)) s0 s1 then true else
  bif chkEndOne a.a9 (Nat.add B (Nat.mul 25 J)) (Nat.add b1 (Nat.mul 25 j1)) s0 s1 then true else
  bif chkEndOne a.a10 (Nat.add B (Nat.mul 40 J)) (Nat.add b1 (Nat.mul 40 j1)) s0 s1 then true else
  bif chkEndOne a.a11 (Nat.add B (Nat.mul 70 J)) (Nat.add b1 (Nat.mul 70 j1)) s0 s1 then true else
  bif chkEndOne a.a12 (Nat.add B (Nat.mul 2 J)) (Nat.add b1 (Nat.mul 2 j1)) s0 s1 then true else
  chkEndOne a.a13 B b1 s0 s1

@[inline] def chkSlopeOne (ak v rhs : ℕ) : Bool :=
  Nat.ble rhs (Nat.mul 40000 (Nat.mul ak v))

def slopesChkFastP (a : Alpha14) (B J T rhs : ℕ) : Bool :=
  bif !(chkSlopeOne a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) rhs) then false else
  bif !(chkSlopeOne a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) rhs) then false else
  bif !(chkSlopeOne a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) rhs) then false else
  bif !(chkSlopeOne a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) rhs) then false else
  bif !(chkSlopeOne a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) rhs) then false else
  bif !(chkSlopeOne a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) rhs) then false else
  bif !(chkSlopeOne a.a6 (Nat.add B (Nat.mul 5 J)) rhs) then false else
  bif !(chkSlopeOne a.a7 (Nat.add B (Nat.mul 10 J)) rhs) then false else
  bif !(chkSlopeOne a.a8 (Nat.add B (Nat.mul 16 J)) rhs) then false else
  bif !(chkSlopeOne a.a9 (Nat.add B (Nat.mul 25 J)) rhs) then false else
  bif !(chkSlopeOne a.a10 (Nat.add B (Nat.mul 40 J)) rhs) then false else
  bif !(chkSlopeOne a.a11 (Nat.add B (Nat.mul 70 J)) rhs) then false else
  bif !(chkSlopeOne a.a12 (Nat.add B (Nat.mul 2 J)) rhs) then false else
  chkSlopeOne a.a13 B rhs

def slopesFailIdxP (a : Alpha14) (B J T rhs : ℕ) : ℕ :=
  bif !(chkSlopeOne a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) rhs) then 0 else
  bif !(chkSlopeOne a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) rhs) then 1 else
  bif !(chkSlopeOne a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) rhs) then 2 else
  bif !(chkSlopeOne a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) rhs) then 3 else
  bif !(chkSlopeOne a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) rhs) then 4 else
  bif !(chkSlopeOne a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) rhs) then 5 else
  bif !(chkSlopeOne a.a6 (Nat.add B (Nat.mul 5 J)) rhs) then 6 else
  bif !(chkSlopeOne a.a7 (Nat.add B (Nat.mul 10 J)) rhs) then 7 else
  bif !(chkSlopeOne a.a8 (Nat.add B (Nat.mul 16 J)) rhs) then 8 else
  bif !(chkSlopeOne a.a9 (Nat.add B (Nat.mul 25 J)) rhs) then 9 else
  bif !(chkSlopeOne a.a10 (Nat.add B (Nat.mul 40 J)) rhs) then 10 else
  bif !(chkSlopeOne a.a11 (Nat.add B (Nat.mul 70 J)) rhs) then 11 else
  bif !(chkSlopeOne a.a12 (Nat.add B (Nat.mul 2 J)) rhs) then 12 else
  bif !(chkSlopeOne a.a13 B rhs) then 13 else 14

def slopeCoeffsCanFit (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 5, 9) | 1 => (1, 10, 18) | 2 => (1, 20, 35) | 3 => (2, 5, 10)
  | 4 => (1, 3, 18) | 5 => (1, 8, 5) | 6 => (1, 5, 0) | 7 => (1, 10, 0)
  | 8 => (1, 16, 0) | 9 => (1, 25, 0) | 10 => (1, 40, 0) | 11 => (1, 70, 0)
  | 12 => (1, 2, 0) | _ => (1, 0, 0)

def canFitE0JumpP (b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T s_lo r_max step4E baStep : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | _, 0, _ => false
  | iter + 1, fuel + 1, e0 =>
    let rb := Nat.sub B (Nat.mul e0 b_lo); let rj := Nat.sub J (Nat.mul e0 j_lo); let rt := Nat.sub T (Nat.mul e0 t_lo)
    let sub := Nat.mul e0 step4E; let sE := Nat.mul 10000 s_lo
    bif Nat.ble sE sub then true else
    bif Nat.beq rj 0 then false else
    let rem4E := Nat.sub sE sub
    let ba40 := Nat.mul 40000 (evalBALinFast wG0 rb rj rt)
    let baRhs := Nat.mul rem4E MA1920
    bif nlt ba40 baRhs then
      let baD := Nat.mul 40000 baStep
      let rhsD := Nat.mul step4E MA1920
      bif Nat.ble rhsD baD then false
      else
        let skip := Nat.div (Nat.sub (Nat.sub baRhs ba40) 1) (Nat.sub rhsD baD)
        canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 a B J T s_lo r_max step4E baStep iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
    else
      let fk := slopesFailIdxP a rb rj rt (Nat.mul 1000000000 rem4E)
      bif nlt fk 14 then
        let sc := slopeCoeffsCanFit fk; let ak := a.get fk
        let a4 := Nat.mul 40000 ak
        let svStep := Nat.add (Nat.add (Nat.mul sc.1 b_lo) (Nat.mul sc.2.1 j_lo)) (Nat.mul sc.2.2 t_lo)
        let slD := Nat.mul a4 svStep
        let rhsD := Nat.mul 1000000000 step4E
        bif Nat.ble rhsD slD then false
        else
          let sv := Nat.add (Nat.add (Nat.mul sc.1 rb) (Nat.mul sc.2.1 rj)) (Nat.mul sc.2.2 rt)
          let slV := Nat.mul a4 sv
          let slRhs := Nat.mul 1000000000 rem4E
          let skip := Nat.div (Nat.sub (Nat.sub slRhs slV) 1) (Nat.sub rhsD slD)
          canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 a B J T s_lo r_max step4E baStep iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
      else
        bif Nat.ble (Nat.mul rem4E MA_u) (Nat.mul 40000 (tailCapSumBlkFast MA_u W_lo rb rj rt (nmin (Nat.mul 2 rj) (nmax 1 (Nat.sub r_max e0))))) then true
        else canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 a B J T s_lo r_max step4E baStep iter fuel (Nat.add e0 1)

def canFitFast24kP (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T s_lo r_max : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then true else
  bif Nat.beq J 0 then false else
    let MA1920 := Nat.mul 19200000000000000 MA_u
    let emax := nmin (Nat.div (Nat.add s_lo 3) 4) (nmin (Nat.div B b_lo) (nmin (Nat.div J j_lo) (Nat.div T t_lo)))
    let step4E := Nat.mul 4 (Nat.add 10000 ex_num)
    let baStep := Nat.add (Nat.add (Nat.mul wG0.1 (nmin b_lo j_lo)) (Nat.mul wG0.2.1 j_lo)) (Nat.mul wG0.2.2 t_lo)
    let sub1 := Nat.mul emax step4E; let rem0 := Nat.mul 10000 s_lo
    match nlt sub1 rem0 with
    | true =>
      let rem1 := Nat.sub rem0 sub1
      let b1 := Nat.sub B (Nat.mul emax b_lo); let j1 := Nat.sub J (Nat.mul emax j_lo); let t1 := Nat.sub T (Nat.mul emax t_lo)
      let baFail := match nlt (Nat.mul 40000 (evalBALinFast wG0 B J T)) (Nat.mul rem0 MA1920) with
        | true => nlt (Nat.mul 40000 (evalBALinFast wG0 b1 j1 t1)) (Nat.mul rem1 MA1920)
        | false => false
      bif baFail then false else
      bif slopesEndFastP a B J T rem0 b1 j1 t1 rem1 then false else
      match nlt (Nat.mul 4 (tailCapSumBlkFast MA_u W_lo B J T (nmin (Nat.mul 2 J) r_max))) (Nat.mul s_lo MA_u) with
      | true => false
      | false => canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 a B J T s_lo r_max step4E baStep (Nat.add emax 1) (Nat.add emax 1) 0
    | false =>
      match nlt (Nat.mul 4 (tailCapSumBlkFast MA_u W_lo B J T (nmin (Nat.mul 2 J) r_max))) (Nat.mul s_lo MA_u) with
      | true => false
      | false => canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 a B J T s_lo r_max step4E baStep (Nat.add emax 1) (Nat.add emax 1) 0

def canFitKill1 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T s_lo r_max k : ℕ) : Bool :=
  bif Nat.ble 15 k then !(canFitFast24kP b_lo j_lo t_lo W_lo MA_u ex_num wG0 a B J T s_lo r_max) else
  bif Nat.beq s_lo 0 then false else
  bif Nat.beq J 0 then true else
  let emax := nmin (Nat.div (Nat.add s_lo 3) 4) (nmin (Nat.div B b_lo) (nmin (Nat.div J j_lo) (Nat.div T t_lo)))
  let sub1 := Nat.mul (Nat.mul 4 emax) (Nat.add 10000 ex_num)
  let rem0 := Nat.mul 10000 s_lo
  bif Nat.ble rem0 sub1 then false else
  let rem1 := Nat.sub rem0 sub1
  let b1 := Nat.sub B (Nat.mul emax b_lo); let j1 := Nat.sub J (Nat.mul emax j_lo); let t1 := Nat.sub T (Nat.mul emax t_lo)
  match Nat.beq k 0 with
  | true =>
    let MA1920 := Nat.mul 19200000000000000 MA_u
    let v0 := Nat.mul 40000 (evalBALinFast wG0 B J T)
    bif !(nlt v0 (Nat.mul rem0 MA1920)) then false else
    let v1 := Nat.mul 40000 (evalBALinFast wG0 b1 j1 t1)
    nlt v1 (Nat.mul rem1 MA1920)
  | false =>
    let kk := Nat.sub k 1
    let ak := a.get kk; let sc := slopeCoeffsF kk
    let a4 := Nat.mul 40000 ak
    let v0 := Nat.mul a4 (Nat.add (Nat.add (Nat.mul sc.1 B) (Nat.mul sc.2.1 J)) (Nat.mul sc.2.2 T))
    bif !(nlt v0 (Nat.mul 1000000000 rem0)) then false else
    let v1 := Nat.mul a4 (Nat.add (Nat.add (Nat.mul sc.1 b1) (Nat.mul sc.2.1 j1)) (Nat.mul sc.2.2 t1))
    nlt v1 (Nat.mul 1000000000 rem1)

@[inline] def fTerm (num den li ai Di : ℕ) : ℕ :=
  bif Nat.beq Di 0 then 0 else Nat.mul (Nat.sub (Nat.mul num li) (Nat.mul den ai)) Di

@[inline] def farkas4Fast (ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ) (strict : Bool) : Bool :=
  bif Nat.beq Ln 0 then (bif strict then false else Nat.beq need 0) else
  match fk with
  | 0 =>
    bif Nat.beq lb 0 then false else bif Nat.beq ab 0 then false else
    let lhs := Nat.add (Nat.mul lb need) (Nat.add (fTerm ab lb lj aj Dj) (Nat.add (fTerm ab lb lt at_ Dt) (fTerm ab lb ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul ab Ln) else Nat.ble lhs (Nat.mul ab Ln)
  | 1 =>
    bif Nat.beq lj 0 then false else bif Nat.beq aj 0 then false else
    let lhs := Nat.add (Nat.mul lj need) (Nat.add (fTerm aj lj lb ab Db) (Nat.add (fTerm aj lj lt at_ Dt) (fTerm aj lj ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul aj Ln) else Nat.ble lhs (Nat.mul aj Ln)
  | 2 =>
    bif Nat.beq lt 0 then false else bif Nat.beq at_ 0 then false else
    let lhs := Nat.add (Nat.mul lt need) (Nat.add (fTerm at_ lt lb ab Db) (Nat.add (fTerm at_ lt lj aj Dj) (fTerm at_ lt ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul at_ Ln) else Nat.ble lhs (Nat.mul at_ Ln)
  | 3 =>
    bif Nat.beq ls 0 then false else bif Nat.beq as_ 0 then false else
    let lhs := Nat.add (Nat.mul ls need) (Nat.add (fTerm as_ ls lb ab Db) (Nat.add (fTerm as_ ls lj aj Dj) (fTerm as_ ls lt at_ Dt)))
    bif strict then nlt lhs (Nat.mul as_ Ln) else Nat.ble lhs (Nat.mul as_ Ln)
  | _ => false

structure FEntry where
  Cs : ℕ
  lb : ℕ
  lj : ℕ
  lt : ℕ

structure FarkasTab where
  e0 : FEntry
  e0b : FEntry
  e1 : FEntry
  e2 : FEntry
  e3 : FEntry
  e4 : FEntry
  e5 : FEntry
  e6 : FEntry
  e7 : FEntry
  e8 : FEntry
  e9 : FEntry
  e10 : FEntry
  e11 : FEntry
  e12 : FEntry
  e13 : FEntry
  e14 : FEntry
  ef1 : FEntry
  ef2 : FEntry
  ef3 : FEntry
  ef4 : FEntry
  ef5 : FEntry
  ef6 : FEntry

def mkFEntry (b_lo j_lo t_lo ex_num ak cb cj ct : ℕ) : FEntry :=
  let E4a := Nat.mul (Nat.mul 4 (Nat.add 10000 ex_num)) ak
  let sk_g := Nat.add (Nat.add (Nat.mul cb b_lo) (Nat.mul cj j_lo)) (Nat.mul ct t_lo)
  let Cs := nmin (Nat.mul 1000000000 (Nat.add 10000 ex_num)) (Nat.mul (Nat.mul 10000 ak) sk_g)
  ⟨Cs, Nat.mul E4a cb, Nat.mul E4a cj, Nat.mul E4a ct⟩

def mkFFold (b_lo j_lo t_lo ex_num ak cb cj ct : ℕ) : FEntry :=
  let E4a := Nat.mul (Nat.mul 4 (Nat.add 10000 ex_num)) ak
  let sk_g := Nat.add (Nat.add (Nat.mul cb b_lo) (Nat.mul cj j_lo)) (Nat.mul ct t_lo)
  let Cs := nmin (Nat.mul 1000000000 (Nat.add 10000 ex_num)) (Nat.mul (Nat.mul 10000 ak) sk_g)
  let nu := Nat.div ct 3; let sj' := Nat.add cj nu; let st' := Nat.sub ct (Nat.mul 3 nu)
  ⟨Cs, Nat.mul E4a cb, Nat.mul E4a sj', Nat.mul E4a st'⟩

def mkFarkasTab (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) : FarkasTab :=
  let E4 := Nat.mul 4 (Nat.add 10000 ex_num)
  let MA1920 := Nat.mul 19200000000000000 MA_u
  let wg0_g := Nat.add (Nat.add (Nat.mul wG0.1 (nmin b_lo j_lo)) (Nat.mul wG0.2.1 j_lo)) (Nat.mul wG0.2.2 t_lo)
  let Cs0 := nmin (Nat.mul (Nat.add 10000 ex_num) MA1920) (Nat.mul 10000 wg0_g)
  let e0 : FEntry := ⟨Cs0, Nat.mul E4 wG0.1, Nat.mul E4 wG0.2.1, Nat.mul E4 wG0.2.2⟩
  let e0b : FEntry := ⟨Cs0, 0, Nat.mul E4 (Nat.add wG0.1 wG0.2.1), Nat.mul E4 wG0.2.2⟩
  ⟨e0, e0b,
   mkFEntry b_lo j_lo t_lo ex_num a.a0 1 5 9,
   mkFEntry b_lo j_lo t_lo ex_num a.a1 1 10 18,
   mkFEntry b_lo j_lo t_lo ex_num a.a2 1 20 35,
   mkFEntry b_lo j_lo t_lo ex_num a.a3 2 5 10,
   mkFEntry b_lo j_lo t_lo ex_num a.a4 1 3 18,
   mkFEntry b_lo j_lo t_lo ex_num a.a5 1 8 5,
   mkFEntry b_lo j_lo t_lo ex_num a.a6 1 5 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a7 1 10 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a8 1 16 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a9 1 25 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a10 1 40 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a11 1 70 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a12 1 2 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a13 1 0 0,
   mkFFold b_lo j_lo t_lo ex_num a.a0 1 5 9,
   mkFFold b_lo j_lo t_lo ex_num a.a1 1 10 18,
   mkFFold b_lo j_lo t_lo ex_num a.a2 1 20 35,
   mkFFold b_lo j_lo t_lo ex_num a.a3 2 5 10,
   mkFFold b_lo j_lo t_lo ex_num a.a4 1 3 18,
   mkFFold b_lo j_lo t_lo ex_num a.a5 1 8 5⟩

def FarkasTab.get (ft : FarkasTab) (i : ℕ) : FEntry :=
  bif Nat.ble i 10 then
    bif Nat.ble i 5 then
      bif Nat.ble i 2 then (bif Nat.beq i 0 then ft.e0 else bif Nat.beq i 1 then ft.e1 else ft.e2)
      else (bif Nat.beq i 3 then ft.e3 else bif Nat.beq i 4 then ft.e4 else ft.e5)
    else
      bif Nat.ble i 7 then (bif Nat.beq i 6 then ft.e6 else ft.e7)
      else (bif Nat.beq i 8 then ft.e8 else bif Nat.beq i 9 then ft.e9 else ft.e10)
  else
    bif Nat.ble i 15 then
      bif Nat.ble i 12 then (bif Nat.beq i 11 then ft.e11 else ft.e12)
      else (bif Nat.beq i 13 then ft.e13 else bif Nat.beq i 14 then ft.e14 else ft.ef1)
    else
      bif Nat.ble i 18 then (bif Nat.beq i 16 then ft.ef2 else bif Nat.beq i 17 then ft.ef3 else ft.ef4)
      else (bif Nat.beq i 19 then ft.ef5 else ft.ef6)

def farkas3NonStrict (ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ) : Bool :=
  match fk with
  | 0 =>
    bif Nat.beq lb 0 then false else bif Nat.beq ab 0 then false else
    let lhs := Nat.add (Nat.mul lb need) (Nat.add (fTerm ab lb lj aj Dj) (fTerm ab lb lt at_ Dt))
    Nat.ble lhs (Nat.mul ab Ln)
  | 1 =>
    bif Nat.beq lj 0 then false else bif Nat.beq aj 0 then false else
    let lhs := Nat.add (Nat.mul lj need) (Nat.add (fTerm aj lj lb ab Db) (fTerm aj lj lt at_ Dt))
    Nat.ble lhs (Nat.mul aj Ln)
  | 2 =>
    bif Nat.beq lt 0 then false else bif Nat.beq at_ 0 then false else
    let lhs := Nat.add (Nat.mul lt need) (Nat.add (fTerm at_ lt lb ab Db) (fTerm at_ lt lj aj Dj))
    Nat.ble lhs (Nat.mul at_ Ln)
  | _ => false

def verifyFarkas3D (ft : FarkasTab) (s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ need lb_id fk : ℕ) : Bool :=
  let Db := Nat.sub hb_hi hb_lo; let Dj := Nat.sub hj_hi hj_lo; let Dt := Nat.sub ht_hi ht_lo
  match Nat.beq lb_id 0 with
  | true =>
    let e := ft.e0
    let LA := Nat.sub (Nat.mul s_lo e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    bif !(farkas3NonStrict ab aj at_ e.lb e.lj e.lt LA need Db Dj Dt fk) then false else
    bif !(nlt hb_lo hj_hi) then true else
    let eb := ft.e0b
    let LB := Nat.sub (Nat.mul s_lo eb.Cs) (Nat.add (Nat.mul eb.lj hj_lo) (Nat.mul eb.lt ht_lo))
    farkas3NonStrict ab aj at_ 0 eb.lj eb.lt LB need Db Dj Dt fk
  | false =>
    bif Nat.ble 21 lb_id then false else
    let e := ft.get lb_id
    let LK := Nat.sub (Nat.mul s_lo e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    farkas3NonStrict ab aj at_ e.lb e.lj e.lt LK need Db Dj Dt fk

def verifyFarkasPre (ft : FarkasTab)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ) (strict : Bool) : Bool :=
  let Db := Nat.sub hb_hi hb_lo; let Dj := Nat.sub hj_hi hj_lo; let Dt := Nat.sub ht_hi ht_lo
  let asPos := Nat.ble 1 as_
  let Ds := bif asPos then Nat.sub s_hi s_lo else 0
  let s_ref := bif asPos then s_hi else s_lo
  match Nat.beq lb_id 0 with
  | true =>
    let e := ft.e0
    let ls := bif asPos then e.Cs else 0
    let LA := Nat.sub (Nat.mul s_ref e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    bif !(farkas4Fast ab aj at_ as_ e.lb e.lj e.lt ls LA need Db Dj Dt Ds fk strict) then false else
    bif !(nlt hb_lo hj_hi) then true else
    let eb := ft.e0b
    let LB := Nat.sub (Nat.mul s_ref eb.Cs) (Nat.add (Nat.mul eb.lj hj_lo) (Nat.mul eb.lt ht_lo))
    farkas4Fast ab aj at_ as_ 0 eb.lj eb.lt ls LB need Db Dj Dt Ds fk strict
  | false =>
    bif Nat.ble 21 lb_id then false else
    let e := ft.get lb_id
    let ls := bif asPos then e.Cs else 0
    let LK := Nat.sub (Nat.mul s_ref e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    farkas4Fast ab aj at_ as_ e.lb e.lj e.lt ls LK need Db Dj Dt Ds fk strict

def computeWf1Fast (W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m : ℕ) : ℕ :=
  let Wh_hi := Nat.add (Nat.add hb_hi (Nat.mul 5 hj_hi)) (Nat.mul 9 ht_hi)
  match Nat.beq m 255 with
  | true => Nat.sub W_r_need Wh_hi
  | false => bif !(nlt m r) then 0 else
    let mp1 := Nat.add m 1
    let wt1 := Nat.div (Nat.add (Nat.add (Nat.mul s_hi MA_u) (Nat.mul 4 m)) 3) (Nat.mul 4 mp1)
    let wt2 := bif nlt (Nat.mul 2 hj_hi) mp1 then 0 else capW8000F (Nat.div (Nat.mul 2 Wh_hi) mp1)
    let wt := nmin wt1 wt2
    bif !(nlt wt MA_u) then 0 else
      let cw := capInv8000 (Nat.sub MA_u wt); let rtm := Nat.sub r m
      bif Nat.beq rtm 1 then cw else Nat.div (Nat.add (Nat.mul rtm cw) 1) 2

@[inline] def getRcFast (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) : ℕ :=
  match Nat.beq s_lo 0 with
  | true => bif Nat.beq hj_lo 0 then card2 else ambUb4Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo
  | false => ambUb4Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo

@[inline] def getRcFast1 (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) : ℕ :=
  match Nat.beq s_lo 0 with
  | true => bif Nat.beq hj_lo 0 then card2 else ambUb1Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo
  | false => ambUb1Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo

def checkTag39Direct (W_lo MA_u : ℕ) (G : BAGram) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then false else
  bif Nat.ble s_hi s_lo then false else
  bif nlt B2b hb_hi then false else
  bif nlt B2j hj_hi then false else
  bif nlt B2t ht_hi then false else
  bif nlt hb_hi hb_lo then false else
  bif nlt hj_hi hj_lo then false else
  bif nlt ht_hi ht_lo then false else
    let B0 := Nat.sub B2b hb_lo; let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
    let B1 := Nat.sub B2b hb_hi; let J1 := Nat.sub B2j hj_hi
    bif nlt B0 b_cut then false else
    bif nlt J0 j_cut then false else
    bif nlt T0 t_cut then false else
    bif nlt j_cut (Nat.mul 3 t_cut) then false else
    bif nlt B1 J0 then false else
    bif nlt J1 (Nat.mul 3 T0) then false else
      let (sq_hi, sq_sl) := greedySqAndSlopeFast MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let lim_hi := Nat.mul 4800000000000000 sq_hi
      let c_s_bez := Nat.mul 4800000000000000 sq_sl
      let p := baLinWeightsFast G b_cut j_cut t_cut
      let ba0 := evalBALinFast p B0 J0 T0
      let ok2 := bif nlt ba0 lim_hi then true else
        bif Nat.beq lb2 31 then false else
        verifyFarkasPre ft s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          p.1 p.2.1 p.2.2 c_s_bez (Nat.sub ba0 lim_hi) lb2 fk2 true
      bif !(ok2) then false else
      let lb_x := ambLbShiftFast b_cut j_cut t_cut hb_lo
      let dm1 := Nat.sub dim2 1
      let c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
      bif Nat.ble c1 (Nat.add lb_x dm1) then true else
      bif Nat.beq lb1 31 then
        Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) (Nat.add lb_x dm1)
      else
        let sl := cutSlopesFast B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
        bif verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c1 lb_x) dm1) lb1 fk1 then true
        else
          let c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
          bif Nat.ble c4 (Nat.add lb_x dm1) then true else
          verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c4 lb_x) dm1) lb1 fk1

def checkTag35Direct (MA_u : ℕ) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m_wf1 : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then false else
  bif Nat.ble s_hi s_lo then false else
  bif nlt B2b hb_hi then false else
  bif nlt B2j hj_hi then false else
  bif nlt B2t ht_hi then false else
  bif nlt hb_hi hb_lo then false else
  bif nlt hj_hi hj_lo then false else
  bif nlt ht_hi ht_lo then false else
  bif Nat.ble 256 m_wf1 then false else
    let B0 := Nat.sub B2b hb_lo; let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
    bif nlt B0 b_cut then false else
    bif nlt J0 j_cut then false else
    bif nlt T0 t_cut then false else
    bif nlt j_cut (Nat.mul 3 t_cut) then false else
    let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
    bif !(nlt (Nat.add (Nat.add b_cut (Nat.mul 5 j_cut)) (Nat.mul 9 t_cut)) wf1) then false else
    let lb_x := ambLbShiftFast b_cut j_cut t_cut hb_lo; let dm1 := Nat.sub dim2 1
    let c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif Nat.ble c1 (Nat.add lb_x dm1) then true else
    bif Nat.beq lb1 31 then
      Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) (Nat.add lb_x dm1)
    else
      let sl := cutSlopesFast B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
      bif verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
        sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c1 lb_x) dm1) lb1 fk1 then true
      else
        let c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
        bif Nat.ble c4 (Nat.add lb_x dm1) then true else
        verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c4 lb_x) dm1) lb1 fk1

def checkTag30Direct (W_lo MA_u : ℕ) (G : BAGram) (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  let sq4M := match Nat.beq s_lo 0 with
    | true => match Nat.beq hj_lo 0 with
      | true => let d := Nat.sub (Nat.mul 4 r) s_hi; Nat.div (Nat.mul (Nat.mul d d) MA_u) 4
      | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
    | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  nlt (evalBALinFast (baLinWeightsFast G rb rj rt) bs js ts) (Nat.mul 4800000000000000 sq4M)

def checkTag34Direct (W_lo MA_u : ℕ) (G : BAGram) (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi idx : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let sq4M := match Nat.beq s_lo 0 with
    | true => match Nat.beq hj_lo 0 with
      | true => let d := Nat.sub (Nat.mul 4 r) s_hi; Nat.div (Nat.mul (Nat.mul d d) MA_u) 4
      | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
    | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  let limBez := Nat.mul 4800000000000000 sq4M
  let wB2 := baLinWeightsFast G rb rj rt
  let ti := Nat.div idx 13; let ji := Nat.mod idx 13
  let ts := Nat.div (Nat.mul rt ti) 10; let jmin := Nat.mul 3 ts
  let js := Nat.add jmin (Nat.div (Nat.mul (Nat.sub rj jmin) ji) 12)
  let jtCost := Nat.add (Nat.mul wB2.2.1 js) (Nat.mul wB2.2.2 ts)
  let bs := bif !(nlt jtCost limBez) then 0 else
    bif Nat.ble 1 wB2.1 then nmin rb (Nat.div (Nat.sub (Nat.sub limBez jtCost) 1) wB2.1) else rb
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  nlt (evalBALinFast wB2 bs js ts) limBez

def checkTag32Direct (MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m : ℕ) : Bool :=
  bif Nat.ble 256 m then false else
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  nlt (Nat.add (Nat.add bs (Nat.mul 5 js)) (Nat.mul 9 ts)) (computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m)

def checkTag31Direct (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo bs js ts : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  let rem_s := bif Nat.ble (Nat.mul 4 r) s_hi then 0 else Nat.sub (Nat.mul 4 r) s_hi
  bif Nat.beq rem_s 0 then false else
  !(canFitFast24kP b_lo j_lo t_lo W_lo MA_u ex_num wG0 a bs js ts rem_s r)

def lb4F : ℕ → ℕ | 0 => 5 | 1 => 1 | 2 => 0 | _ => 31

def fk4F : ℕ → ℕ × ℕ | 0 => (2, 2) | 1 => (0, 2) | 2 => (1, 2) | _ => (2, 3)

def linTrimJ1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_hi hj_lo ht_hi s_lo k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    bif !(Nat.ble 1 wG0.2.1) then hj_lo else
    let rhs := Nat.mul s_lo (Nat.mul 19200000000000000 MA_u)
    let bv := Nat.mul 4 (Nat.add (Nat.mul wG0.1 hb_hi) (Nat.mul wG0.2.2 ht_hi))
    bif nlt bv rhs then nmax hj_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul 4 wG0.2.1)) 1) else hj_lo
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk; let a4 := Nat.mul 4 (a.get kk)
    bif !(Nat.ble 1 sc.2.1) then hj_lo else bif !(Nat.ble 1 a4) then hj_lo else
    let rhs := Nat.mul 1000000000 s_lo
    let bv := Nat.mul a4 (Nat.add (Nat.mul sc.1 hb_hi) (Nat.mul sc.2.2 ht_hi))
    bif nlt bv rhs then nmax hj_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul a4 sc.2.1)) 1) else hj_lo

def linTrimB1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_lo hj_hi ht_hi s_lo k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    bif !(Nat.ble 1 wG0.1) then hb_lo else
    let rhs := Nat.mul s_lo (Nat.mul 19200000000000000 MA_u)
    let bv := Nat.mul 4 (Nat.add (Nat.mul wG0.2.1 hj_hi) (Nat.mul wG0.2.2 ht_hi))
    bif nlt bv rhs then nmax hb_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul 4 wG0.1)) 1) else hb_lo
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk; let a4 := Nat.mul 4 (a.get kk)
    bif !(Nat.ble 1 sc.1) then hb_lo else bif !(Nat.ble 1 a4) then hb_lo else
    let rhs := Nat.mul 1000000000 s_lo
    let bv := Nat.mul a4 (Nat.add (Nat.mul sc.2.1 hj_hi) (Nat.mul sc.2.2 ht_hi))
    bif nlt bv rhs then nmax hb_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul a4 sc.1)) 1) else hb_lo

def linTrimS1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_hi hj_hi ht_hi s_hi k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    nmin s_hi (Nat.add (Nat.div (Nat.mul 4 (Nat.add (Nat.add (Nat.mul wG0.1 hb_hi) (Nat.mul wG0.2.1 hj_hi)) (Nat.mul wG0.2.2 ht_hi))) (Nat.mul 19200000000000000 MA_u)) 1)
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk
    nmin s_hi (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (a.get kk)) (Nat.add (Nat.add (Nat.mul sc.1 hb_hi) (Nat.mul sc.2.1 hj_hi)) (Nat.mul sc.2.2 ht_hi))) 1000000000) 1)

def readOffBC8 (span : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b0 :: rest =>
    bif Nat.ble span 32 then some (b0, rest)
    else bif nlt b0 32 then some (Nat.div (Nat.mul span b0) 32, rest)
    else bif nlt b0 127 then
      match rest with
      | [] => none
      | b1 :: r2 => some (Nat.add (Nat.mul (Nat.sub b0 32) 128) b1, r2)
    else
      match rest with
      | b1 :: b2 :: b3 :: r4 => some (Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3, r4)
      | _ => none

def bc8LeafExt (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  match rest with
  | [] => none
  | sub :: rest' =>
    bif Nat.beq sub 0 then
      match rest' with
      | i1 :: i2 :: r2 =>
        let idx := Nat.add (Nat.mul i1 128) i2
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        let ti := Nat.div idx 13; let ji := Nat.mod idx 13; let ts := Nat.div (Nat.mul rt ti) 10
        bif nlt rj (Nat.mul 3 ts) then none else
        let js := Nat.add (Nat.mul 3 ts) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 ts)) ji) 12)
        let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi 255
        let bs := bif Nat.ble wf1 (Nat.add (Nat.mul 5 js) (Nat.mul 9 ts)) then Nat.add rb 1 else nmin rb (Nat.sub (Nat.sub (Nat.sub wf1 1) (Nat.mul 5 js)) (Nat.mul 9 ts))
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts 255 then some r2 else none
      | _ => none
    else bif Nat.beq sub 1 then
      match rest' with
      | s1 :: s2 :: r2 =>
        let shi := Nat.add (Nat.mul s1 128) s2
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.div (Nat.mul rb shi) 256) (Nat.div (Nat.mul rj shi) 256) (Nat.div (Nat.mul rt shi) 256) 255 then some r2 else none
      | _ => none
    else bif Nat.beq sub 2 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: m1 :: m2 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3; let m := Nat.add (Nat.mul m1 128) m2
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m then some r2 else none
      | _ => none
    else bif Nat.beq sub 3 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        bif checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts then some r2 else none
      | _ => none
    else bif Nat.beq sub 4 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        bif checkTag31Direct b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo bs js ts then some r2 else none
      | _ => none
    else bif Nat.beq sub 5 then
      match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [13] with
      | some [] => some rest'
      | _ => none
    else bif Nat.beq sub 6 then
      match rest' with
      | k :: r2 =>
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [Nat.add 14 k] with
        | some [] => some r2
        | _ => none
      | _ => none
    else bif Nat.beq sub 7 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: l1f1 :: l2f2 :: r2 =>
        let t_cut := Nat.add (Nat.mul t1 128) t2; let j_cut := Nat.add (Nat.mul j1 128) j2
        let b_cut := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        let lb1 := Nat.div l1f1 4; let fk1 := Nat.mod l1f1 4
        let lb2 := Nat.div l2f2 4; let fk2 := Nat.mod l2f2 4
        bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
      | _ => none
    else bif Nat.beq sub 8 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: l1f1 :: m1 :: m2 :: r2 =>
        let t_cut := Nat.add (Nat.mul t1 128) t2; let j_cut := Nat.add (Nat.mul j1 128) j2
        let b_cut := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        let lb1 := Nat.div l1f1 4; let fk1 := Nat.mod l1f1 4; let m := Nat.add (Nat.mul m1 128) m2
        bif checkTag35Direct MA_u ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m then some r2 else none
      | _ => none
    else none

def bc8LeafHigh (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 80 then
    bif !(Nat.ble 1 s_lo) then none else
    bif canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi s_lo r (Nat.sub op 64) then some rest else none
  else bif nlt op 112 then
    bif checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (t34Top32 (Nat.sub op 80)) then some rest else none
  else bif Nat.ble op 118 then
    bif Nat.beq op 112 then
      match rest with
      | b1 :: b2 :: r2 =>
        bif checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.add (Nat.mul b1 128) b2) then some r2 else none
      | _ => none
    else bif Nat.ble op 114 then
      match rest with
      | b1 :: r2 =>
        let shi := Nat.add (Nat.mul (Nat.sub op 113) 128) b1
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        bif checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.div (Nat.mul rb shi) 256) (Nat.div (Nat.mul rj shi) 256) (Nat.div (Nat.mul rt shi) 256) then some r2 else none
      | _ => none
    else
      match rest with
      | b1 :: b2 :: r2 =>
        let (fk1, fk2) := fk4F (Nat.sub op 115)
        let pi := Nat.div b1 8
        let q5 := Nat.add (Nat.mul (Nat.mod b1 8) 4) (Nat.div b2 16)
        let lb1 := lb4F (Nat.mod (Nat.div b2 4) 4)
        let lb2 := lb4F (Nat.mod b2 4)
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        let (pt, pj) := p16Pair pi
        let t_cut := Nat.div (Nat.mul rt pt) 10
        let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
        let b_cut := Nat.div (Nat.mul rb (Nat.mul q5 8)) 256
        bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
      | _ => none
  else bif Nat.beq op 119 then
    match rest with
    | b1 :: b2 :: r2 =>
      let pi := Nat.div b1 4; let (fk1, fk2) := fk4F (Nat.mod b1 4)
      let lb1 := lb4F (Nat.div b2 4); let lb2 := lb4F (Nat.mod b2 4)
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut rb lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 120 then
    match rest with
    | b1 :: b2 :: lb1 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let q5 := Nat.div b2 4; let fk2 := Nat.mod b2 4
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let b_cut := Nat.div (Nat.mul rb (Nat.mul q5 8)) 256
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 124 then
    match rest with
    | b1 :: bv1 :: bv2 :: l1f2 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let bv := Nat.add (Nat.mul bv1 128) bv2
      let lb1 := Nat.div l1f2 4; let fk2 := Nat.mod l1f2 4
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let b_cut := Nat.div (Nat.mul rb bv) 256
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 125 then
    match rest with
    | b1 :: bv1 :: bv2 :: bv3 :: l1f2 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4
      let b_cut := Nat.add (Nat.add (Nat.mul bv1 16384) (Nat.mul bv2 128)) bv3
      let lb1 := Nat.div l1f2 4; let fk2 := Nat.mod l1f2 4
      let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 126 then
    match rest with
    | b1 :: lb1 :: m1 :: m2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let m := Nat.add (Nat.mul m1 128) m2
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m
      let b_cut := bif Nat.ble wf1 (Nat.add (Nat.mul 5 j_cut) (Nat.mul 9 t_cut)) then Nat.add rb 1 else nmin rb (Nat.sub (Nat.sub (Nat.sub wf1 1) (Nat.mul 5 j_cut)) (Nat.mul 9 t_cut))
      bif checkTag35Direct MA_u ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m then some r2 else none
    | _ => none
  else bif Nat.beq op 127 then
    bc8LeafExt b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest
  else none

abbrev BC8RecFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)

def checkBC8_sp (recCall : BC8RecFn) (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif Nat.beq op 121 then
    match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
    | none => none
    | some (off, r1) =>
      let bm := Nat.add hb_lo off
      bif !(nlt bm hb_hi) then none else
      match recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1 with
      | none => none
      | some r2 => recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2
  else bif Nat.beq op 122 then
    match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
    | none => none
    | some (off, r1) =>
      let jm := Nat.add hj_lo off
      bif !(nlt jm hj_hi) then none else
      match recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1 with
      | none => none
      | some r2 => recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r2
  else
    match readOffBC8 (Nat.sub ht_hi ht_lo) rest with
    | none => none
    | some (off, r1) =>
      let tm := Nat.add ht_lo off
      bif !(nlt tm ht_hi) then none else
      match recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1 with
      | none => none
      | some r2 => recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi (Nat.add tm 1) ht_hi r2

def checkBC8_trim (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r : ℕ) (recCall : BC8RecFn) (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 32 then
    let k := Nat.sub op 16
    let jmin := linTrimJ1 wG0 a MA_u hb_hi hj_lo ht_hi s_lo k
    bif !(Nat.ble 1 s_lo) then none else bif !(nlt hj_lo jmin) then none else bif !(Nat.ble jmin hj_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi (Nat.sub jmin 1) ht_hi s_lo r k) then none else
    recCall s_lo s_hi hb_lo hb_hi jmin hj_hi ht_lo ht_hi rest
  else bif nlt op 48 then
    let k := Nat.sub op 32
    let sm := linTrimS1 wG0 a MA_u hb_hi hj_hi ht_hi s_hi k
    bif !(nlt s_lo sm) then none else bif !(nlt sm s_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi sm r k) then none else
    recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest
  else
    let k := Nat.sub op 48
    let bmin := linTrimB1 wG0 a MA_u hb_lo hj_hi ht_hi s_lo k
    bif !(Nat.ble 1 s_lo) then none else bif !(nlt hb_lo bmin) then none else bif !(Nat.ble bmin hb_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a (Nat.sub bmin 1) hj_hi ht_hi s_lo r k) then none else
    recCall s_lo s_hi bmin hb_hi hj_lo hj_hi ht_lo ht_hi rest

def checkBC8_lo0 (dim2 card2 B2b B2j B2t : ℕ) (recCall : BC8RecFn)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ) (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 4 then
    bif nlt op 2 then
      bif Nat.beq op 0 then
        let sm := Nat.div (Nat.add s_lo s_hi) 2
        bif !(nlt s_lo sm) then none else bif !(nlt sm s_hi) then none else
        match recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1
      else
        let bm := Nat.div (Nat.add hb_lo hb_hi) 2
        bif !(Nat.ble hb_lo bm) then none else bif !(nlt bm hb_hi) then none else
        match recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r1
    else
      bif Nat.beq op 2 then
        let jm := Nat.div (Nat.add hj_lo hj_hi) 2
        bif !(Nat.ble hj_lo jm) then none else bif !(nlt jm hj_hi) then none else
        match recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r1
      else
        let tm := Nat.div (Nat.add ht_lo ht_hi) 2
        bif !(Nat.ble ht_lo tm) then none else bif !(nlt tm ht_hi) then none else
        match recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest with
        | none => none
        | some r1 => recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi (Nat.add tm 1) ht_hi r1
  else
    bif nlt op 6 then
      bif Nat.beq op 4 then
        let bgeo := bif nlt ht_hi hj_lo then Nat.div (Nat.add (Nat.sub hj_lo ht_hi) 1) 2 else 0
        bif !(nlt hb_lo bgeo) then none else bif !(Nat.ble bgeo hb_hi) then none else
        recCall s_lo s_hi bgeo hb_hi hj_lo hj_hi ht_lo ht_hi rest
      else
        let tm := Nat.div hj_hi 3
        bif !(Nat.ble ht_lo tm) then none else bif !(nlt tm ht_hi) then none else
        recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest
    else
      bif Nat.beq op 6 then
        bif nlt hj_hi (Nat.mul 3 ht_lo) then some rest else
        bif nlt (Nat.add (Nat.mul 2 hb_hi) ht_hi) hj_lo then some rest else
        bif nlt hb_hi hb_lo then some rest else bif nlt hj_hi hj_lo then some rest else bif nlt ht_hi ht_lo then some rest else none
      else
        bif nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) dim2 then some rest else none

def checkBC8_lo8 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r dim2 card2 B2b B2j B2t : ℕ) (recCall : BC8RecFn)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ) (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 12 then
    bif nlt op 10 then
      bif Nat.beq op 8 then
        bif !(Nat.beq s_lo 0) then none else bif !(nlt 1 s_hi) then none else
        match Nat.beq hj_lo 0 with
        | true =>
          match recCall 0 1 0 B2b 0 B2j 0 B2t rest with
          | none => none
          | some r1 => recCall 1 s_hi (nmax 1 hb_lo) hb_hi (nmax 2 hj_lo) hj_hi ht_lo ht_hi r1
        | false =>
          match recCall 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
          | none => none
          | some r1 => recCall 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1
      else
        match readOffBC8 (Nat.sub (Nat.sub s_hi s_lo) 1) rest with
        | none => none
        | some (off, r1) =>
          let sm := Nat.add (Nat.add s_lo 1) off
          bif !(nlt sm s_hi) then none else
          match recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 with
          | none => none
          | some r2 => recCall sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2
    else
      bif Nat.beq op 10 then
        match readOffBC8 (Nat.sub ht_hi ht_lo) rest with
        | none => none
        | some (off, r1) =>
          let tm := Nat.add ht_lo off
          bif !(nlt tm ht_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo (Nat.add tm 1)) dim2) then none else
          recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1
      else
        match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
        | none => none
        | some (off, r1) =>
          let jm := Nat.add hj_lo off
          bif !(nlt jm hj_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo (Nat.add jm 1) ht_lo) dim2) then none else
          recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1
  else
    bif nlt op 14 then
      bif Nat.beq op 12 then
        match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
        | none => none
        | some (off, r1) =>
          let bm := Nat.add hb_lo off
          bif !(nlt bm hb_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo (Nat.add bm 1) hj_lo ht_lo) dim2) then none else
          recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1
      else
        match readOffBC8 (Nat.sub (Nat.sub s_hi s_lo) 1) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let sm := Nat.add (Nat.add s_lo 1) off
            bif !(nlt sm s_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi sm r ck) then none else
            recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2
    else
      bif Nat.beq op 14 then
        match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let jm := Nat.add hj_lo off
            bif !(Nat.ble 1 s_lo) then none else bif !(nlt jm hj_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi jm ht_hi s_lo r ck) then none else
            recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r2
      else
        match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let bm := Nat.add hb_lo off
            bif !(Nat.ble 1 s_lo) then none else bif !(nlt bm hb_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a bm hj_hi ht_hi s_lo r ck) then none else
            recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2

def checkBC8 (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _, [] => none
  | fuel + 1, s_lo, s_hi, hb_lo, hb_hi, hj_lo, hj_hi, ht_lo, ht_hi, op :: rest =>
    bif Nat.ble 64 op then
      bif Nat.ble op 120 then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
      else bif Nat.ble 124 op then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
      else checkBC8_sp (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else bif Nat.ble 16 op then
      checkBC8_trim b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else bif nlt op 8 then
      checkBC8_lo0 dim2 card2 B2b B2j B2t (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else
      checkBC8_lo8 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r dim2 card2 B2b B2j B2t (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest

def wCapCountN24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) : ℕ :=
  let L := bif Nat.beq r 1 then W_lo else Nat.div (Nat.add (Nat.mul r W_lo) 1) 2
  bif nlt 140640 L then 0
  else
    let idx := nmin (Nat.div L 12) 11720
    let entry := wSubF idx
    bif nlt (Nat.add (Nat.add entry.1 (Nat.mul 5 entry.2.1)) (Nat.mul 9 entry.2.2.1)) L then Nat.sub S4_24000 entry.2.2.2 else S4_24000

def popBpsV4 (r : ℕ) : List (ℕ × ℕ × ℤ × ℤ × List ℕ) → ℕ → ℕ × List (ℕ × ℕ × ℤ × ℤ × List ℕ)
  | [], cur => (cur, [])
  | bp :: rest, cur =>
    bif Nat.ble bp.1 r then popBpsV4 r rest (nmin cur bp.2.1)
    else (cur, bp :: rest)

def typeBLoop24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (W_lo : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℤ × ℤ × List ℕ) → ℕ → ℕ → ℕ × Bool
  | 0, _, _, cur, tot => (tot, Nat.beq cur 0)
  | fuel + 1, r, bps, cur, tot =>
    let wc := wCapCountN24kV4 wSubF r W_lo
    match popBpsV4 r bps cur with
    | (cur', bps') =>
      let c := nmin cur' wc
      bif Nat.beq c 0 then (tot, true)
      else typeBLoop24kV4 wSubF W_lo fuel (Nat.add r 1) bps' cur' (Nat.add tot c)

def typeAE0CheckV4 (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (r e0 : ℕ) : Bool :=
  let eb := Nat.mul e0 b_lo; let ej := Nat.mul e0 j_lo; let et := Nat.mul e0 t_lo
  bif nlt B_MAX24000 eb || nlt J_MAX24000 ej || nlt T_MAX24000 et then false
  else
    let sub := Nat.mul e0 (Nat.add 10000 ex_num)
    let rE := Nat.mul r 10000
    bif Nat.ble rE sub then true
    else
      let rb := Nat.sub B_MAX24000 eb; let rj := Nat.sub J_MAX24000 ej; let rt := Nat.sub T_MAX24000 et
      let remE := Nat.sub rE sub
      bif Nat.beq rj 0 then false
      else bif nlt (Nat.mul (evalBALinFast wG0 rb rj rt) 10000) (Nat.mul remE MA1920) then false
      else slopesChkFastP a rb rj rt (Nat.mul 4000000000 remE)

def typeAE0FindV4 (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, e0 =>
    bif nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo) then none
    else bif typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e0 then some e0
    else typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r fuel (Nat.add e0 1)

def typeALoop24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA1920 : ℕ)
    (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, _, _, tot => (tot, false)
  | fuel + 1, r, e0_lo, c0_prev, tot =>
    let wc := wCapCountN24kV4 wSubF r W_lo
    bif Nat.beq wc 0 then (tot, true)
    else
      match typeAE0FindV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 a r (Nat.sub (Nat.add r 1) e0_lo) e0_lo with
      | none => (tot, true)
      | some e0 =>
        let c0 := bif Nat.beq e0 e0_lo then c0_prev
                  else bif Nat.beq e0 0 then S4_24000
                  else nmin S4_24000 (ambCount24000_ub4_shift (Nat.sub B_MAX24000 (Nat.mul e0 tile.b_lo))
                    (Nat.sub J_MAX24000 (Nat.mul e0 tile.j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 tile.t_lo)) (Nat.mul e0 tile.b_lo))
        let c := nmin wc c0
        bif Nat.beq c 0 then (tot, true)
        else typeALoop24kV4 wSubF tile W_lo MA1920 wG0 a fuel (Nat.add r 1) e0 c0 (Nat.add tot c)

def checkTypeAN24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA_u : ℕ) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let (tot, stopped) := typeALoop24kV4 wSubF tile W_lo (Nat.mul (Nat.mul 1920 MA_u) CAP_UNIT) wG0 (Alpha14.ofList tile.alpha_N.toList) 2000 3 0 S4_24000 0
  stopped && (tot < NEED_EFF_SHIFT1)

def checkTypeBN24kV4 (unpack : List ℕ → List ℕ) (t34Top32 : ℕ → ℕ)
    (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (tile : TileCert) (W_raw W_cap MA_u : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let a14 := Alpha14.ofList tile.alpha_N.toList
  let ft := mkFarkasTab tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG0 a14
  let bpsOk := tile.bps.toList.all fun bp =>
    let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
    (3 ≤ r) &&
    if 0 ≤ b2i then
      let box := b2F b2i.toNat
      let dim2 := box.2.2.2 + Nr - S4_24000
      let W_r_need := (r * W_cap + 1) / 2
      (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
      match checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num G wG0 tile.alpha_N a14 ft
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
          65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
      | some _ => true
      | none => false
    else if 0 ≤ subi then
      let box := b2F subi.toNat
      (subi.toNat < b2Size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
      !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG0 a14 box.1 box.2.1 box.2.2.1 (4 * r) r)
    else if Nr == 0 then
      !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG0 a14 B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
    else wCapCountN24kF wSubF r W_raw ≤ Nr
  if !bpsOk then false
  else
    let (tot, stopped) := typeBLoop24kV4 wSubF W_raw 1500 3 tile.bps.toList S4_24000 0
    stopped && (tot < NEED_EFF_SHIFT1)

def gram739 (g0 : Shape) : BAGram :=
  { g00 := baFast g0 ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
    g01 := baFast g0 ⟨1, 0, 0⟩ ⟨1, 1, 0⟩
    g02 := baFast g0 ⟨1, 0, 0⟩ ⟨3, 3, 1⟩
    g11 := baFast g0 ⟨1, 1, 0⟩ ⟨1, 1, 0⟩
    g12 := baFast g0 ⟨1, 1, 0⟩ ⟨3, 3, 1⟩
    g22 := baFast g0 ⟨3, 3, 1⟩ ⟨3, 3, 1⟩ }

def checkTileCert24kV4 (unpack : List ℕ → List ℕ) (t34Top32 : ℕ → ℕ)
    (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (gOwnRow : Array ℕ) (tile : TileCert) : Bool :=
  if tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
     tile.t_lo == 0 || tile.t_hi > 22 then false
  else
    let W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
    let W_cap := nmin W_raw W_CAP_EFF_MAX
    let W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
    let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
    let G := tile.gram
    if !((gram739 g0).beq G) then false
    else
      let wG0 := baLinWeightsFast G g0.b g0.j g0.t
      let MA_u := capW8000F W_cap
      checkExNumN W_cap W_hi tile.t_lo g0 G tile.ex_num &&
      checkAlphaAllN24kFast W_cap MA_u g0 G gOwnRow tile.alpha_N &&
      (if tile.isTypeA then checkTypeAN24kV4 wSubF tile W_raw MA_u wG0
       else checkTypeBN24kV4 unpack t34Top32 wSubF b2F b2Size tile W_raw W_cap MA_u G wG0)

end Koala6978.Jet4.Subcase2bSound24k_V4
