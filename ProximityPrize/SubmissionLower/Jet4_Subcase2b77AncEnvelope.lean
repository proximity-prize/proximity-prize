import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncBoxCount
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncSupply
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 70000
namespace Koala6978.Jet4.Subcase2b77AncEnvelope
open Koala6978.Jet4.Subcase2b77AncBoxCount
open Koala6978.Jet4.Subcase2b77AncSupply
open Koala6978.Jet4.Row4Bank24000 (symCount24000)

abbrev BoxRow := Array (Nat × Nat)

def requiredWeight (wr3 w200 r : ℕ) : ℕ :=
  if r ≤ 23 then 0
  else if r ≤ 200 then ((r - 22) * wr3 + 1) / 2
  else ((r - 22) * wr3 + 2 * (r - 200) * w200 + 1) / 2

def term (row : BoxRow) (k : Nat) : Nat :=
  if k < row.size then
    let p := row[k]!
    Nat.sub symCount24000 (boxCount p.1 p.2 4320)
  else 0

def total (row : BoxRow) (n : Nat) : Nat :=
  Nat.rec (23 * symCount24000) (fun k acc => Nat.add acc (term row k)) n


def block (row : BoxRow) (start : Nat) (len : Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.add acc (term row (start+k))) len

theorem total_add (row : BoxRow) (start len : Nat) :
    total row (start+len) = total row start + block row start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    change total row (start+len) + term row (start+len) =
      total row start + (block row start len + term row (start+len))
    rw [ih, Nat.add_assoc]

def row0 : BoxRow := #[
  (159,60), (239,90), (319,120), (399,150), (479,180), (559,210), (639,240), (719,270),
  (799,300), (879,330), (959,360), (1039,390), (1119,420), (1199,450), (1279,480), (1569,480),
  (1649,510), (1729,540), (1809,570), (1889,600), (1969,630), (2049,660), (2129,690), (2209,720),
  (2289,750), (2369,780), (2449,810), (2529,840), (2609,870), (2689,900), (2769,930), (2849,960),
  (2929,990), (3009,1020), (3089,1050), (3169,1080), (3249,1110), (3329,1140), (3409,1170), (3489,1200),
  (3569,1230), (3649,1260), (3729,1290), (3809,1320), (3889,1350), (3969,1380), (4049,1410), (4129,1440),
  (4209,1470), (4289,1500), (4369,1530), (4659,1530), (4739,1560), (4819,1590), (4899,1620), (4979,1650),
  (5059,1680), (5139,1710), (5219,1740), (5299,1770), (5379,1800), (5459,1830), (5539,1860), (5619,1890),
  (5699,1920), (5779,1950), (5859,1980), (5939,2010), (6019,2040), (6099,2070), (6179,2100), (6259,2130),
  (6339,2160), (6419,2190), (6499,2220), (6579,2250), (6659,2280), (6739,2310), (6819,2340), (6899,2370),
  (6979,2400), (7059,2430), (7139,2460), (7219,2490), (7299,2520), (7379,2550), (7459,2580), (7749,2580),
  (7829,2610), (7909,2640), (7989,2670), (8069,2700), (8149,2730), (8229,2760), (8309,2790), (8389,2820),
  (8469,2850), (8549,2880), (8629,2910), (8709,2940), (8789,2970), (8869,3000), (8949,3030), (9029,3060),
  (9109,3090), (9189,3120), (9269,3150), (9349,3180), (9429,3210), (9509,3240), (9589,3270), (9669,3300),
  (9749,3330), (9829,3360), (9909,3390), (9989,3420), (10069,3450), (10149,3480), (10229,3510), (10309,3540),
  (10389,3570), (10469,3600), (10549,3630), (10839,3630), (10919,3660), (10999,3690), (11079,3720), (11159,3750),
  (11239,3780), (11319,3810), (11399,3840), (11479,3870), (11559,3900), (11639,3930), (11719,3960), (11799,3990),
  (11879,4020), (11959,4050), (12039,4080), (12119,4110), (12199,4140), (12279,4170), (12359,4200), (12439,4230),
  (12519,4260), (12599,4290), (12679,4320), (12759,4350), (12839,4380), (12919,4410), (12999,4440), (13079,4470),
  (13159,4500), (13239,4530), (13319,4560), (13399,4590), (13479,4620), (13559,4650), (13639,4680), (13929,4680),
  (14009,4710), (14089,4740), (14169,4770), (14249,4800), (14329,4830), (14409,4860), (14489,4890), (14569,4920),
  (14649,4950), (14729,4980), (14809,5010), (14889,5040), (14969,5070), (15049,5100), (15129,5130), (15209,5160),
  (15289,5190), (15389,5220), (15489,5250), (15589,5280), (15689,5310), (15789,5340), (15889,5370), (15989,5400),
  (16089,5430), (16189,5460), (16289,5490), (16389,5520), (16489,5550), (16379,5610), (16479,5640), (16579,5670),
  (16679,5700), (16779,5730), (16879,5760), (16979,5790), (17079,5820), (17179,5850), (17279,5880), (17379,5910),
  (17479,5940), (17579,5970), (17679,6000), (17779,6030), (17879,6060), (17979,6090), (18079,6120), (18179,6150),
  (18279,6180), (18379,6210), (18479,6240), (18579,6270), (18679,6300), (18779,6330), (18879,6360), (18769,6420),
  (18869,6450), (18969,6480), (19069,6510), (19169,6540), (19269,6570), (19369,6600), (19469,6630), (19569,6660),
  (19669,6690), (19769,6720), (19869,6750), (19969,6780), (20069,6810), (20169,6840), (20269,6870), (20369,6900),
  (20469,6930), (20569,6960), (20669,6990), (20769,7020), (20869,7050), (20969,7080), (21069,7110), (21169,7140),
  (21059,7200), (21159,7230), (21259,7260), (21359,7290), (21459,7320), (21559,7350), (21659,7380), (21759,7410),
  (21859,7440), (21959,7470), (22059,7500), (22159,7530), (22259,7560), (22359,7590), (22459,7620), (22559,7650),
  (22659,7680), (22759,7710), (22859,7740), (22959,7770), (23059,7800), (23159,7830), (23259,7860), (23359,7890),
  (23459,7920), (23559,7950), (23449,8010), (23549,8040), (23649,8070), (23749,8100), (23849,8130), (23949,8160),
  (24049,8190), (24149,8220), (24249,8250), (24349,8280), (24449,8310), (24549,8340), (24649,8370), (24749,8400),
  (24849,8430), (24949,8460), (25049,8490), (25149,8520), (25249,8550), (25349,8580), (25449,8610), (25549,8640),
  (25649,8670), (25749,8700), (25849,8730), (25949,8760), (25839,8820), (25939,8850), (26039,8880), (26139,8910),
  (26239,8940), (26339,8970), (26439,9000), (26539,9030), (26639,9060), (26739,9090), (26839,9120), (26939,9150),
  (27039,9180), (27139,9210), (27239,9240), (27339,9270), (27439,9300), (27539,9330), (27639,9360), (27739,9390),
  (27839,9420), (27939,9450), (28039,9480), (28139,9510), (28239,9540), (28129,9600), (28229,9630), (28329,9660),
  (28429,9690), (28529,9720), (28629,9750), (28729,9780), (28829,9810), (28929,9840), (29029,9870), (29129,9900),
  (29229,9930), (29329,9960), (29429,9990), (29529,10020), (29629,10050), (29729,10080), (29829,10110), (29929,10140),
  (30029,10170), (30129,10200), (30229,10230), (30329,10260), (30429,10290), (30529,10320), (30419,10380), (30519,10410),
  (30619,10440), (30719,10470), (30819,10500), (30919,10530), (31019,10560), (31119,10590), (31219,10620), (31319,10650),
  (31209,10710), (31309,10740), (31409,10770), (31499,10800), (31589,10830), (31469,10890), (31559,10920), (31649,10950),
  (31739,10980), (31829,11010), (31709,11070), (31799,11100), (31889,11130), (31979,11160), (31859,11220), (31949,11250),
  (32039,11280), (31919,11340), (32009,11370), (32099,11400), (31979,11460), (32069,11490), (32159,11520), (32039,11580),
  (32129,11610), (32009,11670), (32099,11700), (31979,11760), (32069,11790), (32159,11820), (32039,11880), (32129,11910),
  (32009,11970), (32099,12000), (31979,12060), (32069,12090), (32159,12120), (32039,12180), (32129,12210), (32009,12270),
  (32099,12300), (31979,12360), (32069,12390), (32159,12420), (32039,12480), (32129,12510), (32009,12570), (32099,12600),
  (31979,12660), (32069,12690), (32159,12720), (32039,12780), (32129,12810), (32009,12870), (32099,12900), (31979,12960),
  (32069,12990), (32159,13020), (32039,13080), (32129,13110), (32009,13170), (32099,13200), (31979,13260), (32069,13290),
  (32159,13320), (32039,13380), (32129,13410), (32009,13470), (32099,13500), (31979,13560), (32069,13590), (32159,13620),
  (32039,13680), (32129,13710), (32009,13770), (32099,13800), (31979,13860), (32069,13890), (32159,13920)]
private theorem part0_0 : total row0 0 = 43960872546587290 := rfl
private theorem sum0_0 : block row0 0 24 = 45872105613520185 := by decide +kernel
private theorem part0_24 : total row0 24 = 89832978160107475 := by
  rw [show 24 = 0 + 24 by rfl, total_add, part0_0, sum0_0]

private theorem sum0_24 : block row0 24 24 = 45869330409120570 := by decide +kernel
private theorem part0_48 : total row0 48 = 135702308569228045 := by
  rw [show 48 = 24 + 24 by rfl, total_add, part0_24, sum0_24]

private theorem sum0_48 : block row0 48 24 = 45853657117612980 := by decide +kernel
private theorem part0_72 : total row0 72 = 181555965686841025 := by
  rw [show 72 = 48 + 24 by rfl, total_add, part0_48, sum0_48]

private theorem sum0_72 : block row0 72 24 = 45805366602728190 := by decide +kernel
private theorem part0_96 : total row0 96 = 227361332289569215 := by
  rw [show 96 = 72 + 24 by rfl, total_add, part0_72, sum0_72]

private theorem sum0_96 : block row0 96 24 = 45695182699482750 := by decide +kernel
private theorem part0_120 : total row0 120 = 273056514989051965 := by
  rw [show 120 = 96 + 24 by rfl, total_add, part0_96, sum0_96]

private theorem sum0_120 : block row0 120 24 = 45484310546305035 := by decide +kernel
private theorem part0_144 : total row0 144 = 318540825535357000 := by
  rw [show 144 = 120 + 24 by rfl, total_add, part0_120, sum0_120]

private theorem sum0_144 : block row0 144 24 = 45124392676771695 := by decide +kernel
private theorem part0_168 : total row0 168 = 363665218212128695 := by
  rw [show 168 = 144 + 24 by rfl, total_add, part0_144, sum0_144]

private theorem sum0_168 : block row0 168 24 = 44546372335680755 := by decide +kernel
private theorem part0_192 : total row0 192 = 408211590547809450 := by
  rw [show 192 = 168 + 24 by rfl, total_add, part0_168, sum0_168]

private theorem sum0_192 : block row0 192 24 = 43633731814062715 := by decide +kernel
private theorem part0_216 : total row0 216 = 451845322361872165 := by
  rw [show 216 = 192 + 24 by rfl, total_add, part0_192, sum0_192]

private theorem sum0_216 : block row0 216 24 = 42309421591718630 := by decide +kernel
private theorem part0_240 : total row0 240 = 494154743953590795 := by
  rw [show 240 = 216 + 24 by rfl, total_add, part0_216, sum0_216]

private theorem sum0_240 : block row0 240 24 = 40468958104729970 := by decide +kernel
private theorem part0_264 : total row0 264 = 534623702058320765 := by
  rw [show 264 = 240 + 24 by rfl, total_add, part0_240, sum0_240]

private theorem sum0_264 : block row0 264 24 = 37992854817439010 := by decide +kernel
private theorem part0_288 : total row0 288 = 572616556875759775 := by
  rw [show 288 = 264 + 24 by rfl, total_add, part0_264, sum0_264]

private theorem sum0_288 : block row0 288 24 = 34749163477824900 := by decide +kernel
private theorem part0_312 : total row0 312 = 607365720353584675 := by
  rw [show 312 = 288 + 24 by rfl, total_add, part0_288, sum0_288]

private theorem sum0_312 : block row0 312 3 = 4071814461507220 := by decide +kernel
private theorem part0_315 : total row0 315 = 611437534815091895 := by
  rw [show 315 = 312 + 3 by rfl, total_add, part0_312, sum0_312]

private theorem sum0_315 : block row0 315 3 = 4005144427657955 := by decide +kernel
private theorem part0_318 : total row0 318 = 615442679242749850 := by
  rw [show 318 = 315 + 3 by rfl, total_add, part0_315, sum0_315]

private theorem sum0_318 : block row0 318 3 = 3936474181342465 := by decide +kernel
private theorem part0_321 : total row0 321 = 619379153424092315 := by
  rw [show 321 = 318 + 3 by rfl, total_add, part0_318, sum0_318]

private theorem sum0_321 : block row0 321 3 = 3865774736887225 := by decide +kernel
private theorem part0_324 : total row0 324 = 623244928160979540 := by
  rw [show 324 = 321 + 3 by rfl, total_add, part0_321, sum0_321]

private theorem sum0_324 : block row0 324 3 = 3793013162492335 := by decide +kernel
private theorem part0_327 : total row0 327 = 627037941323471875 := by
  rw [show 327 = 324 + 3 by rfl, total_add, part0_324, sum0_324]

private theorem sum0_327 : block row0 327 3 = 3718149799616170 := by decide +kernel
private theorem part0_330 : total row0 330 = 630756091123088045 := by
  rw [show 330 = 327 + 3 by rfl, total_add, part0_327, sum0_327]

private theorem sum0_330 : block row0 330 3 = 3641144612459605 := by decide +kernel
private theorem part0_333 : total row0 333 = 634397235735547650 := by
  rw [show 333 = 330 + 3 by rfl, total_add, part0_330, sum0_330]

private theorem sum0_333 : block row0 333 3 = 3561957187966015 := by decide +kernel
private theorem part0_336 : total row0 336 = 637959192923513665 := by
  rw [show 336 = 333 + 3 by rfl, total_add, part0_333, sum0_333]

private theorem sum0_336 : block row0 336 3 = 3480546735890890 := by decide +kernel
private theorem part0_339 : total row0 339 = 641439739659404555 := by
  rw [show 339 = 336 + 3 by rfl, total_add, part0_336, sum0_336]

private theorem sum0_339 : block row0 339 3 = 3396873183312277 := by decide +kernel
private theorem part0_342 : total row0 342 = 644836612842716832 := by
  rw [show 342 = 339 + 3 by rfl, total_add, part0_339, sum0_339]

private theorem sum0_342 : block row0 342 3 = 3310890931301315 := by decide +kernel
private theorem part0_345 : total row0 345 = 648147503774018147 := by
  rw [show 345 = 342 + 3 by rfl, total_add, part0_342, sum0_342]

private theorem sum0_345 : block row0 345 3 = 3222578947713846 := by decide +kernel
private theorem part0_348 : total row0 348 = 651370082721731993 := by
  rw [show 348 = 345 + 3 by rfl, total_add, part0_345, sum0_345]

private theorem sum0_348 : block row0 348 3 = 3131986673115790 := by decide +kernel
private theorem part0_351 : total row0 351 = 654502069394847783 := by
  rw [show 351 = 348 + 3 by rfl, total_add, part0_348, sum0_348]

private theorem sum0_351 : block row0 351 3 = 3039125878890933 := by decide +kernel
private theorem part0_354 : total row0 354 = 657541195273738716 := by
  rw [show 354 = 351 + 3 by rfl, total_add, part0_351, sum0_351]

private theorem sum0_354 : block row0 354 3 = 2945029115925832 := by decide +kernel
private theorem part0_357 : total row0 357 = 660486224389664548 := by
  rw [show 357 = 354 + 3 by rfl, total_add, part0_354, sum0_354]

private theorem sum0_357 : block row0 357 3 = 2850868891515219 := by decide +kernel
private theorem part0_360 : total row0 360 = 663337093281179767 := by
  rw [show 360 = 357 + 3 by rfl, total_add, part0_357, sum0_357]

private theorem sum0_360 : block row0 360 3 = 2754648975078384 := by decide +kernel
private theorem part0_363 : total row0 363 = 666091742256258151 := by
  rw [show 363 = 360 + 3 by rfl, total_add, part0_360, sum0_360]

private theorem sum0_363 : block row0 363 3 = 2656359230430737 := by decide +kernel
private theorem part0_366 : total row0 366 = 668748101486688888 := by
  rw [show 366 = 363 + 3 by rfl, total_add, part0_363, sum0_363]

private theorem sum0_366 : block row0 366 3 = 2556035249149294 := by decide +kernel
private theorem part0_369 : total row0 369 = 671304136735838182 := by
  rw [show 369 = 366 + 3 by rfl, total_add, part0_366, sum0_366]

private theorem sum0_369 : block row0 369 3 = 2453704886062429 := by decide +kernel
private theorem part0_372 : total row0 372 = 673757841621900611 := by
  rw [show 372 = 369 + 3 by rfl, total_add, part0_369, sum0_369]

private theorem sum0_372 : block row0 372 3 = 2349369744584459 := by decide +kernel
private theorem part0_375 : total row0 375 = 676107211366485070 := by
  rw [show 375 = 372 + 3 by rfl, total_add, part0_372, sum0_372]

private theorem sum0_375 : block row0 375 3 = 2243146052263294 := by decide +kernel
private theorem part0_378 : total row0 378 = 678350357418748364 := by
  rw [show 378 = 375 + 3 by rfl, total_add, part0_375, sum0_375]

private theorem sum0_378 : block row0 378 3 = 2135016750727436 := by decide +kernel
private theorem part0_381 : total row0 381 = 680485374169475800 := by
  rw [show 381 = 378 + 3 by rfl, total_add, part0_378, sum0_378]

private theorem sum0_381 : block row0 381 3 = 2024710036182211 := by decide +kernel
private theorem part0_384 : total row0 384 = 682510084205658011 := by
  rw [show 384 = 381 + 3 by rfl, total_add, part0_381, sum0_381]

private theorem sum0_384 : block row0 384 3 = 1913066465520372 := by decide +kernel
private theorem part0_387 : total row0 387 = 684423150671178383 := by
  rw [show 387 = 384 + 3 by rfl, total_add, part0_384, sum0_384]

private theorem sum0_387 : block row0 387 3 = 1798783689498462 := by decide +kernel
private theorem part0_390 : total row0 390 = 686221934360676845 := by
  rw [show 390 = 387 + 3 by rfl, total_add, part0_387, sum0_387]

private theorem sum0_390 : block row0 390 3 = 1682971528871788 := by decide +kernel
private theorem part0_393 : total row0 393 = 687904905889548633 := by
  rw [show 393 = 390 + 3 by rfl, total_add, part0_390, sum0_390]

private theorem sum0_393 : block row0 393 3 = 1565259568496213 := by decide +kernel
private theorem part0_396 : total row0 396 = 689470165458044846 := by
  rw [show 396 = 393 + 3 by rfl, total_add, part0_393, sum0_393]

private theorem sum0_396 : block row0 396 3 = 1445650342546922 := by decide +kernel
private theorem part0_399 : total row0 399 = 690915815800591768 := by
  rw [show 399 = 396 + 3 by rfl, total_add, part0_396, sum0_396]

private theorem sum0_399 : block row0 399 3 = 1324140817014611 := by decide +kernel
private theorem part0_402 : total row0 402 = 692239956617606379 := by
  rw [show 402 = 399 + 3 by rfl, total_add, part0_399, sum0_399]

private theorem sum0_402 : block row0 402 3 = 1199914180725886 := by decide +kernel
private theorem part0_405 : total row0 405 = 693439870798332265 := by
  rw [show 405 = 402 + 3 by rfl, total_add, part0_402, sum0_402]

private theorem sum0_405 : block row0 405 3 = 1075437773104197 := by decide +kernel
private theorem part0_408 : total row0 408 = 694515308571436462 := by
  rw [show 408 = 405 + 3 by rfl, total_add, part0_405, sum0_405]

private theorem sum0_408 : block row0 408 3 = 947236484111212 := by decide +kernel
private theorem part0_411 : total row0 411 = 695462545055547674 := by
  rw [show 411 = 408 + 3 by rfl, total_add, part0_408, sum0_408]

private theorem sum0_411 : block row0 411 3 = 818076231737613 := by decide +kernel
private theorem part0_414 : total row0 414 = 696280621287285287 := by
  rw [show 414 = 411 + 3 by rfl, total_add, part0_411, sum0_411]

private theorem sum0_414 : block row0 414 3 = 687077928710088 := by decide +kernel
private theorem part0_417 : total row0 417 = 696967699215995375 := by
  rw [show 417 = 414 + 3 by rfl, total_add, part0_414, sum0_414]

private theorem sum0_417 : block row0 417 3 = 554252430809497 := by decide +kernel
private theorem part0_420 : total row0 420 = 697521951646804872 := by
  rw [show 420 = 417 + 3 by rfl, total_add, part0_417, sum0_417]

private theorem sum0_420 : block row0 420 3 = 419649804590811 := by decide +kernel
private theorem part0_423 : total row0 423 = 697941601451395683 := by
  rw [show 423 = 420 + 3 by rfl, total_add, part0_420, sum0_420]

private theorem sum0_423 : block row0 423 3 = 281927720135536 := by decide +kernel
private theorem part0_426 : total row0 426 = 698223529171531219 := by
  rw [show 426 = 423 + 3 by rfl, total_add, part0_423, sum0_423]

private theorem sum0_426 : block row0 426 3 = 145236117769122 := by decide +kernel
private theorem part0_429 : total row0 429 = 698368765289300341 := by
  rw [show 429 = 426 + 3 by rfl, total_add, part0_426, sum0_426]

private theorem sum0_429 : block row0 429 3 = 17904365108020 := by decide +kernel
private theorem part0_432 : total row0 432 = 698386669654408361 := by
  rw [show 432 = 429 + 3 by rfl, total_add, part0_429, sum0_429]

private theorem sum0_432 : block row0 432 24 = 0 := by decide +kernel
private theorem part0_456 : total row0 456 = 698386669654408361 := by
  rw [show 456 = 432 + 24 by rfl, total_add, part0_432, sum0_432]

private theorem sum0_456 : block row0 456 24 = 0 := by decide +kernel
private theorem part0_480 : total row0 480 = 698386669654408361 := by
  rw [show 480 = 456 + 24 by rfl, total_add, part0_456, sum0_456]

private theorem sum0_480 : block row0 480 7 = 0 := by decide +kernel
private theorem part0_487 : total row0 487 = 698386669654408361 := by
  rw [show 487 = 480 + 7 by rfl, total_add, part0_480, sum0_480]

theorem total0 : total row0 487 = 698386669654408361 := part0_487

def row11 : BoxRow := #[
  (139,60), (209,90), (279,120), (349,150), (419,180), (489,210), (769,210), (839,240),
  (909,270), (979,300), (1049,330), (1119,360), (1189,390), (1259,420), (1329,450), (1399,480),
  (1469,510), (1539,540), (1609,570), (1679,600), (1749,630), (1819,660), (2099,660), (2169,690),
  (2239,720), (2309,750), (2379,780), (2449,810), (2519,840), (2589,870), (2659,900), (2729,930),
  (2799,960), (2869,990), (2939,1020), (3009,1050), (3079,1080), (3149,1110), (3219,1140), (3499,1140),
  (3569,1170), (3639,1200), (3709,1230), (3779,1260), (3849,1290), (3919,1320), (3989,1350), (4059,1380),
  (4129,1410), (4199,1440), (4269,1470), (4339,1500), (4409,1530), (4479,1560), (4549,1590), (4829,1590),
  (4899,1620), (4969,1650), (5039,1680), (5109,1710), (5179,1740), (5249,1770), (5319,1800), (5389,1830),
  (5459,1860), (5529,1890), (5599,1920), (5669,1950), (5739,1980), (5809,2010), (5879,2040), (6159,2040),
  (6229,2070), (6299,2100), (6369,2130), (6439,2160), (6509,2190), (6579,2220), (6649,2250), (6719,2280),
  (6789,2310), (6859,2340), (6929,2370), (6999,2400), (7069,2430), (7139,2460), (7209,2490), (7489,2490),
  (7559,2520), (7629,2550), (7699,2580), (7769,2610), (7839,2640), (7909,2670), (7979,2700), (8049,2730),
  (8119,2760), (8189,2790), (8259,2820), (8329,2850), (8399,2880), (8469,2910), (8539,2940), (8609,2970),
  (8889,2970), (8959,3000), (9029,3030), (9099,3060), (9169,3090), (9239,3120), (9309,3150), (9379,3180),
  (9449,3210), (9519,3240), (9589,3270), (9659,3300), (9729,3330), (9799,3360), (9869,3390), (9939,3420),
  (10219,3420), (10289,3450), (10359,3480), (10429,3510), (10499,3540), (10569,3570), (10639,3600), (10709,3630),
  (10779,3660), (10849,3690), (10919,3720), (10989,3750), (11059,3780), (11129,3810), (11199,3840), (11269,3870),
  (11549,3870), (11619,3900), (11689,3930), (11759,3960), (11829,3990), (11899,4020), (11969,4050), (12039,4080),
  (12109,4110), (12179,4140), (12249,4170), (12319,4200), (12389,4230), (12459,4260), (12529,4290), (12599,4320),
  (12669,4350), (12949,4350), (13019,4380), (13089,4410), (13159,4440), (13229,4470), (13299,4500), (13369,4530),
  (13439,4560), (13509,4590), (13579,4620), (13649,4650), (13719,4680), (13789,4710), (13859,4740), (13929,4770),
  (13999,4800), (14279,4800), (14349,4830), (14419,4860), (14489,4890), (14559,4920), (14629,4950), (14699,4980),
  (14769,5010), (14879,5040), (14989,5070), (15099,5100), (15209,5130), (15319,5160), (15429,5190), (15329,5250),
  (15439,5280), (15549,5310), (15659,5340), (15769,5370), (15879,5400), (15989,5430), (16099,5460), (16209,5490),
  (16319,5520), (16429,5550), (16539,5580), (16649,5610), (16759,5640), (16659,5700), (16769,5730), (16879,5760),
  (16989,5790), (17099,5820), (17209,5850), (17319,5880), (17429,5910), (17539,5940), (17649,5970), (17759,6000),
  (17869,6030), (17979,6060), (17879,6120), (17989,6150), (18099,6180), (18209,6210), (18319,6240), (18429,6270),
  (18539,6300), (18649,6330), (18759,6360), (18869,6390), (18979,6420), (19089,6450), (19199,6480), (19309,6510),
  (19209,6570), (19319,6600), (19429,6630), (19539,6660), (19649,6690), (19759,6720), (19869,6750), (19979,6780),
  (20089,6810), (20199,6840), (20309,6870), (20419,6900), (20529,6930), (20639,6960), (20539,7020), (20649,7050),
  (20759,7080), (20869,7110), (20979,7140), (21089,7170), (21199,7200), (21309,7230), (21419,7260), (21529,7290),
  (21639,7320), (21749,7350), (21859,7380), (21969,7410), (21869,7470), (21979,7500), (22089,7530), (22199,7560),
  (22309,7590), (22419,7620), (22529,7650), (22639,7680), (22749,7710), (22859,7740), (22969,7770), (23079,7800),
  (23189,7830), (23299,7860), (23199,7920), (23309,7950), (23419,7980), (23529,8010), (23639,8040), (23749,8070),
  (23859,8100), (23969,8130), (24079,8160), (24189,8190), (24299,8220), (24409,8250), (24519,8280), (24419,8340),
  (24529,8370), (24639,8400), (24749,8430), (24859,8460), (24969,8490), (25079,8520), (25189,8550), (25299,8580),
  (25409,8610), (25519,8640), (25629,8670), (25739,8700), (25849,8730), (25749,8790), (25859,8820), (25969,8850),
  (26079,8880), (26189,8910), (26299,8940), (26409,8970), (26519,9000), (26629,9030), (26739,9060), (26849,9090),
  (26959,9120), (27069,9150), (27179,9180), (27079,9240), (27189,9270), (27299,9300), (27409,9330), (27519,9360),
  (27629,9390), (27739,9420), (27849,9450), (27959,9480), (28069,9510), (28179,9540), (28289,9570), (28399,9600),
  (28509,9630), (28409,9690), (28519,9720), (28629,9750), (28739,9780), (28849,9810), (28959,9840), (29069,9870),
  (29179,9900), (29289,9930), (29399,9960), (29509,9990), (29619,10020), (29729,10050), (29629,10110), (29739,10140),
  (29849,10170), (29959,10200), (30069,10230), (30179,10260), (30289,10290), (30399,10320), (30509,10350), (30619,10380),
  (30729,10410), (30839,10440), (30739,10500), (30849,10530), (30959,10560), (31069,10590), (31179,10620), (31289,10650),
  (31189,10710), (31299,10740), (31409,10770), (31510,10800), (31611,10830), (31502,10890), (31603,10920), (31704,10950),
  (31805,10980), (31696,11040), (31797,11070), (31898,11100), (31789,11160), (31890,11190), (31991,11220), (31882,11280),
  (31983,11310), (32084,11340), (31975,11400), (32076,11430), (31967,11490), (32068,11520), (31959,11580), (32060,11610),
  (32160,11640), (32052,11700), (32153,11730), (32044,11790), (32145,11820), (32036,11880), (32137,11910), (32028,11970),
  (32129,12000), (32020,12060), (32121,12090), (32012,12150), (32113,12180), (32004,12240), (32105,12270), (31996,12330),
  (32097,12360), (31988,12420), (32089,12450), (31980,12510), (32081,12540), (31972,12600), (32073,12630), (32160,12660),
  (32065,12720), (32160,12750), (32057,12810), (32158,12840), (32049,12900), (32150,12930), (32041,12990), (32142,13020),
  (32033,13080), (32134,13110), (32025,13170), (32126,13200), (32017,13260), (32118,13290), (32009,13350), (32110,13380),
  (32001,13440), (32102,13470), (31993,13530), (32094,13560), (31985,13620), (32086,13650), (31977,13710), (32078,13740),
  (32160,13770), (32070,13830), (32160,13860), (32062,13920)]
private theorem part11_0 : total row11 0 = 43960872546587290 := rfl
private theorem sum11_0 : block row11 0 24 = 45872119823797525 := by decide +kernel
private theorem part11_24 : total row11 24 = 89832992370384815 := by
  rw [show 24 = 0 + 24 by rfl, total_add, part11_0, sum11_0]

private theorem sum11_24 : block row11 24 24 = 45869707568564870 := by decide +kernel
private theorem part11_48 : total row11 48 = 135702699938949685 := by
  rw [show 48 = 24 + 24 by rfl, total_add, part11_24, sum11_24]

private theorem sum11_48 : block row11 48 24 = 45856084920771040 := by decide +kernel
private theorem part11_72 : total row11 72 = 181558784859720725 := by
  rw [show 72 = 48 + 24 by rfl, total_add, part11_48, sum11_48]

private theorem sum11_72 : block row11 72 24 = 45814110557800010 := by decide +kernel
private theorem part11_96 : total row11 96 = 227372895417520735 := by
  rw [show 96 = 72 + 24 by rfl, total_add, part11_72, sum11_72]

private theorem sum11_96 : block row11 96 24 = 45718352212970830 := by decide +kernel
private theorem part11_120 : total row11 120 = 273091247630491565 := by
  rw [show 120 = 96 + 24 by rfl, total_add, part11_96, sum11_96]

private theorem sum11_120 : block row11 120 24 = 45535079579931950 := by decide +kernel
private theorem part11_144 : total row11 144 = 318626327210423515 := by
  rw [show 144 = 120 + 24 by rfl, total_add, part11_120, sum11_120]

private theorem sum11_144 : block row11 144 24 = 45222268146144095 := by decide +kernel
private theorem part11_168 : total row11 168 = 363848595356567610 := by
  rw [show 168 = 144 + 24 by rfl, total_add, part11_144, sum11_144]

private theorem sum11_168 : block row11 168 24 = 44709431671287440 := by decide +kernel
private theorem part11_192 : total row11 192 = 408558027027855050 := by
  rw [show 192 = 168 + 24 by rfl, total_add, part11_168, sum11_168]

private theorem sum11_192 : block row11 192 24 = 43847576857427260 := by decide +kernel
private theorem part11_216 : total row11 216 = 452405603885282310 := by
  rw [show 216 = 192 + 24 by rfl, total_add, part11_192, sum11_192]

private theorem sum11_216 : block row11 216 24 = 42566560772325465 := by decide +kernel
private theorem part11_240 : total row11 240 = 494972164657607775 := by
  rw [show 240 = 216 + 24 by rfl, total_add, part11_216, sum11_216]

private theorem sum11_240 : block row11 240 24 = 40755761414815170 := by decide +kernel
private theorem part11_264 : total row11 264 = 535727926072422945 := by
  rw [show 264 = 240 + 24 by rfl, total_add, part11_240, sum11_240]

private theorem sum11_264 : block row11 264 24 = 38285889721250150 := by decide +kernel
private theorem part11_288 : total row11 288 = 574013815793673095 := by
  rw [show 288 = 264 + 24 by rfl, total_add, part11_264, sum11_264]

private theorem sum11_288 : block row11 288 24 = 35013460279220280 := by decide +kernel
private theorem part11_312 : total row11 312 = 609027276072893375 := by
  rw [show 312 = 288 + 24 by rfl, total_add, part11_288, sum11_288]

private theorem sum11_312 : block row11 312 3 = 4100572802122725 := by decide +kernel
private theorem part11_315 : total row11 315 = 613127848875016100 := by
  rw [show 315 = 312 + 3 by rfl, total_add, part11_312, sum11_312]

private theorem sum11_315 : block row11 315 3 = 4032605023369995 := by decide +kernel
private theorem part11_318 : total row11 318 = 617160453898386095 := by
  rw [show 318 = 315 + 3 by rfl, total_add, part11_315, sum11_315]

private theorem sum11_318 : block row11 318 3 = 3962547590012265 := by decide +kernel
private theorem part11_321 : total row11 321 = 621123001488398360 := by
  rw [show 321 = 318 + 3 by rfl, total_add, part11_318, sum11_318]

private theorem sum11_321 : block row11 321 3 = 3890329785583185 := by decide +kernel
private theorem part11_324 : total row11 324 = 625013331273981545 := by
  rw [show 324 = 321 + 3 by rfl, total_add, part11_321, sum11_321]

private theorem sum11_324 : block row11 324 3 = 3815918596867530 := by decide +kernel
private theorem part11_327 : total row11 327 = 628829249870849075 := by
  rw [show 327 = 324 + 3 by rfl, total_add, part11_324, sum11_324]

private theorem sum11_327 : block row11 327 3 = 3739288069489125 := by decide +kernel
private theorem part11_330 : total row11 330 = 632568537940338200 := by
  rw [show 330 = 327 + 3 by rfl, total_add, part11_327, sum11_327]

private theorem sum11_330 : block row11 330 3 = 3660394687220595 := by decide +kernel
private theorem part11_333 : total row11 333 = 636228932627558795 := by
  rw [show 333 = 330 + 3 by rfl, total_add, part11_330, sum11_330]

private theorem sum11_333 : block row11 333 3 = 3579187994134115 := by decide +kernel
private theorem part11_336 : total row11 336 = 639808120621692910 := by
  rw [show 336 = 333 + 3 by rfl, total_add, part11_333, sum11_333]

private theorem sum11_336 : block row11 336 3 = 3495591051143985 := by decide +kernel
private theorem part11_339 : total row11 339 = 643303711672836895 := by
  rw [show 339 = 336 + 3 by rfl, total_add, part11_336, sum11_336]

private theorem sum11_339 : block row11 339 3 = 3409591588327935 := by decide +kernel
private theorem part11_342 : total row11 342 = 646713303261164830 := by
  rw [show 342 = 339 + 3 by rfl, total_add, part11_339, sum11_339]

private theorem sum11_342 : block row11 342 3 = 3321159028879282 := by decide +kernel
private theorem part11_345 : total row11 345 = 650034462290044112 := by
  rw [show 345 = 342 + 3 by rfl, total_add, part11_342, sum11_342]

private theorem sum11_345 : block row11 345 3 = 3230276101775835 := by decide +kernel
private theorem part11_348 : total row11 348 = 653264738391819947 := by
  rw [show 348 = 345 + 3 by rfl, total_add, part11_345, sum11_345]

private theorem sum11_348 : block row11 348 3 = 3136905905102160 := by decide +kernel
private theorem part11_351 : total row11 351 = 656401644296922107 := by
  rw [show 351 = 348 + 3 by rfl, total_add, part11_348, sum11_348]

private theorem sum11_351 : block row11 351 3 = 3041140045839981 := by decide +kernel
private theorem part11_354 : total row11 354 = 659442784342762088 := by
  rw [show 354 = 351 + 3 by rfl, total_add, part11_351, sum11_351]

private theorem sum11_354 : block row11 354 3 = 2943890919392923 := by decide +kernel
private theorem part11_357 : total row11 357 = 662386675262155011 := by
  rw [show 357 = 354 + 3 by rfl, total_add, part11_354, sum11_354]

private theorem sum11_357 : block row11 357 3 = 2846201222923267 := by decide +kernel
private theorem part11_360 : total row11 360 = 665232876485078278 := by
  rw [show 360 = 357 + 3 by rfl, total_add, part11_357, sum11_357]

private theorem sum11_360 : block row11 360 3 = 2746310523658908 := by decide +kernel
private theorem part11_363 : total row11 363 = 667979187008737186 := by
  rw [show 363 = 360 + 3 by rfl, total_add, part11_360, sum11_360]

private theorem sum11_363 : block row11 363 3 = 2644202677805684 := by decide +kernel
private theorem part11_366 : total row11 366 = 670623389686542870 := by
  rw [show 366 = 363 + 3 by rfl, total_add, part11_363, sum11_363]

private theorem sum11_366 : block row11 366 3 = 2539911824814610 := by decide +kernel
private theorem part11_369 : total row11 369 = 673163301511357480 := by
  rw [show 369 = 366 + 3 by rfl, total_add, part11_366, sum11_366]

private theorem sum11_369 : block row11 369 3 = 2433448828301888 := by decide +kernel
private theorem part11_372 : total row11 372 = 675596750339659368 := by
  rw [show 372 = 369 + 3 by rfl, total_add, part11_369, sum11_369]

private theorem sum11_372 : block row11 372 3 = 2324972241858687 := by decide +kernel
private theorem part11_375 : total row11 375 = 677921722581518055 := by
  rw [show 375 = 372 + 3 by rfl, total_add, part11_372, sum11_372]

private theorem sum11_375 : block row11 375 3 = 2214215030314527 := by decide +kernel
private theorem part11_378 : total row11 378 = 680135937611832582 := by
  rw [show 378 = 375 + 3 by rfl, total_add, part11_375, sum11_375]

private theorem sum11_378 : block row11 378 3 = 2101375682352074 := by decide +kernel
private theorem part11_381 : total row11 381 = 682237313294184656 := by
  rw [show 381 = 378 + 3 by rfl, total_add, part11_378, sum11_378]

private theorem sum11_381 : block row11 381 3 = 1986742816778137 := by decide +kernel
private theorem part11_384 : total row11 384 = 684224056110962793 := by
  rw [show 384 = 381 + 3 by rfl, total_add, part11_381, sum11_381]

private theorem sum11_384 : block row11 384 3 = 1869777329374241 := by decide +kernel
private theorem part11_387 : total row11 387 = 686093833440337034 := by
  rw [show 387 = 384 + 3 by rfl, total_add, part11_384, sum11_384]

private theorem sum11_387 : block row11 387 3 = 1751167094594777 := by decide +kernel
private theorem part11_390 : total row11 390 = 687845000534931811 := by
  rw [show 390 = 387 + 3 by rfl, total_add, part11_387, sum11_387]

private theorem sum11_390 : block row11 390 3 = 1630029537597545 := by decide +kernel
private theorem part11_393 : total row11 393 = 689475030072529356 := by
  rw [show 393 = 390 + 3 by rfl, total_add, part11_390, sum11_390]

private theorem sum11_393 : block row11 393 3 = 1507442748820826 := by decide +kernel
private theorem part11_396 : total row11 396 = 690982472821350182 := by
  rw [show 396 = 393 + 3 by rfl, total_add, part11_393, sum11_393]

private theorem sum11_396 : block row11 396 3 = 1382140621449536 := by decide +kernel
private theorem part11_399 : total row11 399 = 692364613442799718 := by
  rw [show 399 = 396 + 3 by rfl, total_add, part11_396, sum11_396]

private theorem sum11_399 : block row11 399 3 = 1254957482095377 := by decide +kernel
private theorem part11_402 : total row11 402 = 693619570924895095 := by
  rw [show 402 = 399 + 3 by rfl, total_add, part11_399, sum11_399]

private theorem sum11_402 : block row11 402 3 = 1125215126485871 := by decide +kernel
private theorem part11_405 : total row11 405 = 694744786051380966 := by
  rw [show 405 = 402 + 3 by rfl, total_add, part11_402, sum11_402]

private theorem sum11_405 : block row11 405 3 = 993597639294401 := by decide +kernel
private theorem part11_408 : total row11 408 = 695738383690675367 := by
  rw [show 408 = 405 + 3 by rfl, total_add, part11_405, sum11_405]

private theorem sum11_408 : block row11 408 3 = 860873238440499 := by decide +kernel
private theorem part11_411 : total row11 411 = 696599256929115866 := by
  rw [show 411 = 408 + 3 by rfl, total_add, part11_408, sum11_408]

private theorem sum11_411 : block row11 411 3 = 725148763462667 := by decide +kernel
private theorem part11_414 : total row11 414 = 697324405692578533 := by
  rw [show 414 = 411 + 3 by rfl, total_add, part11_411, sum11_411]

private theorem sum11_414 : block row11 414 3 = 588582415856466 := by decide +kernel
private theorem part11_417 : total row11 417 = 697912988108434999 := by
  rw [show 417 = 414 + 3 by rfl, total_add, part11_414, sum11_414]

private theorem sum11_417 : block row11 417 3 = 448879118680977 := by decide +kernel
private theorem part11_420 : total row11 420 = 698361867227115976 := by
  rw [show 420 = 417 + 3 by rfl, total_add, part11_417, sum11_417]

private theorem sum11_420 : block row11 420 3 = 308626764448754 := by decide +kernel
private theorem part11_423 : total row11 423 = 698670493991564730 := by
  rw [show 423 = 420 + 3 by rfl, total_add, part11_420, sum11_420]

private theorem sum11_423 : block row11 423 3 = 164733018549433 := by decide +kernel
private theorem part11_426 : total row11 426 = 698835227010114163 := by
  rw [show 426 = 423 + 3 by rfl, total_add, part11_423, sum11_423]

private theorem sum11_426 : block row11 426 3 = 29203418494504 := by decide +kernel
private theorem part11_429 : total row11 429 = 698864430428608667 := by
  rw [show 429 = 426 + 3 by rfl, total_add, part11_426, sum11_426]

private theorem sum11_429 : block row11 429 24 = 0 := by decide +kernel
private theorem part11_453 : total row11 453 = 698864430428608667 := by
  rw [show 453 = 429 + 24 by rfl, total_add, part11_429, sum11_429]

private theorem sum11_453 : block row11 453 24 = 0 := by decide +kernel
private theorem part11_477 : total row11 477 = 698864430428608667 := by
  rw [show 477 = 453 + 24 by rfl, total_add, part11_453, sum11_453]

private theorem sum11_477 : block row11 477 10 = 0 := by decide +kernel
private theorem part11_487 : total row11 487 = 698864430428608667 := by
  rw [show 487 = 477 + 10 by rfl, total_add, part11_477, sum11_477]

theorem total11 : total row11 487 = 698864430428608667 := part11_487

def row21 : BoxRow := #[
  (119,60), (179,90), (239,120), (509,120), (569,150), (629,180), (689,210), (749,240),
  (809,270), (869,300), (929,330), (989,360), (1049,390), (1109,420), (1379,420), (1439,450),
  (1499,480), (1559,510), (1619,540), (1679,570), (1739,600), (1799,630), (1859,660), (1919,690),
  (2189,690), (2249,720), (2309,750), (2369,780), (2429,810), (2489,840), (2549,870), (2609,900),
  (2669,930), (2729,960), (2789,990), (3059,990), (3119,1020), (3179,1050), (3239,1080), (3299,1110),
  (3359,1140), (3419,1170), (3479,1200), (3539,1230), (3599,1260), (3659,1290), (3929,1290), (3989,1320),
  (4049,1350), (4109,1380), (4169,1410), (4229,1440), (4289,1470), (4349,1500), (4409,1530), (4469,1560),
  (4739,1560), (4799,1590), (4859,1620), (4919,1650), (4979,1680), (5039,1710), (5099,1740), (5159,1770),
  (5219,1800), (5279,1830), (5339,1860), (5609,1860), (5669,1890), (5729,1920), (5789,1950), (5849,1980),
  (5909,2010), (5969,2040), (6029,2070), (6089,2100), (6149,2130), (6419,2130), (6479,2160), (6539,2190),
  (6599,2220), (6659,2250), (6719,2280), (6779,2310), (6839,2340), (6899,2370), (6959,2400), (7019,2430),
  (7289,2430), (7349,2460), (7409,2490), (7469,2520), (7529,2550), (7589,2580), (7649,2610), (7709,2640),
  (7769,2670), (7829,2700), (8099,2700), (8159,2730), (8219,2760), (8279,2790), (8339,2820), (8399,2850),
  (8459,2880), (8519,2910), (8579,2940), (8639,2970), (8699,3000), (8969,3000), (9029,3030), (9089,3060),
  (9149,3090), (9209,3120), (9269,3150), (9329,3180), (9389,3210), (9449,3240), (9509,3270), (9779,3270),
  (9839,3300), (9899,3330), (9959,3360), (10019,3390), (10079,3420), (10139,3450), (10199,3480), (10259,3510),
  (10319,3540), (10379,3570), (10649,3570), (10709,3600), (10769,3630), (10829,3660), (10889,3690), (10949,3720),
  (11009,3750), (11069,3780), (11129,3810), (11189,3840), (11459,3840), (11519,3870), (11579,3900), (11639,3930),
  (11699,3960), (11759,3990), (11819,4020), (11879,4050), (11939,4080), (11999,4110), (12059,4140), (12329,4140),
  (12389,4170), (12449,4200), (12509,4230), (12569,4260), (12629,4290), (12689,4320), (12749,4350), (12809,4380),
  (12869,4410), (13139,4410), (13199,4440), (13259,4470), (13319,4500), (13379,4530), (13439,4560), (13499,4590),
  (13559,4620), (13619,4650), (13679,4680), (13739,4710), (14009,4710), (14069,4740), (14129,4770), (14189,4800),
  (14249,4830), (14369,4860), (14489,4890), (14609,4920), (14729,4950), (14639,5010), (14759,5040), (14879,5070),
  (14999,5100), (15119,5130), (15239,5160), (15359,5190), (15479,5220), (15599,5250), (15509,5310), (15629,5340),
  (15749,5370), (15869,5400), (15989,5430), (16109,5460), (16229,5490), (16349,5520), (16469,5550), (16379,5610),
  (16499,5640), (16619,5670), (16739,5700), (16859,5730), (16979,5760), (17099,5790), (17219,5820), (17339,5850),
  (17459,5880), (17369,5940), (17489,5970), (17609,6000), (17729,6030), (17849,6060), (17969,6090), (18089,6120),
  (18209,6150), (18329,6180), (18239,6240), (18359,6270), (18479,6300), (18599,6330), (18719,6360), (18839,6390),
  (18959,6420), (19079,6450), (19199,6480), (19319,6510), (19229,6570), (19349,6600), (19469,6630), (19589,6660),
  (19709,6690), (19829,6720), (19949,6750), (20069,6780), (20189,6810), (20099,6870), (20219,6900), (20339,6930),
  (20459,6960), (20579,6990), (20699,7020), (20819,7050), (20939,7080), (21059,7110), (21179,7140), (21089,7200),
  (21209,7230), (21329,7260), (21449,7290), (21569,7320), (21689,7350), (21809,7380), (21929,7410), (22049,7440),
  (21959,7500), (22079,7530), (22199,7560), (22319,7590), (22439,7620), (22559,7650), (22679,7680), (22799,7710),
  (22919,7740), (22829,7800), (22949,7830), (23069,7860), (23189,7890), (23309,7920), (23429,7950), (23549,7980),
  (23669,8010), (23789,8040), (23909,8070), (23819,8130), (23939,8160), (24059,8190), (24179,8220), (24299,8250),
  (24419,8280), (24539,8310), (24659,8340), (24779,8370), (24689,8430), (24809,8460), (24929,8490), (25049,8520),
  (25169,8550), (25289,8580), (25409,8610), (25529,8640), (25649,8670), (25769,8700), (25679,8760), (25799,8790),
  (25919,8820), (26039,8850), (26159,8880), (26279,8910), (26399,8940), (26519,8970), (26639,9000), (26549,9060),
  (26669,9090), (26789,9120), (26909,9150), (27029,9180), (27149,9210), (27269,9240), (27389,9270), (27509,9300),
  (27419,9360), (27539,9390), (27659,9420), (27779,9450), (27899,9480), (28019,9510), (28139,9540), (28259,9570),
  (28379,9600), (28499,9630), (28409,9690), (28529,9720), (28649,9750), (28769,9780), (28889,9810), (29009,9840),
  (29129,9870), (29249,9900), (29369,9930), (29279,9990), (29399,10020), (29519,10050), (29639,10080), (29759,10110),
  (29879,10140), (29999,10170), (30119,10200), (30239,10230), (30359,10260), (30269,10320), (30389,10350), (30509,10380),
  (30629,10410), (30749,10440), (30869,10470), (30989,10500), (30899,10560), (31019,10590), (31139,10620), (31259,10650),
  (31169,10710), (31289,10740), (31409,10770), (31520,10800), (31421,10860), (31532,10890), (31643,10920), (31754,10950),
  (31655,11010), (31766,11040), (31877,11070), (31778,11130), (31889,11160), (32000,11190), (31901,11250), (32012,11280),
  (31913,11340), (32024,11370), (32135,11400), (32036,11460), (32147,11490), (32048,11550), (32159,11580), (32060,11640),
  (31961,11700), (32072,11730), (31973,11790), (32084,11820), (31985,11880), (32096,11910), (31997,11970), (32108,12000),
  (32009,12060), (32120,12090), (32021,12150), (32132,12180), (32033,12240), (32144,12270), (32045,12330), (32156,12360),
  (32057,12420), (32160,12450), (32069,12510), (31970,12570), (32081,12600), (31982,12660), (32093,12690), (31994,12750),
  (32105,12780), (32006,12840), (32117,12870), (32018,12930), (32129,12960), (32030,13020), (32141,13050), (32042,13110),
  (32153,13140), (32054,13200), (32160,13230), (32066,13290), (32160,13320), (32078,13380), (31979,13440), (32090,13470),
  (31991,13530), (32102,13560), (32003,13620), (32114,13650), (32015,13710), (32126,13740), (32027,13800), (32138,13830),
  (32039,13890), (32150,13920)]
private theorem part21_0 : total row21 0 = 43960872546587290 := rfl
private theorem sum21_0 : block row21 0 24 = 45872132591112765 := by decide +kernel
private theorem part21_24 : total row21 24 = 89833005137700055 := by
  rw [show 24 = 0 + 24 by rfl, total_add, part21_0, sum21_0]

private theorem sum21_24 : block row21 24 24 = 45870046589115520 := by decide +kernel
private theorem part21_48 : total row21 48 = 135703051726815575 := by
  rw [show 48 = 24 + 24 by rfl, total_add, part21_24, sum21_24]

private theorem sum21_48 : block row21 48 24 = 45858265420393900 := by decide +kernel
private theorem part21_72 : total row21 72 = 181561317147209475 := by
  rw [show 72 = 48 + 24 by rfl, total_add, part21_48, sum21_48]

private theorem sum21_72 : block row21 72 24 = 45821969190989830 := by decide +kernel
private theorem part21_96 : total row21 96 = 227383286338199305 := by
  rw [show 96 = 72 + 24 by rfl, total_add, part21_72, sum21_72]

private theorem sum21_96 : block row21 96 24 = 45739167568349435 := by decide +kernel
private theorem part21_120 : total row21 120 = 273122453906548740 := by
  rw [show 120 = 96 + 24 by rfl, total_add, part21_96, sum21_96]

private theorem sum21_120 : block row21 120 24 = 45580693556723765 := by decide +kernel
private theorem part21_144 : total row21 144 = 318703147463272505 := by
  rw [show 144 = 120 + 24 by rfl, total_add, part21_120, sum21_120]

private theorem sum21_144 : block row21 144 24 = 45310212609210170 := by decide +kernel
private theorem part21_168 : total row21 168 = 364013360072482675 := by
  rw [show 168 = 144 + 24 by rfl, total_add, part21_144, sum21_144]

private theorem sum21_168 : block row21 168 24 = 44856914298534275 := by decide +kernel
private theorem part21_192 : total row21 192 = 408870274371016950 := by
  rw [show 192 = 168 + 24 by rfl, total_add, part21_168, sum21_168]

private theorem sum21_192 : block row21 192 24 = 44045608008797605 := by decide +kernel
private theorem part21_216 : total row21 216 = 452915882379814555 := by
  rw [show 216 = 192 + 24 by rfl, total_add, part21_192, sum21_192]

private theorem sum21_216 : block row21 216 24 = 42809415866271625 := by decide +kernel
private theorem part21_240 : total row21 240 = 495725298246086180 := by
  rw [show 240 = 216 + 24 by rfl, total_add, part21_216, sum21_216]

private theorem sum21_240 : block row21 240 24 = 41030892290528170 := by decide +kernel
private theorem part21_264 : total row21 264 = 536756190536614350 := by
  rw [show 264 = 240 + 24 by rfl, total_add, part21_240, sum21_240]

private theorem sum21_264 : block row21 264 24 = 38570566859635290 := by decide +kernel
private theorem part21_288 : total row21 288 = 575326757396249640 := by
  rw [show 288 = 264 + 24 by rfl, total_add, part21_264, sum21_264]

private theorem sum21_288 : block row21 288 24 = 35272886766073810 := by decide +kernel
private theorem part21_312 : total row21 312 = 610599644162323450 := by
  rw [show 312 = 288 + 24 by rfl, total_add, part21_288, sum21_288]

private theorem sum21_312 : block row21 312 3 = 4128983779904255 := by decide +kernel
private theorem part21_315 : total row21 315 = 614728627942227705 := by
  rw [show 315 = 312 + 3 by rfl, total_add, part21_312, sum21_312]

private theorem sum21_315 : block row21 315 3 = 4059751225402235 := by decide +kernel
private theorem part21_318 : total row21 318 = 618788379167629940 := by
  rw [show 318 = 315 + 3 by rfl, total_add, part21_315, sum21_315]

private theorem sum21_318 : block row21 318 3 = 3988323883838990 := by decide +kernel
private theorem part21_321 : total row21 321 = 622776703051468930 := by
  rw [show 321 = 318 + 3 by rfl, total_add, part21_318, sum21_318]

private theorem sum21_321 : block row21 321 3 = 3914640036353795 := by decide +kernel
private theorem part21_324 : total row21 324 = 626691343087822725 := by
  rw [show 324 = 321 + 3 by rfl, total_add, part21_321, sum21_321]

private theorem sum21_324 : block row21 324 3 = 3838620837960425 := by decide +kernel
private theorem part21_327 : total row21 327 = 630529963925783150 := by
  rw [show 327 = 324 + 3 by rfl, total_add, part21_324, sum21_324]

private theorem sum21_327 : block row21 327 3 = 3760263246116855 := by decide +kernel
private theorem part21_330 : total row21 330 = 634290227171900005 := by
  rw [show 330 = 327 + 3 by rfl, total_add, part21_327, sum21_327]

private theorem sum21_330 : block row21 330 3 = 3679512807943485 := by decide +kernel
private theorem part21_333 : total row21 333 = 637969739979843490 := by
  rw [show 333 = 330 + 3 by rfl, total_add, part21_330, sum21_330]

private theorem sum21_333 : block row21 333 3 = 3596277393343115 := by decide +kernel
private theorem part21_336 : total row21 336 = 641566017373186605 := by
  rw [show 336 = 333 + 3 by rfl, total_add, part21_333, sum21_333]

private theorem sum21_336 : block row21 336 3 = 3510555181091720 := by decide +kernel
private theorem part21_339 : total row21 339 = 645076572554278325 := by
  rw [show 339 = 336 + 3 by rfl, total_add, part21_336, sum21_336]

private theorem sum21_339 : block row21 339 3 = 3422298121165537 := by decide +kernel
private theorem part21_342 : total row21 342 = 648498870675443862 := by
  rw [show 342 = 339 + 3 by rfl, total_add, part21_339, sum21_339]

private theorem sum21_342 : block row21 342 3 = 3331410830163892 := by decide +kernel
private theorem part21_345 : total row21 345 = 651830281505607754 := by
  rw [show 345 = 342 + 3 by rfl, total_add, part21_342, sum21_342]

private theorem sum21_345 : block row21 345 3 = 3237928963940928 := by decide +kernel
private theorem part21_348 : total row21 348 = 655068210469548682 := by
  rw [show 348 = 345 + 3 by rfl, total_add, part21_345, sum21_345]

private theorem sum21_348 : block row21 348 3 = 3141828232097939 := by decide +kernel
private theorem part21_351 : total row21 351 = 658210038701646621 := by
  rw [show 351 = 348 + 3 by rfl, total_add, part21_348, sum21_348]

private theorem sum21_351 : block row21 351 3 = 3043155304159093 := by decide +kernel
private theorem part21_354 : total row21 354 = 661253194005805714 := by
  rw [show 354 = 351 + 3 by rfl, total_add, part21_351, sum21_351]

private theorem sum21_354 : block row21 354 3 = 2942849281725011 := by decide +kernel
private theorem part21_357 : total row21 357 = 664196043287530725 := by
  rw [show 357 = 354 + 3 by rfl, total_add, part21_354, sum21_354]

private theorem sum21_357 : block row21 357 3 = 2841964562635836 := by decide +kernel
private theorem part21_360 : total row21 360 = 667038007850166561 := by
  rw [show 360 = 357 + 3 by rfl, total_add, part21_357, sum21_357]

private theorem sum21_360 : block row21 360 3 = 2738715793313608 := by decide +kernel
private theorem part21_363 : total row21 363 = 669776723643480169 := by
  rw [show 363 = 360 + 3 by rfl, total_add, part21_360, sum21_360]

private theorem sum21_363 : block row21 363 3 = 2633123518631144 := by decide +kernel
private theorem part21_366 : total row21 366 = 672409847162111313 := by
  rw [show 366 = 363 + 3 by rfl, total_add, part21_363, sum21_363]

private theorem sum21_366 : block row21 366 3 = 2525209334178643 := by decide +kernel
private theorem part21_369 : total row21 369 = 674935056496289956 := by
  rw [show 369 = 366 + 3 by rfl, total_add, part21_366, sum21_366]

private theorem sum21_369 : block row21 369 3 = 2414965289521226 := by decide +kernel
private theorem part21_372 : total row21 372 = 677350021785811182 := by
  rw [show 372 = 369 + 3 by rfl, total_add, part21_369, sum21_369]

private theorem sum21_372 : block row21 372 3 = 2302445650888058 := by decide +kernel
private theorem part21_375 : total row21 375 = 679652467436699240 := by
  rw [show 375 = 372 + 3 by rfl, total_add, part21_372, sum21_372]

private theorem sum21_375 : block row21 375 3 = 2187923823854713 := by decide +kernel
private theorem part21_378 : total row21 378 = 681840391260553953 := by
  rw [show 378 = 375 + 3 by rfl, total_add, part21_375, sum21_375]

private theorem sum21_378 : block row21 378 3 = 2071171745976883 := by decide +kernel
private theorem part21_381 : total row21 381 = 683911563006530836 := by
  rw [show 381 = 378 + 3 by rfl, total_add, part21_378, sum21_378]

private theorem sum21_381 : block row21 381 3 = 1951886380854679 := by decide +kernel
private theorem part21_384 : total row21 384 = 685863449387385515 := by
  rw [show 384 = 381 + 3 by rfl, total_add, part21_381, sum21_381]

private theorem sum21_384 : block row21 384 3 = 1830722132221558 := by decide +kernel
private theorem part21_387 : total row21 387 = 687694171519607073 := by
  rw [show 387 = 384 + 3 by rfl, total_add, part21_384, sum21_384]

private theorem sum21_387 : block row21 387 3 = 1706896387421913 := by decide +kernel
private theorem part21_390 : total row21 390 = 689401067907028986 := by
  rw [show 390 = 387 + 3 by rfl, total_add, part21_387, sum21_387]

private theorem sum21_390 : block row21 390 3 = 1581313997882059 := by decide +kernel
private theorem part21_393 : total row21 393 = 690982381904911045 := by
  rw [show 393 = 390 + 3 by rfl, total_add, part21_390, sum21_390]

private theorem sum21_393 : block row21 393 3 = 1454016566482431 := by decide +kernel
private theorem part21_396 : total row21 396 = 692436398471393476 := by
  rw [show 396 = 393 + 3 by rfl, total_add, part21_393, sum21_393]

private theorem sum21_396 : block row21 396 3 = 1323681457058800 := by decide +kernel
private theorem part21_399 : total row21 399 = 693760079928452276 := by
  rw [show 399 = 396 + 3 by rfl, total_add, part21_396, sum21_396]

private theorem sum21_399 : block row21 399 3 = 1191635586442776 := by decide +kernel
private theorem part21_402 : total row21 402 = 694951715514895052 := by
  rw [show 402 = 399 + 3 by rfl, total_add, part21_399, sum21_399]

private theorem sum21_402 : block row21 402 3 = 1056497319131148 := by decide +kernel
private theorem part21_405 : total row21 405 = 696008212834026200 := by
  rw [show 405 = 402 + 3 by rfl, total_add, part21_402, sum21_402]

private theorem sum21_405 : block row21 405 3 = 920044340668839 := by decide +kernel
private theorem part21_408 : total row21 408 = 696928257174695039 := by
  rw [show 408 = 405 + 3 by rfl, total_add, part21_405, sum21_405]

private theorem sum21_408 : block row21 408 3 = 780688193923390 := by decide +kernel
private theorem part21_411 : total row21 411 = 697708945368618429 := by
  rw [show 411 = 408 + 3 by rfl, total_add, part21_408, sum21_408]

private theorem sum21_411 : block row21 411 3 = 640569544431587 := by decide +kernel
private theorem part21_414 : total row21 414 = 698349514913050016 := by
  rw [show 414 = 411 + 3 by rfl, total_add, part21_411, sum21_411]

private theorem sum21_414 : block row21 414 3 = 498117451258595 := by decide +kernel
private theorem part21_417 : total row21 417 = 698847632364308611 := by
  rw [show 417 = 414 + 3 by rfl, total_add, part21_414, sum21_414]

private theorem sum21_417 : block row21 417 3 = 352023223710822 := by decide +kernel
private theorem part21_420 : total row21 420 = 699199655588019433 := by
  rw [show 420 = 417 + 3 by rfl, total_add, part21_417, sum21_417]

private theorem sum21_420 : block row21 420 3 = 205236992881012 := by decide +kernel
private theorem part21_423 : total row21 423 = 699404892580900445 := by
  rw [show 423 = 420 + 3 by rfl, total_add, part21_420, sum21_420]

private theorem sum21_423 : block row21 423 3 = 55021904364267 := by decide +kernel
private theorem part21_426 : total row21 426 = 699459914485264712 := by
  rw [show 426 = 423 + 3 by rfl, total_add, part21_423, sum21_423]

private theorem sum21_426 : block row21 426 24 = 0 := by decide +kernel
private theorem part21_450 : total row21 450 = 699459914485264712 := by
  rw [show 450 = 426 + 24 by rfl, total_add, part21_426, sum21_426]

private theorem sum21_450 : block row21 450 24 = 0 := by decide +kernel
private theorem part21_474 : total row21 474 = 699459914485264712 := by
  rw [show 474 = 450 + 24 by rfl, total_add, part21_450, sum21_450]

private theorem sum21_474 : block row21 474 13 = 0 := by decide +kernel
private theorem part21_487 : total row21 487 = 699459914485264712 := by
  rw [show 487 = 474 + 13 by rfl, total_add, part21_474, sum21_474]

theorem total21 : total row21 487 = 699459914485264712 := part21_487

def row31 : BoxRow := #[
  (109,60), (164,90), (429,90), (484,120), (539,150), (594,180), (649,210), (704,240),
  (759,270), (814,300), (869,330), (924,360), (1189,360), (1244,390), (1299,420), (1354,450),
  (1409,480), (1464,510), (1519,540), (1574,570), (1629,600), (1894,600), (1949,630), (2004,660),
  (2059,690), (2114,720), (2169,750), (2224,780), (2279,810), (2334,840), (2599,840), (2654,870),
  (2709,900), (2764,930), (2819,960), (2874,990), (2929,1020), (2984,1050), (3249,1050), (3304,1080),
  (3359,1110), (3414,1140), (3469,1170), (3524,1200), (3579,1230), (3634,1260), (3689,1290), (3954,1290),
  (4009,1320), (4064,1350), (4119,1380), (4174,1410), (4229,1440), (4284,1470), (4339,1500), (4394,1530),
  (4659,1530), (4714,1560), (4769,1590), (4824,1620), (4879,1650), (4934,1680), (4989,1710), (5044,1740),
  (5099,1770), (5364,1770), (5419,1800), (5474,1830), (5529,1860), (5584,1890), (5639,1920), (5694,1950),
  (5749,1980), (5804,2010), (6069,2010), (6124,2040), (6179,2070), (6234,2100), (6289,2130), (6344,2160),
  (6399,2190), (6454,2220), (6509,2250), (6774,2250), (6829,2280), (6884,2310), (6939,2340), (6994,2370),
  (7049,2400), (7104,2430), (7159,2460), (7214,2490), (7479,2490), (7534,2520), (7589,2550), (7644,2580),
  (7699,2610), (7754,2640), (7809,2670), (7864,2700), (7919,2730), (8184,2730), (8239,2760), (8294,2790),
  (8349,2820), (8404,2850), (8459,2880), (8514,2910), (8569,2940), (8624,2970), (8889,2970), (8944,3000),
  (8999,3030), (9054,3060), (9109,3090), (9164,3120), (9219,3150), (9274,3180), (9329,3210), (9594,3210),
  (9649,3240), (9704,3270), (9759,3300), (9814,3330), (9869,3360), (9924,3390), (9979,3420), (10034,3450),
  (10299,3450), (10354,3480), (10409,3510), (10464,3540), (10519,3570), (10574,3600), (10629,3630), (10684,3660),
  (10739,3690), (11004,3690), (11059,3720), (11114,3750), (11169,3780), (11224,3810), (11279,3840), (11334,3870),
  (11389,3900), (11444,3930), (11709,3930), (11764,3960), (11819,3990), (11874,4020), (11929,4050), (11984,4080),
  (12039,4110), (12094,4140), (12149,4170), (12414,4170), (12469,4200), (12524,4230), (12579,4260), (12634,4290),
  (12689,4320), (12744,4350), (12799,4380), (12854,4410), (13119,4410), (13174,4440), (13229,4470), (13284,4500),
  (13339,4530), (13394,4560), (13449,4590), (13504,4620), (13559,4650), (13824,4650), (13879,4680), (13934,4710),
  (13989,4740), (14114,4770), (14239,4800), (14364,4830), (14279,4890), (14404,4920), (14529,4950), (14654,4980),
  (14779,5010), (14904,5040), (15029,5070), (15154,5100), (15069,5160), (15194,5190), (15319,5220), (15444,5250),
  (15569,5280), (15694,5310), (15819,5340), (15944,5370), (15859,5430), (15984,5460), (16109,5490), (16234,5520),
  (16359,5550), (16484,5580), (16609,5610), (16734,5640), (16649,5700), (16774,5730), (16899,5760), (17024,5790),
  (17149,5820), (17274,5850), (17399,5880), (17524,5910), (17439,5970), (17564,6000), (17689,6030), (17814,6060),
  (17939,6090), (18064,6120), (18189,6150), (18314,6180), (18439,6210), (18354,6270), (18479,6300), (18604,6330),
  (18729,6360), (18854,6390), (18979,6420), (19104,6450), (19229,6480), (19144,6540), (19269,6570), (19394,6600),
  (19519,6630), (19644,6660), (19769,6690), (19894,6720), (20019,6750), (19934,6810), (20059,6840), (20184,6870),
  (20309,6900), (20434,6930), (20559,6960), (20684,6990), (20809,7020), (20724,7080), (20849,7110), (20974,7140),
  (21099,7170), (21224,7200), (21349,7230), (21474,7260), (21599,7290), (21514,7350), (21639,7380), (21764,7410),
  (21889,7440), (22014,7470), (22139,7500), (22264,7530), (22389,7560), (22304,7620), (22429,7650), (22554,7680),
  (22679,7710), (22804,7740), (22929,7770), (23054,7800), (23179,7830), (23094,7890), (23219,7920), (23344,7950),
  (23469,7980), (23594,8010), (23719,8040), (23844,8070), (23969,8100), (24094,8130), (24009,8190), (24134,8220),
  (24259,8250), (24384,8280), (24509,8310), (24634,8340), (24759,8370), (24884,8400), (24799,8460), (24924,8490),
  (25049,8520), (25174,8550), (25299,8580), (25424,8610), (25549,8640), (25674,8670), (25589,8730), (25714,8760),
  (25839,8790), (25964,8820), (26089,8850), (26214,8880), (26339,8910), (26464,8940), (26379,9000), (26504,9030),
  (26629,9060), (26754,9090), (26879,9120), (27004,9150), (27129,9180), (27254,9210), (27169,9270), (27294,9300),
  (27419,9330), (27544,9360), (27669,9390), (27794,9420), (27919,9450), (28044,9480), (27959,9540), (28084,9570),
  (28209,9600), (28334,9630), (28459,9660), (28584,9690), (28709,9720), (28834,9750), (28749,9810), (28874,9840),
  (28999,9870), (29124,9900), (29249,9930), (29374,9960), (29499,9990), (29624,10020), (29539,10080), (29664,10110),
  (29789,10140), (29914,10170), (30039,10200), (30164,10230), (30289,10260), (30414,10290), (30539,10320), (30454,10380),
  (30579,10410), (30704,10440), (30829,10470), (30954,10500), (30869,10560), (30994,10590), (31119,10620), (31244,10650),
  (31369,10680), (31284,10740), (31409,10770), (31530,10800), (31441,10860), (31562,10890), (31683,10920), (31594,10980),
  (31715,11010), (31836,11040), (31747,11100), (31868,11130), (31989,11160), (31900,11220), (32021,11250), (31932,11310),
  (32053,11340), (31964,11400), (32085,11430), (31996,11490), (32117,11520), (32028,11580), (32149,11610), (32060,11670),
  (31971,11730), (32092,11760), (32003,11820), (32124,11850), (32035,11910), (32156,11940), (32067,12000), (31978,12060),
  (32099,12090), (32010,12150), (32131,12180), (32042,12240), (32160,12270), (32074,12330), (31985,12390), (32106,12420),
  (32017,12480), (32138,12510), (32049,12570), (32160,12600), (32081,12660), (31992,12720), (32113,12750), (32024,12810),
  (32145,12840), (32056,12900), (32160,12930), (32088,12990), (31999,13050), (32120,13080), (32031,13140), (32152,13170),
  (32063,13230), (31974,13290), (32095,13320), (32006,13380), (32127,13410), (32038,13470), (32159,13500), (32070,13560),
  (31981,13620), (32102,13650), (32013,13710), (32134,13740), (32045,13800), (32160,13830), (32077,13890)]
private theorem part31_0 : total row31 0 = 43960872546587290 := rfl
private theorem sum31_0 : block row31 0 24 = 45872138517206185 := by decide +kernel
private theorem part31_24 : total row31 24 = 89833011063793475 := by
  rw [show 24 = 0 + 24 by rfl, total_add, part31_0, sum31_0]

private theorem sum31_24 : block row31 24 24 = 45870202407619695 := by decide +kernel
private theorem part31_48 : total row31 48 = 135703213471413170 := by
  rw [show 48 = 24 + 24 by rfl, total_add, part31_24, sum31_24]

private theorem sum31_48 : block row31 48 24 = 45859268840215430 := by decide +kernel
private theorem part31_72 : total row31 72 = 181562482311628600 := by
  rw [show 72 = 48 + 24 by rfl, total_add, part31_48, sum31_48]

private theorem sum31_72 : block row31 72 24 = 45825585948533090 := by decide +kernel
private theorem part31_96 : total row31 96 = 227388068260161690 := by
  rw [show 96 = 72 + 24 by rfl, total_add, part31_72, sum31_72]

private theorem sum31_96 : block row31 96 24 = 45748744123802600 := by decide +kernel
private theorem part31_120 : total row31 120 = 273136812383964290 := by
  rw [show 120 = 96 + 24 by rfl, total_add, part31_96, sum31_96]

private theorem sum31_120 : block row31 120 24 = 45601679400055510 := by decide +kernel
private theorem part31_144 : total row31 144 = 318738491784019800 := by
  rw [show 144 = 120 + 24 by rfl, total_add, part31_120, sum31_120]

private theorem sum31_144 : block row31 144 24 = 45350679094095170 := by decide +kernel
private theorem part31_168 : total row31 168 = 364089170878114970 := by
  rw [show 168 = 144 + 24 by rfl, total_add, part31_144, sum31_144]

private theorem sum31_168 : block row31 168 24 = 44925131880675080 := by decide +kernel
private theorem part31_192 : total row31 192 = 409014302758790050 := by
  rw [show 192 = 168 + 24 by rfl, total_add, part31_168, sum31_168]

private theorem sum31_192 : block row31 192 24 = 44138958000348090 := by decide +kernel
private theorem part31_216 : total row31 216 = 453153260759138140 := by
  rw [show 216 = 192 + 24 by rfl, total_add, part31_192, sum31_192]

private theorem sum31_216 : block row31 216 24 = 42925653645651930 := by decide +kernel
private theorem part31_240 : total row31 240 = 496078914404790070 := by
  rw [show 240 = 216 + 24 by rfl, total_add, part31_216, sum31_216]

private theorem sum31_240 : block row31 240 24 = 41164184635164795 := by decide +kernel
private theorem part31_264 : total row31 264 = 537243099039954865 := by
  rw [show 264 = 240 + 24 by rfl, total_add, part31_240, sum31_240]

private theorem sum31_264 : block row31 264 24 = 38709816344210985 := by decide +kernel
private theorem part31_288 : total row31 288 = 575952915384165850 := by
  rw [show 288 = 264 + 24 by rfl, total_add, part31_264, sum31_264]

private theorem sum31_288 : block row31 288 24 = 35400812637529575 := by decide +kernel
private theorem part31_312 : total row31 312 = 611353728021695425 := by
  rw [show 312 = 288 + 24 by rfl, total_add, part31_288, sum31_288]

private theorem sum31_312 : block row31 312 3 = 4143027483845520 := by decide +kernel
private theorem part31_315 : total row31 315 = 615496755505540945 := by
  rw [show 315 = 312 + 3 by rfl, total_add, part31_312, sum31_312]

private theorem sum31_315 : block row31 315 3 = 4073211396436155 := by decide +kernel
private theorem part31_318 : total row31 318 = 619569966901977100 := by
  rw [show 318 = 315 + 3 by rfl, total_add, part31_315, sum31_315]

private theorem sum31_318 : block row31 318 3 = 4001117689988490 := by decide +kernel
private theorem part31_321 : total row31 321 = 623571084591965590 := by
  rw [show 321 = 318 + 3 by rfl, total_add, part31_318, sum31_318]

private theorem sum31_321 : block row31 321 3 = 3926686224319500 := by decide +kernel
private theorem part31_324 : total row31 324 = 627497770816285090 := by
  rw [show 324 = 321 + 3 by rfl, total_add, part31_321, sum31_321]

private theorem sum31_324 : block row31 324 3 = 3849910390169810 := by decide +kernel
private theorem part31_327 : total row31 327 = 631347681206454900 := by
  rw [show 327 = 324 + 3 by rfl, total_add, part31_324, sum31_324]

private theorem sum31_327 : block row31 327 3 = 3770688388226370 := by decide +kernel
private theorem part31_330 : total row31 330 = 635118369594681270 := by
  rw [show 330 = 327 + 3 by rfl, total_add, part31_327, sum31_327]

private theorem sum31_330 : block row31 330 3 = 3688999809053730 := by decide +kernel
private theorem part31_333 : total row31 333 = 638807369403735000 := by
  rw [show 333 = 330 + 3 by rfl, total_add, part31_330, sum31_330]

private theorem sum31_333 : block row31 333 3 = 3604809649902190 := by decide +kernel
private theorem part31_336 : total row31 336 = 642412179053637190 := by
  rw [show 336 = 333 + 3 by rfl, total_add, part31_333, sum31_333]

private theorem sum31_336 : block row31 336 3 = 3518011177579500 := by decide +kernel
private theorem part31_339 : total row31 339 = 645930190231216690 := by
  rw [show 339 = 336 + 3 by rfl, total_add, part31_336, sum31_336]

private theorem sum31_339 : block row31 339 3 = 3428608681394233 := by decide +kernel
private theorem part31_342 : total row31 342 = 649358798912610923 := by
  rw [show 342 = 339 + 3 by rfl, total_add, part31_339, sum31_339]

private theorem sum31_342 : block row31 342 3 = 3336537246916584 := by decide +kernel
private theorem part31_345 : total row31 345 = 652695336159527507 := by
  rw [show 345 = 342 + 3 by rfl, total_add, part31_342, sum31_342]

private theorem sum31_345 : block row31 345 3 = 3241747242900963 := by decide +kernel
private theorem part31_348 : total row31 348 = 655937083402428470 := by
  rw [show 348 = 345 + 3 by rfl, total_add, part31_345, sum31_345]

private theorem sum31_348 : block row31 348 3 = 3144290605636211 := by decide +kernel
private theorem part31_351 : total row31 351 = 659081374008064681 := by
  rw [show 351 = 348 + 3 by rfl, total_add, part31_348, sum31_348]

private theorem sum31_351 : block row31 351 3 = 3044160142603866 := by decide +kernel
private theorem part31_354 : total row31 354 = 662125534150668547 := by
  rw [show 354 = 351 + 3 by rfl, total_add, part31_351, sum31_351]

private theorem sum31_354 : block row31 354 3 = 2941805998782150 := by decide +kernel
private theorem part31_357 : total row31 357 = 665067340149450697 := by
  rw [show 357 = 354 + 3 by rfl, total_add, part31_354, sum31_354]

private theorem sum31_357 : block row31 357 3 = 2837717503219938 := by decide +kernel
private theorem part31_360 : total row31 360 = 667905057652670635 := by
  rw [show 360 = 357 + 3 by rfl, total_add, part31_357, sum31_357]

private theorem sum31_360 : block row31 360 3 = 2731112262233368 := by decide +kernel
private theorem part31_363 : total row31 363 = 670636169914904003 := by
  rw [show 363 = 360 + 3 by rfl, total_add, part31_360, sum31_360]

private theorem sum31_363 : block row31 363 3 = 2622019536004833 := by decide +kernel
private theorem part31_366 : total row31 366 = 673258189450908836 := by
  rw [show 366 = 363 + 3 by rfl, total_add, part31_363, sum31_363]

private theorem sum31_366 : block row31 366 3 = 2510444669044533 := by decide +kernel
private theorem part31_369 : total row31 369 = 675768634119953369 := by
  rw [show 369 = 366 + 3 by rfl, total_add, part31_366, sum31_366]

private theorem sum31_369 : block row31 369 3 = 2396457729587185 := by decide +kernel
private theorem part31_372 : total row31 372 = 678165091849540554 := by
  rw [show 372 = 369 + 3 by rfl, total_add, part31_369, sum31_369]

private theorem sum31_372 : block row31 372 3 = 2279996899451319 := by decide +kernel
private theorem part31_375 : total row31 375 = 680445088748991873 := by
  rw [show 375 = 372 + 3 by rfl, total_add, part31_372, sum31_372]

private theorem sum31_375 : block row31 375 3 = 2161390091058225 := by decide +kernel
private theorem part31_378 : total row31 378 = 682606478840050098 := by
  rw [show 378 = 375 + 3 by rfl, total_add, part31_375, sum31_375]

private theorem sum31_378 : block row31 378 3 = 2040304695039599 := by decide +kernel
private theorem part31_381 : total row31 381 = 684646783535089697 := by
  rw [show 381 = 378 + 3 by rfl, total_add, part31_378, sum31_378]

private theorem sum31_381 : block row31 381 3 = 1916898814737206 := by decide +kernel
private theorem part31_384 : total row31 384 = 686563682349826903 := by
  rw [show 384 = 381 + 3 by rfl, total_add, part31_381, sum31_381]

private theorem sum31_384 : block row31 384 3 = 1791022640039057 := by decide +kernel
private theorem part31_387 : total row31 387 = 688354704989865960 := by
  rw [show 387 = 384 + 3 by rfl, total_add, part31_384, sum31_384]

private theorem sum31_387 : block row31 387 3 = 1662961325176534 := by decide +kernel
private theorem part31_390 : total row31 390 = 690017666315042494 := by
  rw [show 390 = 387 + 3 by rfl, total_add, part31_387, sum31_387]

private theorem sum31_390 : block row31 390 3 = 1532874883175237 := by decide +kernel
private theorem part31_393 : total row31 393 = 691550541198217731 := by
  rw [show 393 = 390 + 3 by rfl, total_add, part31_390, sum31_390]

private theorem sum31_393 : block row31 393 3 = 1399808119539894 := by decide +kernel
private theorem part31_396 : total row31 396 = 692950349317757625 := by
  rw [show 396 = 393 + 3 by rfl, total_add, part31_393, sum31_393]

private theorem sum31_396 : block row31 396 3 = 1264774272346195 := by decide +kernel
private theorem part31_399 : total row31 399 = 694215123590103820 := by
  rw [show 399 = 396 + 3 by rfl, total_add, part31_396, sum31_396]

private theorem sum31_399 : block row31 399 3 = 1127174416171217 := by decide +kernel
private theorem part31_402 : total row31 402 = 695342298006275037 := by
  rw [show 402 = 399 + 3 by rfl, total_add, part31_399, sum31_399]

private theorem sum31_402 : block row31 402 3 = 988129268306507 := by decide +kernel
private theorem part31_405 : total row31 405 = 696330427274581544 := by
  rw [show 405 = 402 + 3 by rfl, total_add, part31_402, sum31_402]

private theorem sum31_405 : block row31 405 3 = 844899916837420 := by decide +kernel
private theorem part31_408 : total row31 408 = 697175327191418964 := by
  rw [show 408 = 405 + 3 by rfl, total_add, part31_405, sum31_405]

private theorem sum31_408 : block row31 408 3 = 701389186802143 := by decide +kernel
private theorem part31_411 : total row31 411 = 697876716378221107 := by
  rw [show 411 = 408 + 3 by rfl, total_add, part31_408, sum31_408]

private theorem sum31_411 : block row31 411 3 = 554562393794040 := by decide +kernel
private theorem part31_414 : total row31 414 = 698431278772015147 := by
  rw [show 414 = 411 + 3 by rfl, total_add, part31_411, sum31_411]

private theorem sum31_414 : block row31 414 3 = 405568176229971 := by decide +kernel
private theorem part31_417 : total row31 417 = 698836846948245118 := by
  rw [show 417 = 414 + 3 by rfl, total_add, part31_414, sum31_414]

private theorem sum31_417 : block row31 417 3 = 254258836221798 := by decide +kernel
private theorem part31_420 : total row31 420 = 699091105784466916 := by
  rw [show 420 = 417 + 3 by rfl, total_add, part31_417, sum31_417]

private theorem sum31_420 : block row31 420 3 = 101214855308684 := by decide +kernel
private theorem part31_423 : total row31 423 = 699192320639775600 := by
  rw [show 423 = 420 + 3 by rfl, total_add, part31_420, sum31_420]

private theorem sum31_423 : block row31 423 24 = 0 := by decide +kernel
private theorem part31_447 : total row31 447 = 699192320639775600 := by
  rw [show 447 = 423 + 24 by rfl, total_add, part31_423, sum31_423]

private theorem sum31_447 : block row31 447 24 = 0 := by decide +kernel
private theorem part31_471 : total row31 471 = 699192320639775600 := by
  rw [show 471 = 447 + 24 by rfl, total_add, part31_447, sum31_447]

private theorem sum31_471 : block row31 471 16 = 0 := by decide +kernel
private theorem part31_487 : total row31 487 = 699192320639775600 := by
  rw [show 487 = 471 + 16 by rfl, total_add, part31_471, sum31_471]

theorem total31 : total row31 487 = 699192320639775600 := part31_487

def row36 : BoxRow := #[
  (99,60), (149,90), (409,90), (459,120), (509,150), (559,180), (609,210), (659,240),
  (709,270), (759,300), (1019,300), (1069,330), (1119,360), (1169,390), (1219,420), (1269,450),
  (1319,480), (1369,510), (1629,510), (1679,540), (1729,570), (1779,600), (1829,630), (1879,660),
  (1929,690), (2189,690), (2239,720), (2289,750), (2339,780), (2389,810), (2439,840), (2489,870),
  (2539,900), (2799,900), (2849,930), (2899,960), (2949,990), (2999,1020), (3049,1050), (3099,1080),
  (3149,1110), (3409,1110), (3459,1140), (3509,1170), (3559,1200), (3609,1230), (3659,1260), (3709,1290),
  (3759,1320), (4019,1320), (4069,1350), (4119,1380), (4169,1410), (4219,1440), (4269,1470), (4319,1500),
  (4369,1530), (4629,1530), (4679,1560), (4729,1590), (4779,1620), (4829,1650), (4879,1680), (4929,1710),
  (5189,1710), (5239,1740), (5289,1770), (5339,1800), (5389,1830), (5439,1860), (5489,1890), (5539,1920),
  (5799,1920), (5849,1950), (5899,1980), (5949,2010), (5999,2040), (6049,2070), (6099,2100), (6149,2130),
  (6409,2130), (6459,2160), (6509,2190), (6559,2220), (6609,2250), (6659,2280), (6709,2310), (6759,2340),
  (7019,2340), (7069,2370), (7119,2400), (7169,2430), (7219,2460), (7269,2490), (7319,2520), (7369,2550),
  (7629,2550), (7679,2580), (7729,2610), (7779,2640), (7829,2670), (7879,2700), (7929,2730), (8189,2730),
  (8239,2760), (8289,2790), (8339,2820), (8389,2850), (8439,2880), (8489,2910), (8539,2940), (8799,2940),
  (8849,2970), (8899,3000), (8949,3030), (8999,3060), (9049,3090), (9099,3120), (9149,3150), (9409,3150),
  (9459,3180), (9509,3210), (9559,3240), (9609,3270), (9659,3300), (9709,3330), (9759,3360), (10019,3360),
  (10069,3390), (10119,3420), (10169,3450), (10219,3480), (10269,3510), (10319,3540), (10579,3540), (10629,3570),
  (10679,3600), (10729,3630), (10779,3660), (10829,3690), (10879,3720), (10929,3750), (11189,3750), (11239,3780),
  (11289,3810), (11339,3840), (11389,3870), (11439,3900), (11489,3930), (11539,3960), (11799,3960), (11849,3990),
  (11899,4020), (11949,4050), (11999,4080), (12049,4110), (12099,4140), (12149,4170), (12409,4170), (12459,4200),
  (12509,4230), (12559,4260), (12609,4290), (12659,4320), (12709,4350), (12759,4380), (13019,4380), (13069,4410),
  (13119,4440), (13169,4470), (13219,4500), (13269,4530), (13319,4560), (13579,4560), (13629,4590), (13679,4620),
  (13729,4650), (13859,4680), (13989,4710), (13909,4770), (14039,4800), (14169,4830), (14299,4860), (14429,4890),
  (14559,4920), (14689,4950), (14819,4980), (14739,5040), (14869,5070), (14999,5100), (15129,5130), (15259,5160),
  (15389,5190), (15519,5220), (15439,5280), (15569,5310), (15699,5340), (15829,5370), (15959,5400), (16089,5430),
  (16219,5460), (16139,5520), (16269,5550), (16399,5580), (16529,5610), (16659,5640), (16789,5670), (16919,5700),
  (16839,5760), (16969,5790), (17099,5820), (17229,5850), (17359,5880), (17489,5910), (17619,5940), (17539,6000),
  (17669,6030), (17799,6060), (17929,6090), (18059,6120), (18189,6150), (18319,6180), (18239,6240), (18369,6270),
  (18499,6300), (18629,6330), (18759,6360), (18889,6390), (19019,6420), (18939,6480), (19069,6510), (19199,6540),
  (19329,6570), (19459,6600), (19589,6630), (19719,6660), (19849,6690), (19769,6750), (19899,6780), (20029,6810),
  (20159,6840), (20289,6870), (20419,6900), (20549,6930), (20469,6990), (20599,7020), (20729,7050), (20859,7080),
  (20989,7110), (21119,7140), (21249,7170), (21169,7230), (21299,7260), (21429,7290), (21559,7320), (21689,7350),
  (21819,7380), (21949,7410), (21869,7470), (21999,7500), (22129,7530), (22259,7560), (22389,7590), (22519,7620),
  (22649,7650), (22569,7710), (22699,7740), (22829,7770), (22959,7800), (23089,7830), (23219,7860), (23349,7890),
  (23269,7950), (23399,7980), (23529,8010), (23659,8040), (23789,8070), (23919,8100), (24049,8130), (24179,8160),
  (24099,8220), (24229,8250), (24359,8280), (24489,8310), (24619,8340), (24749,8370), (24879,8400), (24799,8460),
  (24929,8490), (25059,8520), (25189,8550), (25319,8580), (25449,8610), (25579,8640), (25499,8700), (25629,8730),
  (25759,8760), (25889,8790), (26019,8820), (26149,8850), (26279,8880), (26199,8940), (26329,8970), (26459,9000),
  (26589,9030), (26719,9060), (26849,9090), (26979,9120), (26899,9180), (27029,9210), (27159,9240), (27289,9270),
  (27419,9300), (27549,9330), (27679,9360), (27599,9420), (27729,9450), (27859,9480), (27989,9510), (28119,9540),
  (28249,9570), (28379,9600), (28509,9630), (28429,9690), (28559,9720), (28689,9750), (28819,9780), (28949,9810),
  (29079,9840), (29209,9870), (29129,9930), (29259,9960), (29389,9990), (29519,10020), (29649,10050), (29779,10080),
  (29909,10110), (29829,10170), (29959,10200), (30089,10230), (30219,10260), (30349,10290), (30479,10320), (30609,10350),
  (30529,10410), (30659,10440), (30789,10470), (30919,10500), (31049,10530), (30969,10590), (31099,10620), (31229,10650),
  (31359,10680), (31279,10740), (31409,10770), (31535,10800), (31451,10860), (31577,10890), (31703,10920), (31619,10980),
  (31745,11010), (31871,11040), (31787,11100), (31913,11130), (31829,11190), (31955,11220), (31871,11280), (31997,11310),
  (32123,11340), (32039,11400), (31955,11460), (32081,11490), (31997,11550), (32123,11580), (32039,11640), (31955,11700),
  (32081,11730), (31997,11790), (32123,11820), (32039,11880), (32160,11910), (32081,11970), (31997,12030), (32123,12060),
  (32039,12120), (32160,12150), (32081,12210), (31997,12270), (32123,12300), (32039,12360), (32160,12390), (32081,12450),
  (31997,12510), (32123,12540), (32039,12600), (32160,12630), (32081,12690), (31997,12750), (32123,12780), (32039,12840),
  (32160,12870), (32081,12930), (31997,12990), (32123,13020), (32039,13080), (32160,13110), (32081,13170), (31997,13230),
  (32123,13260), (32039,13320), (32160,13350), (32081,13410), (31997,13470), (32123,13500), (32039,13560), (32160,13590),
  (32081,13650), (31997,13710), (32123,13740), (32039,13800), (32160,13830), (32081,13890)]
private theorem part36_0 : total row36 0 = 43960872546587290 := rfl
private theorem sum36_0 : block row36 0 24 = 45872144059616930 := by decide +kernel
private theorem part36_24 : total row36 24 = 89833016606204220 := by
  rw [show 24 = 0 + 24 by rfl, total_add, part36_0, sum36_0]

private theorem sum36_24 : block row36 24 24 = 45870349628404820 := by decide +kernel
private theorem part36_48 : total row36 48 = 135703366234609040 := by
  rw [show 48 = 24 + 24 by rfl, total_add, part36_24, sum36_24]

private theorem sum36_48 : block row36 48 24 = 45860217509426060 := by decide +kernel
private theorem part36_72 : total row36 72 = 181563583744035100 := by
  rw [show 72 = 48 + 24 by rfl, total_add, part36_48, sum36_48]

private theorem sum36_72 : block row36 72 24 = 45829003087998950 := by decide +kernel
private theorem part36_96 : total row36 96 = 227392586832034050 := by
  rw [show 96 = 72 + 24 by rfl, total_add, part36_72, sum36_72]

private theorem sum36_96 : block row36 96 24 = 45757794672696215 := by decide +kernel
private theorem part36_120 : total row36 120 = 273150381504730265 := by
  rw [show 120 = 96 + 24 by rfl, total_add, part36_96, sum36_96]

private theorem sum36_120 : block row36 120 24 = 45621514413313980 := by decide +kernel
private theorem part36_144 : total row36 144 = 318771895918044245 := by
  rw [show 144 = 120 + 24 by rfl, total_add, part36_120, sum36_120]

private theorem sum36_144 : block row36 144 24 = 45388916981116895 := by decide +kernel
private theorem part36_168 : total row36 168 = 364160812899161140 := by
  rw [show 168 = 144 + 24 by rfl, total_add, part36_144, sum36_144]

private theorem sum36_168 : block row36 168 24 = 44989839156443910 := by decide +kernel
private theorem part36_192 : total row36 192 = 409150652055605050 := by
  rw [show 192 = 168 + 24 by rfl, total_add, part36_168, sum36_168]

private theorem sum36_192 : block row36 192 24 = 44228654502226325 := by decide +kernel
private theorem part36_216 : total row36 216 = 453379306557831375 := by
  rw [show 216 = 192 + 24 by rfl, total_add, part36_192, sum36_192]

private theorem sum36_216 : block row36 216 24 = 43038526485767985 := by decide +kernel
private theorem part36_240 : total row36 240 = 496417833043599360 := by
  rw [show 240 = 216 + 24 by rfl, total_add, part36_216, sum36_216]

private theorem sum36_240 : block row36 240 24 = 41294668803492595 := by decide +kernel
private theorem part36_264 : total row36 264 = 537712501847091955 := by
  rw [show 264 = 240 + 24 by rfl, total_add, part36_240, sum36_240]

private theorem sum36_264 : block row36 264 24 = 38847045054378105 := by decide +kernel
private theorem part36_288 : total row36 288 = 576559546901470060 := by
  rw [show 288 = 264 + 24 by rfl, total_add, part36_264, sum36_264]

private theorem sum36_288 : block row36 288 24 = 35527540414922290 := by decide +kernel
private theorem part36_312 : total row36 312 = 612087087316392350 := by
  rw [show 312 = 288 + 24 by rfl, total_add, part36_288, sum36_288]

private theorem sum36_312 : block row36 312 3 = 4156997887512010 := by decide +kernel
private theorem part36_315 : total row36 315 = 616244085203904360 := by
  rw [show 315 = 312 + 3 by rfl, total_add, part36_312, sum36_312]

private theorem sum36_315 : block row36 315 3 = 4086586169678200 := by decide +kernel
private theorem part36_318 : total row36 318 = 620330671373582560 := by
  rw [show 318 = 315 + 3 by rfl, total_add, part36_315, sum36_315]

private theorem sum36_318 : block row36 318 3 = 4013823817201765 := by decide +kernel
private theorem part36_321 : total row36 321 = 624344495190784325 := by
  rw [show 321 = 318 + 3 by rfl, total_add, part36_318, sum36_318]

private theorem sum36_321 : block row36 321 3 = 3938705151603455 := by decide +kernel
private theorem part36_324 : total row36 324 = 628283200342387780 := by
  rw [show 324 = 321 + 3 by rfl, total_add, part36_321, sum36_321]

private theorem sum36_324 : block row36 324 3 = 3861121090181395 := by decide +kernel
private theorem part36_327 : total row36 327 = 632144321432569175 := by
  rw [show 327 = 324 + 3 by rfl, total_add, part36_324, sum36_324]

private theorem sum36_327 : block row36 327 3 = 3781076145575485 := by decide +kernel
private theorem part36_330 : total row36 330 = 635925397578144660 := by
  rw [show 330 = 327 + 3 by rfl, total_add, part36_327, sum36_327]

private theorem sum36_330 : block row36 330 3 = 3698476277164525 := by decide +kernel
private theorem part36_333 : total row36 333 = 639623873855309185 := by
  rw [show 333 = 330 + 3 by rfl, total_add, part36_330, sum36_330]

private theorem sum36_333 : block row36 333 3 = 3613284530578090 := by decide +kernel
private theorem part36_336 : total row36 336 = 643237158385887275 := by
  rw [show 336 = 333 + 3 by rfl, total_add, part36_333, sum36_333]

private theorem sum36_336 : block row36 336 3 = 3525462954629255 := by decide +kernel
private theorem part36_339 : total row36 339 = 646762621340516530 := by
  rw [show 339 = 336 + 3 by rfl, total_add, part36_336, sum36_336]

private theorem sum36_339 : block row36 339 3 = 3434912753856815 := by decide +kernel
private theorem part36_342 : total row36 342 = 650197534094373345 := by
  rw [show 342 = 339 + 3 by rfl, total_add, part36_339, sum36_339]

private theorem sum36_342 : block row36 342 3 = 3341643698087816 := by decide +kernel
private theorem part36_345 : total row36 345 = 653539177792461161 := by
  rw [show 345 = 342 + 3 by rfl, total_add, part36_342, sum36_342]

private theorem sum36_345 : block row36 345 3 = 3245566570910544 := by decide +kernel
private theorem part36_348 : total row36 348 = 656784744363371705 := by
  rw [show 348 = 345 + 3 by rfl, total_add, part36_345, sum36_345]

private theorem sum36_348 : block row36 348 3 = 3146743946640846 := by decide +kernel
private theorem part36_351 : total row36 351 = 659931488310012551 := by
  rw [show 351 = 348 + 3 by rfl, total_add, part36_348, sum36_348]

private theorem sum36_351 : block row36 351 3 = 3045164166398271 := by decide +kernel
private theorem part36_354 : total row36 354 = 662976652476410822 := by
  rw [show 354 = 351 + 3 by rfl, total_add, part36_351, sum36_351]

private theorem sum36_354 : block row36 354 3 = 2941284566263074 := by decide +kernel
private theorem part36_357 : total row36 357 = 665917937042673896 := by
  rw [show 357 = 354 + 3 by rfl, total_add, part36_354, sum36_354]

private theorem sum36_357 : block row36 357 3 = 2835591287206944 := by decide +kernel
private theorem part36_360 : total row36 360 = 668753528329880840 := by
  rw [show 360 = 357 + 3 by rfl, total_add, part36_357, sum36_357]

private theorem sum36_360 : block row36 360 3 = 2727310403428591 := by decide +kernel
private theorem part36_363 : total row36 363 = 671480838733309431 := by
  rw [show 363 = 360 + 3 by rfl, total_add, part36_360, sum36_360]

private theorem sum36_363 : block row36 363 3 = 2616452822722248 := by decide +kernel
private theorem part36_366 : total row36 366 = 674097291556031679 := by
  rw [show 366 = 363 + 3 by rfl, total_add, part36_363, sum36_363]

private theorem sum36_366 : block row36 366 3 = 2503070107039388 := by decide +kernel
private theorem part36_369 : total row36 369 = 676600361663071067 := by
  rw [show 369 = 366 + 3 by rfl, total_add, part36_366, sum36_366]

private theorem sum36_369 : block row36 369 3 = 2387160382310897 := by decide +kernel
private theorem part36_372 : total row36 372 = 678987522045381964 := by
  rw [show 372 = 369 + 3 by rfl, total_add, part36_369, sum36_369]

private theorem sum36_372 : block row36 372 3 = 2268800889324758 := by decide +kernel
private theorem part36_375 : total row36 375 = 681256322934706722 := by
  rw [show 375 = 372 + 3 by rfl, total_add, part36_372, sum36_372]

private theorem sum36_375 : block row36 375 3 = 2148197229756136 := by decide +kernel
private theorem part36_378 : total row36 378 = 683404520164462858 := by
  rw [show 378 = 375 + 3 by rfl, total_add, part36_375, sum36_375]

private theorem sum36_378 : block row36 378 3 = 2024896257286440 := by decide +kernel
private theorem part36_381 : total row36 381 = 685429416421749298 := by
  rw [show 381 = 378 + 3 by rfl, total_add, part36_378, sum36_378]

private theorem sum36_381 : block row36 381 3 = 1899256066320113 := by decide +kernel
private theorem part36_384 : total row36 384 = 687328672488069411 := by
  rw [show 384 = 381 + 3 by rfl, total_add, part36_381, sum36_381]

private theorem sum36_384 : block row36 384 3 = 1771305412478674 := by decide +kernel
private theorem part36_387 : total row36 387 = 689099977900548085 := by
  rw [show 387 = 384 + 3 by rfl, total_add, part36_384, sum36_384]

private theorem sum36_387 : block row36 387 3 = 1640961536871779 := by decide +kernel
private theorem part36_390 : total row36 390 = 690740939437419864 := by
  rw [show 390 = 387 + 3 by rfl, total_add, part36_387, sum36_387]

private theorem sum36_390 : block row36 390 3 = 1508182636281197 := by decide +kernel
private theorem part36_393 : total row36 393 = 692249122073701061 := by
  rw [show 393 = 390 + 3 by rfl, total_add, part36_390, sum36_390]

private theorem sum36_393 : block row36 393 3 = 1372624437363420 := by decide +kernel
private theorem part36_396 : total row36 396 = 693621746511064481 := by
  rw [show 396 = 393 + 3 by rfl, total_add, part36_393, sum36_393]

private theorem sum36_396 : block row36 396 3 = 1235152755380633 := by decide +kernel
private theorem part36_399 : total row36 399 = 694856899266445114 := by
  rw [show 399 = 396 + 3 by rfl, total_add, part36_396, sum36_396]

private theorem sum36_399 : block row36 399 3 = 1095005679984034 := by decide +kernel
private theorem part36_402 : total row36 402 = 695951904946429148 := by
  rw [show 402 = 399 + 3 by rfl, total_add, part36_399, sum36_399]

private theorem sum36_402 : block row36 402 3 = 952842245378694 := by decide +kernel
private theorem part36_405 : total row36 405 = 696904747191807842 := by
  rw [show 405 = 402 + 3 by rfl, total_add, part36_402, sum36_402]

private theorem sum36_405 : block row36 405 3 = 807904567581292 := by decide +kernel
private theorem part36_408 : total row36 408 = 697712651759389134 := by
  rw [show 408 = 405 + 3 by rfl, total_add, part36_405, sum36_405]

private theorem sum36_408 : block row36 408 3 = 660222135988430 := by decide +kernel
private theorem part36_411 : total row36 411 = 698372873895377564 := by
  rw [show 411 = 408 + 3 by rfl, total_add, part36_408, sum36_408]

private theorem sum36_411 : block row36 411 3 = 511138727892558 := by decide +kernel
private theorem part36_414 : total row36 414 = 698884012623270122 := by
  rw [show 414 = 411 + 3 by rfl, total_add, part36_411, sum36_411]

private theorem sum36_414 : block row36 414 3 = 359164060287114 := by decide +kernel
private theorem part36_417 : total row36 417 = 699243176683557236 := by
  rw [show 417 = 414 + 3 by rfl, total_add, part36_414, sum36_414]

private theorem sum36_417 : block row36 417 3 = 205748376572454 := by decide +kernel
private theorem part36_420 : total row36 420 = 699448925060129690 := by
  rw [show 420 = 417 + 3 by rfl, total_add, part36_417, sum36_417]

private theorem sum36_420 : block row36 420 3 = 49895128574842 := by decide +kernel
private theorem part36_423 : total row36 423 = 699498820188704532 := by
  rw [show 423 = 420 + 3 by rfl, total_add, part36_420, sum36_420]

private theorem sum36_423 : block row36 423 24 = 0 := by decide +kernel
private theorem part36_447 : total row36 447 = 699498820188704532 := by
  rw [show 447 = 423 + 24 by rfl, total_add, part36_423, sum36_423]

private theorem sum36_447 : block row36 447 24 = 0 := by decide +kernel
private theorem part36_471 : total row36 471 = 699498820188704532 := by
  rw [show 471 = 447 + 24 by rfl, total_add, part36_447, sum36_447]

private theorem sum36_471 : block row36 471 16 = 0 := by decide +kernel
private theorem part36_487 : total row36 487 = 699498820188704532 := by
  rw [show 487 = 471 + 16 by rfl, total_add, part36_471, sum36_471]

theorem total36 : total row36 487 = 699498820188704532 := part36_487

def rowFor (m : Nat) : BoxRow :=
  if m ≤ 10 then row0
  else if m ≤ 20 then row11
  else if m ≤ 30 then row21
  else if m ≤ 35 then row31
  else row36

def valid (m : Nat) : Bool :=
  let row := rowFor m
  let L := requiredWeight (600 - 2*m) (2*m)
  decide (129600 < L 511) && (List.range 487).all fun k =>
    if k < row.size then
      let p := row[k]!
      decide (p.1 + 7*p.2 < L (24+k))
    else decide (129600 < L (24+k))

private theorem valid0 : valid 0 = true := by decide +kernel
private theorem valid1 : valid 1 = true := by decide +kernel
private theorem valid2 : valid 2 = true := by decide +kernel
private theorem valid3 : valid 3 = true := by decide +kernel
private theorem valid4 : valid 4 = true := by decide +kernel
private theorem valid5 : valid 5 = true := by decide +kernel
private theorem valid6 : valid 6 = true := by decide +kernel
private theorem valid7 : valid 7 = true := by decide +kernel
private theorem valid8 : valid 8 = true := by decide +kernel
private theorem valid9 : valid 9 = true := by decide +kernel
private theorem valid10 : valid 10 = true := by decide +kernel
private theorem valid11 : valid 11 = true := by decide +kernel
private theorem valid12 : valid 12 = true := by decide +kernel
private theorem valid13 : valid 13 = true := by decide +kernel
private theorem valid14 : valid 14 = true := by decide +kernel
private theorem valid15 : valid 15 = true := by decide +kernel
private theorem valid16 : valid 16 = true := by decide +kernel
private theorem valid17 : valid 17 = true := by decide +kernel
private theorem valid18 : valid 18 = true := by decide +kernel
private theorem valid19 : valid 19 = true := by decide +kernel
private theorem valid20 : valid 20 = true := by decide +kernel
private theorem valid21 : valid 21 = true := by decide +kernel
private theorem valid22 : valid 22 = true := by decide +kernel
private theorem valid23 : valid 23 = true := by decide +kernel
private theorem valid24 : valid 24 = true := by decide +kernel
private theorem valid25 : valid 25 = true := by decide +kernel
private theorem valid26 : valid 26 = true := by decide +kernel
private theorem valid27 : valid 27 = true := by decide +kernel
private theorem valid28 : valid 28 = true := by decide +kernel
private theorem valid29 : valid 29 = true := by decide +kernel
private theorem valid30 : valid 30 = true := by decide +kernel
private theorem valid31 : valid 31 = true := by decide +kernel
private theorem valid32 : valid 32 = true := by decide +kernel
private theorem valid33 : valid 33 = true := by decide +kernel
private theorem valid34 : valid 34 = true := by decide +kernel
private theorem valid35 : valid 35 = true := by decide +kernel
private theorem valid36 : valid 36 = true := by decide +kernel
private theorem valid37 : valid 37 = true := by decide +kernel
private theorem valid38 : valid 38 = true := by decide +kernel
private theorem valid39 : valid 39 = true := by decide +kernel
private theorem valid40 : valid 40 = true := by decide +kernel
theorem valid_all : (List.range 41).all valid = true := by
  change (valid 0 && (valid 1 && (valid 2 && (valid 3 && (valid 4 && (valid 5 && (valid 6 && (valid 7 && (valid 8 && (valid 9 && (valid 10 && (valid 11 && (valid 12 && (valid 13 && (valid 14 && (valid 15 && (valid 16 && (valid 17 && (valid 18 && (valid 19 && (valid 20 && (valid 21 && (valid 22 && (valid 23 && (valid 24 && (valid 25 && (valid 26 && (valid 27 && (valid 28 && (valid 29 && (valid 30 && (valid 31 && (valid 32 && (valid 33 && (valid 34 && (valid 35 && (valid 36 && (valid 37 && (valid 38 && (valid 39 && (valid 40 && true))))))))))))))))))))))))))))))))))))))))) = true
  simp only [valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, valid8, valid9, valid10, valid11, valid12, valid13, valid14, valid15, valid16, valid17, valid18, valid19, valid20, valid21, valid22, valid23, valid24, valid25, valid26, valid27, valid28, valid29, valid30, valid31, valid32, valid33, valid34, valid35, valid36, valid37, valid38, valid39, valid40, Bool.true_and]

theorem total_lt (m : Nat) : total (rowFor m) 487 < layerSupply77 := by
  unfold rowFor
  split_ifs <;> first | (rw [total0]; decide) | (rw [total11]; decide) | (rw [total21]; decide) | (rw [total31]; decide) | (rw [total36]; decide)

end Koala6978.Jet4.Subcase2b77AncEnvelope
