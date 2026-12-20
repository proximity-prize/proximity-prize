import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr7_8_1 : Nat → Ticket 7 8 1
  | 0 => entry 586 c450_136_64 c443_128_63
  | 1 => entry 4084 c450_136_64 c443_128_63
  | 2 => entry 6284 c395_123_60 c388_115_59
  | _ => entry 7114 c450_136_64 c443_128_63
private def pr7_8_1i : List AQInterval := [⟨0, 371, 7, 899944, 1187619, 153164963486, 134000817865, 0⟩, ⟨0, 382, 7, 1187620, 1474905, 0, 0, 0⟩, ⟨1, 376, 6, 1474906, 1803791, 298243669075, 275703209649, 0⟩, ⟨2, 335, 5, 1803792, 2484989, 75612655093, 70089245008, 0⟩, ⟨3, 340, 1, 2484990, 8400000, 2030501509722, 2028137806131, 0⟩]
private theorem pr7_8_1ok : Graded 7 8 1 :=
  ⟨4, pr7_8_1, pr7_8_1i, by decide +kernel⟩

private def pr8_8_1 : Nat → Ticket 8 8 1
  | 0 => entry 586 c450_136_64 c442_128_63
  | 1 => entry 4084 c450_136_64 c442_128_63
  | 2 => entry 6284 c395_123_60 c387_115_59
  | _ => entry 8294 c395_123_60 c387_115_59
private def pr8_8_1i : List AQInterval := [⟨0, 376, 7, 1031015, 1321396, 70385250490, 60081343703, 0⟩, ⟨0, 387, 7, 1321397, 1595316, 0, 0, 0⟩, ⟨1, 380, 6, 1595317, 1947039, 192201232373, 177811560739, 0⟩, ⟨2, 339, 5, 1947040, 2636882, 13712500677, 8736924877, 0⟩, ⟨3, 300, 1, 2636883, 8400000, 1304652616519, 1303076462800, 0⟩]
private theorem pr8_8_1ok : Graded 8 8 1 :=
  ⟨4, pr8_8_1, pr8_8_1i, by decide +kernel⟩

private def pr9_8_1 : Nat → Ticket 9 8 1
  | 0 => entry 558 c435_123_60 c426_115_59
  | 1 => entry 5851 c391_123_60 c382_115_59
  | 2 => entry 8776 c391_123_60 c382_115_59
  | _ => entry 9702 c432_136_64 c423_128_63
private def pr9_8_1i : List AQInterval := [⟨0, 363, 6, 1162086, 1504919, 59308192267, 52471711142, 0⟩, ⟨0, 375, 6, 1504920, 1839970, 0, 0, 0⟩, ⟨1, 333, 5, 1839971, 2403790, 110114797822, 103317712970, 0⟩, ⟨2, 335, 4, 2403791, 3713272, 259675770316, 255141208747, 0⟩, ⟨3, 317, 0, 3713273, 8400000, 0, 0, 0⟩]
private theorem pr9_8_1ok : Graded 9 8 1 :=
  ⟨4, pr9_8_1, pr9_8_1i, by decide +kernel⟩

private def pr10_8_1 : Nat → Ticket 10 8 1
  | 0 => entry 573 c450_123_60 c440_115_59
  | 1 => entry 5153 c437_123_60 c427_115_59
  | 2 => entry 6349 c400_123_60 c390_115_59
  | _ => entry 7440 c342_123_60 c332_115_59
private def pr10_8_1i : List AQInterval := [⟨0, 379, 6, 1293157, 1661592, 15461171769, 8511366685, 0⟩, ⟨0, 391, 6, 1661593, 1969517, 0, 0, 0⟩, ⟨1, 371, 5, 1969518, 2509679, 144417440712, 136916404973, 0⟩, ⟨2, 345, 4, 2509680, 3475343, 310764934948, 305228894972, 0⟩, ⟨3, 251, 0, 3475344, 8400000, 0, 0, 0⟩]
private theorem pr10_8_1ok : Graded 10 8 1 :=
  ⟨4, pr10_8_1, pr10_8_1i, by decide +kernel⟩

private def pr11_8_1 : Nat → Ticket 11 8 1
  | 0 => entry 558 c435_123_60 c424_115_59
  | 1 => entry 4234 c435_123_60 c424_115_59
  | 2 => entry 5851 c391_123_60 c380_115_59
  | _ => entry 6468 c432_136_64 c421_128_63
private def pr11_8_1i : List AQInterval := [⟨0, 372, 6, 1424228, 1761767, 6831498743, 8748639, 0⟩, ⟨1, 374, 6, 1761768, 2041132, 0, 0, 0⟩, ⟨2, 339, 5, 2041133, 2619474, 36600773895, 31637361729, 0⟩, ⟨2, 341, 4, 2619475, 3517466, 248597189236, 243470762656, 0⟩, ⟨3, 317, 0, 3517467, 8400000, 0, 0, 0⟩]
private theorem pr11_8_1ok : Graded 11 8 1 :=
  ⟨4, pr11_8_1, pr11_8_1i, by decide +kernel⟩

private def pr12_8_1 : Nat → Ticket 12 8 1
  | 0 => entry 510 c398_112_54 c386_104_53
  | 1 => entry 3784 c431_112_54 c419_104_53
  | 2 => entry 4994 c431_112_54 c419_104_53
  | 3 => entry 7076 c330_112_54 c318_104_53
  | _ => entry 6766 c311_112_54 c299_104_53
private def pr12_8_1i : List AQInterval := [⟨0, 340, 5, 1555299, 1882540, 102929193775, 96354539368, 0⟩, ⟨1, 364, 5, 1882541, 2204561, 26961914641, 22981277050, 0⟩, ⟨2, 373, 5, 2204562, 2662862, 0, 0, 0⟩, ⟨3, 296, 4, 2662863, 3613249, 0, 0, 0⟩, ⟨4, 228, 0, 3613250, 8400000, 0, 0, 0⟩]
private theorem pr12_8_1ok : Graded 12 8 1 :=
  ⟨5, pr12_8_1, pr12_8_1i, by decide +kernel⟩

private def pr13_8_1 : Nat → Ticket 13 8 1
  | 0 => entry 535 c412_123_60 c399_115_59
  | 1 => entry 4447 c450_136_64 c437_128_63
  | 2 => entry 4059 c412_123_60 c399_115_59
  | 3 => entry 6670 c450_136_64 c437_128_63
  | _ => entry 8776 c391_123_60 c378_115_59
private def pr13_8_1i : List AQInterval := [⟨0, 364, 6, 1686370, 1936039, 0, 0, 0⟩, ⟨1, 390, 6, 1936040, 2229729, 48017134123, 40228410434, 0⟩, ⟨2, 361, 5, 2229730, 2664199, 33067963620, 30848124192, 0⟩, ⟨3, 400, 5, 2664200, 3458844, 129212508187, 121098246443, 0⟩, ⟨4, 301, 1, 3458845, 8400000, 1199670162808, 1198183669417, 0⟩]
private theorem pr13_8_1ok : Graded 13 8 1 :=
  ⟨5, pr13_8_1, pr13_8_1i, by decide +kernel⟩

private def pr14_8_1 : Nat → Ticket 14 8 1
  | 0 => entry 586 c450_136_64 c436_128_63
  | 1 => entry 4761 c395_123_60 c381_115_59
  | 2 => entry 6284 c395_123_60 c381_115_59
  | _ => entry 8294 c395_123_60 c381_115_59
private def pr14_8_1i : List AQInterval := [⟨0, 396, 6, 1817441, 2087883, 178199513438, 162658231620, 0⟩, ⟨0, 405, 6, 2087884, 2370826, 75497900250, 65541089070, 0⟩, ⟨1, 351, 5, 2370827, 2799942, 0, 0, 0⟩, ⟨2, 347, 4, 2799943, 3643891, 242465713417, 234662757356, 0⟩, ⟨3, 306, 1, 3643892, 8400000, 1239223411262, 1237690286396, 0⟩]
private theorem pr14_8_1ok : Graded 14 8 1 :=
  ⟨4, pr14_8_1, pr14_8_1i, by decide +kernel⟩

private def pr15_8_1 : Nat → Ticket 15 8 1
  | 0 => entry 586 c450_136_64 c435_128_63
  | 1 => entry 4761 c395_123_60 c380_115_59
  | 2 => entry 6284 c395_123_60 c380_115_59
  | _ => entry 7114 c450_136_64 c435_128_63
private def pr15_8_1i : List AQInterval := [⟨0, 401, 6, 1948512, 2254098, 88717190511, 77251723932, 0⟩, ⟨0, 411, 6, 2254099, 2541836, 12326380531, 3407347675, 0⟩, ⟨1, 356, 5, 2541837, 2957285, 0, 0, 0⟩, ⟨2, 351, 4, 2957286, 3873026, 164578345667, 159005155458, 0⟩, ⟨3, 348, 1, 3873027, 8400000, 1807694644230, 1805447377898, 0⟩]
private theorem pr15_8_1ok : Graded 15 8 1 :=
  ⟨4, pr15_8_1, pr15_8_1i, by decide +kernel⟩

private def pr16_8_1 : Nat → Ticket 16 8 1
  | 0 => entry 586 c450_136_64 c434_128_63
  | 1 => entry 3607 c395_123_60 c379_115_59
  | 2 => entry 4761 c395_123_60 c379_115_59
  | 3 => entry 6284 c395_123_60 c379_115_59
  | _ => entry 8294 c395_123_60 c379_115_59
private def pr16_8_1i : List AQInterval := [⟨0, 405, 6, 2079583, 2375196, 14467340498, 4624493732, 0⟩, ⟨1, 352, 5, 2375197, 2665504, 13470400007, 9845633787, 0⟩, ⟨2, 359, 5, 2665505, 3035053, 0, 0, 0⟩, ⟨3, 352, 4, 3035054, 3924047, 122698025820, 117860938458, 0⟩, ⟨4, 306, 1, 3924048, 8400000, 1222695878860, 1220858525335, 0⟩]
private theorem pr16_8_1ok : Graded 16 8 1 :=
  ⟨5, pr16_8_1, pr16_8_1i, by decide +kernel⟩

private def pr17_8_1 : Nat → Ticket 17 8 1
  | 0 => entry 586 c450_136_64 c433_128_63
  | 1 => entry 4234 c435_123_60 c418_115_59
  | 2 => entry 6034 c394_136_64 c377_128_63
  | _ => entry 6468 c432_136_64 c415_128_63
private def pr17_8_1i : List AQInterval := [⟨0, 410, 6, 2210654, 2515015, 0, 0, 0⟩, ⟨1, 385, 5, 2515016, 2877613, 9061091298, 3367916062, 0⟩, ⟨2, 364, 5, 2877614, 3447059, 0, 0, 0⟩, ⟨2, 364, 4, 3447060, 4536494, 195120991133, 189051985136, 0⟩, ⟨3, 317, 0, 4536495, 8400000, 0, 0, 0⟩]
private theorem pr17_8_1ok : Graded 17 8 1 :=
  ⟨4, pr17_8_1, pr17_8_1i, by decide +kernel⟩

private def pr18_8_1 : Nat → Ticket 18 8 1
  | 0 => entry 535 c412_123_60 c394_115_59
  | 1 => entry 4059 c412_123_60 c394_115_59
  | 2 => entry 5670 c375_123_60 c357_115_59
  | 3 => entry 9051 c394_136_64 c376_128_63
  | _ => entry 9702 c432_136_64 c414_128_63
private def pr18_8_1i : List AQInterval := [⟨0, 373, 5, 2341725, 2640185, 102831694658, 93679134782, 0⟩, ⟨1, 372, 5, 2640186, 2970618, 0, 0, 0⟩, ⟨2, 337, 4, 2970619, 3616109, 230696677207, 214960180745, 0⟩, ⟨3, 364, 4, 3616110, 5036806, 0, 0, 0⟩, ⟨4, 317, 0, 5036807, 8400000, 0, 0, 0⟩]
private theorem pr18_8_1ok : Graded 18 8 1 :=
  ⟨5, pr18_8_1, pr18_8_1i, by decide +kernel⟩

private def pr19_8_1 : Nat → Ticket 19 8 1
  | 0 => entry 535 c412_123_60 c393_115_59
  | 1 => entry 4180 c415_136_64 c396_128_63
  | 2 => entry 5670 c375_123_60 c356_115_59
  | 3 => entry 8505 c375_123_60 c356_115_59
  | _ => entry 9702 c432_136_64 c413_128_63
private def pr19_8_1i : List AQInterval := [⟨0, 377, 5, 2472796, 2788239, 51350140526, 44268824379, 0⟩, ⟨1, 378, 5, 2788240, 3117763, 152056056859, 135546952352, 0⟩, ⟨2, 340, 4, 3117764, 3859699, 102180071642, 96851864757, 0⟩, ⟨3, 335, 3, 3859700, 5610829, 340284737146, 334844747617, 0⟩, ⟨4, 317, 0, 5610830, 8400000, 0, 0, 0⟩]
private theorem pr19_8_1ok : Graded 19 8 1 :=
  ⟨5, pr19_8_1, pr19_8_1i, by decide +kernel⟩

private def pr20_8_1 : Nat → Ticket 20 8 1
  | 0 => entry 535 c412_123_60 c392_115_59
  | 1 => entry 4180 c415_136_64 c395_128_63
  | 2 => entry 5670 c375_123_60 c355_115_59
  | 3 => entry 8505 c375_123_60 c355_115_59
  | _ => entry 9702 c432_136_64 c412_128_63
private def pr20_8_1i : List AQInterval := [⟨0, 380, 5, 2603867, 2896494, 972598633, 0, 0⟩, ⟨1, 381, 5, 2896495, 3248923, 69391915912, 60233374700, 0⟩, ⟨2, 343, 4, 3248924, 4018180, 44763469536, 40305334119, 0⟩, ⟨3, 338, 3, 4018181, 5850684, 276238572545, 272270051964, 0⟩, ⟨4, 317, 0, 5850685, 8400000, 0, 0, 0⟩]
private theorem pr20_8_1ok : Graded 20 8 1 :=
  ⟨5, pr20_8_1, pr20_8_1i, by decide +kernel⟩

private def pr21_8_1 : Nat → Ticket 21 8 1
  | 0 => entry 535 c412_123_60 c391_115_59
  | 1 => entry 4312 c432_136_64 c411_128_63
  | 2 => entry 5851 c391_123_60 c370_115_59
  | 3 => entry 8505 c375_123_60 c354_115_59
  | _ => entry 9702 c432_136_64 c411_128_63
private def pr21_8_1i : List AQInterval := [⟨0, 384, 5, 2734938, 2999170, 0, 0, 0⟩, ⟨1, 396, 5, 2999171, 3354873, 76046398644, 67418333827, 0⟩, ⟨2, 357, 4, 3354874, 4129641, 75454539350, 70872946546, 0⟩, ⟨3, 340, 3, 4129642, 5972923, 247994693936, 244181078229, 0⟩, ⟨4, 317, 0, 5972924, 8400000, 0, 0, 0⟩]
private theorem pr21_8_1ok : Graded 21 8 1 :=
  ⟨5, pr21_8_1, pr21_8_1i, by decide +kernel⟩

private def pr22_8_1 : Nat → Ticket 22 8 1
  | 0 => entry 558 c435_123_60 c413_115_59
  | 1 => entry 4180 c415_136_64 c393_128_63
  | 2 => entry 3780 c375_123_60 c353_115_59
  | 3 => entry 6270 c415_136_64 c393_128_63
  | _ => entry 9702 c432_136_64 c410_128_63
private def pr22_8_1i : List AQInterval := [⟨0, 404, 5, 2866009, 3060590, 15172211087, 9318084991, 0⟩, ⟨1, 385, 5, 3060591, 3372989, 0, 0, 0⟩, ⟨2, 348, 4, 3372990, 3937140, 65084699962, 59067139914, 0⟩, ⟨3, 389, 4, 3937141, 5019644, 62533494892, 56857289268, 0⟩, ⟨4, 342, 1, 5019645, 8400000, 1617889281785, 1615821133033, 0⟩]
private theorem pr22_8_1ok : Graded 22 8 1 :=
  ⟨5, pr22_8_1, pr22_8_1i, by decide +kernel⟩

private def pr23_8_1 : Nat → Ticket 23 8 1
  | 0 => entry 537 c401_136_64 c378_128_63
  | 1 => entry 3948 c430_136_64 c407_128_63
  | 2 => entry 4724 c378_136_64 c355_128_63
  | 3 => entry 6235 c378_136_64 c355_128_63
  | _ => entry 8230 c378_136_64 c355_128_63
private def pr23_8_1i : List AQInterval := [⟨0, 383, 5, 2997080, 3270733, 82288369252, 66998089779, 0⟩, ⟨1, 402, 5, 3270734, 3582559, 0, 0, 0⟩, ⟨2, 353, 4, 3582560, 4256877, 113679541688, 108499943911, 0⟩, ⟨3, 344, 3, 4256878, 5589200, 452630847283, 444115189169, 0⟩, ⟨4, 278, 0, 5589201, 8400000, 0, 0, 0⟩]
private theorem pr23_8_1ok : Graded 23 8 1 :=
  ⟨5, pr23_8_1, pr23_8_1i, by decide +kernel⟩

private def pr24_8_1 : Nat → Ticket 24 8 1
  | 0 => entry 545 c409_136_64 c385_128_63
  | 1 => entry 4084 c450_136_64 c426_128_63
  | 2 => entry 4724 c378_136_64 c354_128_63
  | 3 => entry 6235 c378_136_64 c354_128_63
  | _ => entry 8230 c378_136_64 c354_128_63
private def pr24_8_1i : List AQInterval := [⟨0, 393, 5, 3128151, 3456739, 19956380990, 13288639177, 0⟩, ⟨1, 422, 5, 3456740, 3786830, 0, 0, 0⟩, ⟨2, 358, 4, 3786831, 4534097, 0, 0, 0⟩, ⟨3, 350, 3, 4534098, 6154999, 266612822681, 261629334068, 0⟩, ⟨4, 278, 0, 6155000, 8400000, 0, 0, 0⟩]
private theorem pr24_8_1ok : Graded 24 8 1 :=
  ⟨5, pr24_8_1, pr24_8_1i, by decide +kernel⟩

private def pr25_8_1 : Nat → Ticket 25 8 1
  | 0 => entry 556 c420_136_64 c395_128_63
  | 1 => entry 3579 c378_136_64 c353_128_63
  | 2 => entry 5012 c409_136_64 c384_128_63
  | 3 => entry 6235 c378_136_64 c353_128_63
  | _ => entry 10863 c378_136_64 c353_128_63
private def pr25_8_1i : List AQInterval := [⟨0, 405, 5, 3259222, 3598678, 0, 0, 0⟩, ⟨1, 353, 4, 3598679, 3983306, 193783366347, 186156018277, 0⟩, ⟨2, 385, 4, 3983307, 4785695, 58431276539, 52826285084, 0⟩, ⟨3, 356, 3, 4785696, 6564478, 188139364585, 183734661105, 0⟩, ⟨4, 278, 0, 6564479, 8400000, 0, 0, 0⟩]
private theorem pr25_8_1ok : Graded 25 8 1 :=
  ⟨5, pr25_8_1, pr25_8_1i, by decide +kernel⟩

private def pr26_8_1 : Nat → Ticket 26 8 1
  | 0 => entry 465 c342_123_60 c316_115_59
  | 1 => entry 4810 c400_123_60 c374_115_59
  | 2 => entry 5637 c342_123_60 c316_115_59
  | _ => entry 7440 c342_123_60 c316_115_59
private def pr26_8_1i : List AQInterval := [⟨0, 329, 4, 3390293, 3561184, 79854329054, 55950754445, 0⟩, ⟨0, 335, 4, 3561185, 3890819, 21658530500, 7989531742, 0⟩, ⟨1, 375, 4, 3890820, 4445695, 0, 0, 0⟩, ⟨2, 322, 3, 4445696, 5857883, 8652652493, 6194049566, 0⟩, ⟨3, 251, 0, 5857884, 8400000, 700555881271, 700302651298, 0⟩]
private theorem pr26_8_1ok : Graded 26 8 1 :=
  ⟨4, pr26_8_1, pr26_8_1i, by decide +kernel⟩

private def pr27_8_1 : Nat → Ticket 27 8 1
  | 0 => entry 476 c353_123_60 c326_115_59
  | 1 => entry 4623 c380_123_60 c353_115_59
  | 2 => entry 5637 c342_123_60 c315_115_59
  | _ => entry 7440 c342_123_60 c315_115_59
private def pr27_8_1i : List AQInterval := [⟨0, 342, 4, 3521364, 3879426, 26427295562, 22708011789, 0⟩, ⟨1, 360, 4, 3879427, 4344314, 0, 0, 0⟩, ⟨2, 319, 3, 4344315, 5606121, 49702949384, 47049843514, 0⟩, ⟨3, 280, 1, 5606122, 8400000, 807166245777, 805950368734, 0⟩]
private theorem pr27_8_1ok : Graded 27 8 1 :=
  ⟨4, pr27_8_1, pr27_8_1i, by decide +kernel⟩

private def pr28_8_1 : Nat → Ticket 28 8 1
  | 0 => entry 486 c363_123_60 c335_115_59
  | 1 => entry 4623 c380_123_60 c352_115_59
  | 2 => entry 5772 c353_123_60 c325_115_59
  | _ => entry 7440 c342_123_60 c314_115_59
private def pr28_8_1i : List AQInterval := [⟨0, 353, 4, 3652435, 4055742, 15929128266, 12070105742, 0⟩, ⟨1, 364, 4, 4055743, 4489170, 0, 0, 0⟩, ⟨2, 329, 3, 4489171, 5760070, 52473425273, 49701970238, 0⟩, ⟨3, 281, 1, 5760071, 8400000, 790811627399, 789604491576, 0⟩]
private theorem pr28_8_1ok : Graded 28 8 1 :=
  ⟨4, pr28_8_1, pr28_8_1i, by decide +kernel⟩

private def pr29_8_1 : Nat → Ticket 29 8 1
  | 0 => entry 498 c375_123_60 c346_115_59
  | 1 => entry 4180 c415_136_64 c386_128_63
  | 2 => entry 5670 c375_123_60 c346_115_59
  | _ => entry 9702 c432_136_64 c403_128_63
private def pr29_8_1i : List AQInterval := [⟨0, 365, 4, 3783506, 4175156, 32054136699, 26472946505, 0⟩, ⟨1, 394, 4, 4175157, 4792868, 82331178182, 76099609541, 0⟩, ⟨2, 353, 3, 4792869, 6157109, 139003969185, 134856524666, 0⟩, ⟨3, 348, 1, 6157110, 8400000, 1451107742780, 1449141368086, 0⟩]
private theorem pr29_8_1ok : Graded 29 8 1 :=
  ⟨4, pr29_8_1, pr29_8_1i, by decide +kernel⟩

private def pr30_8_1 : Nat → Ticket 30 8 1
  | 0 => entry 498 c375_123_60 c345_115_59
  | 1 => entry 4180 c415_136_64 c385_128_63
  | 2 => entry 6034 c394_136_64 c364_128_63
  | _ => entry 9702 c432_136_64 c402_128_63
private def pr30_8_1i : List AQInterval := [⟨0, 368, 4, 3914577, 4305652, 0, 0, 0⟩, ⟨1, 397, 4, 4305653, 4945697, 17075802934, 11032538213, 0⟩, ⟨2, 368, 3, 4945698, 6374642, 294374103853, 288390690875, 0⟩, ⟨3, 312, 0, 6374643, 8400000, 2077232681096, 2076417016970, 0⟩]
private theorem pr30_8_1ok : Graded 30 8 1 :=
  ⟨4, pr30_8_1, pr30_8_1i, by decide +kernel⟩

private def pr31_8_1 : Nat → Ticket 31 8 1
  | 0 => entry 514 c378_136_64 c347_128_63
  | 1 => entry 3871 c420_136_64 c389_128_63
  | 2 => entry 6387 c390_136_64 c359_128_63
  | _ => entry 8230 c378_136_64 c347_128_63
private def pr31_8_1i : List AQInterval := [⟨0, 373, 4, 4045648, 4569128, 41684967258, 35851610855, 0⟩, ⟨1, 407, 4, 4569129, 5190407, 0, 0, 0⟩, ⟨2, 369, 3, 5190408, 6836784, 97800462745, 93748125116, 0⟩, ⟨3, 278, 0, 6836785, 8400000, 0, 0, 0⟩]
private theorem pr31_8_1ok : Graded 31 8 1 :=
  ⟨4, pr31_8_1, pr31_8_1i, by decide +kernel⟩

private def pr32_8_1 : Nat → Ticket 32 8 1
  | 0 => entry 526 c390_136_64 c358_128_63
  | 1 => entry 4024 c442_136_64 c410_128_63
  | 2 => entry 6387 c390_136_64 c358_128_63
  | _ => entry 8230 c378_136_64 c346_128_63
private def pr32_8_1i : List AQInterval := [⟨0, 385, 4, 4176719, 4711380, 54990441402, 49058750508, 0⟩, ⟨1, 426, 4, 4711381, 5320884, 19674133640, 12913623659, 0⟩, ⟨2, 371, 3, 5320885, 6983490, 38865092816, 35400988657, 0⟩, ⟨3, 278, 0, 6983491, 8400000, 0, 0, 0⟩]
private theorem pr32_8_1ok : Graded 32 8 1 :=
  ⟨4, pr32_8_1, pr32_8_1i, by decide +kernel⟩

private def pr33_8_1 : Nat → Ticket 33 8 1
  | 0 => entry 423 c311_112_54 c278_104_53
  | 1 => entry 4212 c346_112_54 c313_104_53
  | _ => entry 6766 c311_112_54 c278_104_53
private def pr33_8_1i : List AQInterval := [⟨0, 305, 3, 4307790, 4920448, 37435350742, 35126690928, 0⟩, ⟨1, 333, 3, 4920449, 5796069, 0, 0, 0⟩, ⟨2, 290, 2, 5796070, 8400000, 40442103696, 39059541314, 0⟩]
private theorem pr33_8_1ok : Graded 33 8 1 :=
  ⟨3, pr33_8_1, pr33_8_1i, by decide +kernel⟩

private def pr34_8_1 : Nat → Ticket 34 8 1
  | 0 => entry 537 c401_136_64 c367_128_63
  | 1 => entry 4724 c378_136_64 c344_128_63
  | _ => entry 6235 c378_136_64 c344_128_63
private def pr34_8_1i : List AQInterval := [⟨0, 399, 4, 4438861, 4988949, 1435079919, 0, 0⟩, ⟨1, 356, 3, 4988950, 6100797, 168819470876, 164483843099, 0⟩, ⟨2, 342, 2, 6100798, 8400000, 594878239179, 587066971787, 0⟩]
private theorem pr34_8_1ok : Graded 34 8 1 :=
  ⟨3, pr34_8_1, pr34_8_1i, by decide +kernel⟩

private def pr35_8_1 : Nat → Ticket 35 8 1
  | 0 => entry 545 c409_136_64 c374_128_63
  | 1 => entry 4724 c378_136_64 c343_128_63
  | _ => entry 6235 c378_136_64 c343_128_63
private def pr35_8_1i : List AQInterval := [⟨0, 408, 4, 4569932, 5115433, 4878587513, 0, 0⟩, ⟨1, 358, 3, 5115434, 6258281, 105640525840, 101712271777, 0⟩, ⟨2, 344, 2, 6258282, 8400000, 508362104784, 504798304319, 0⟩]
private theorem pr35_8_1ok : Graded 35 8 1 :=
  ⟨3, pr35_8_1, pr35_8_1i, by decide +kernel⟩

private def pr36_8_1 : Nat → Ticket 36 8 1
  | 0 => entry 545 c409_136_64 c373_128_63
  | 1 => entry 4724 c378_136_64 c342_128_63
  | _ => entry 6235 c378_136_64 c342_128_63
private def pr36_8_1i : List AQInterval := [⟨0, 411, 4, 4701003, 5228743, 0, 0, 0⟩, ⟨1, 360, 3, 5228744, 6398186, 59986018852, 56401590785, 0⟩, ⟨2, 347, 2, 6398187, 8400000, 556187861608, 549758956385, 0⟩]
private theorem pr36_8_1ok : Graded 36 8 1 :=
  ⟨3, pr36_8_1, pr36_8_1i, by decide +kernel⟩

private def pr37_8_1 : Nat → Ticket 37 8 1
  | 0 => entry 562 c427_135_66 c390_127_65
  | 1 => entry 3557 c375_135_66 c338_127_65
  | _ => entry 6197 c375_135_66 c338_127_65
private def pr37_8_1i : List AQInterval := [⟨0, 427, 4, 4832074, 5261240, 24635735060, 18909750690, 0⟩, ⟨1, 360, 3, 5261241, 6288644, 35105169976, 31538251213, 0⟩, ⟨2, 341, 2, 6288645, 8400000, 493608876540, 488384281147, 0⟩]
private theorem pr37_8_1ok : Graded 37 8 1 :=
  ⟨3, pr37_8_1, pr37_8_1i, by decide +kernel⟩

private def pr38_8_1 : Nat → Ticket 38 8 1
  | 0 => entry 2695 c375_135_66 c337_127_65
  | _ => entry 4695 c375_135_66 c337_127_65
private def pr38_8_1i : List AQInterval := [⟨0, 354, 3, 4963145, 5515641, 253189498423, 246583267740, 0⟩, ⟨1, 363, 3, 5515642, 6676124, 0, 0, 0⟩, ⟨1, 350, 2, 6676125, 8400000, 483180089178, 477863472524, 0⟩]
private theorem pr38_8_1ok : Graded 38 8 1 :=
  ⟨2, pr38_8_1, pr38_8_1i, by decide +kernel⟩

private def pr39_8_1 : Nat → Ticket 39 8 1
  | 0 => entry 2712 c378_136_64 c339_128_63
  | 1 => entry 4724 c378_136_64 c339_128_63
  | _ => entry 6235 c378_136_64 c339_128_63
private def pr39_8_1i : List AQInterval := [⟨0, 358, 3, 5094216, 5678743, 232296167620, 226203576114, 0⟩, ⟨1, 368, 3, 5678744, 6873000, 0, 0, 0⟩, ⟨2, 354, 2, 6873001, 8400000, 399053966227, 395645918632, 0⟩]
private theorem pr39_8_1ok : Graded 39 8 1 :=
  ⟨3, pr39_8_1, pr39_8_1i, by decide +kernel⟩

private def pr40_8_1 : Nat → Ticket 40 8 1
  | 0 => entry 2712 c378_136_64 c338_128_63
  | 1 => entry 4934 c401_136_64 c361_128_63
  | _ => entry 6235 c378_136_64 c338_128_63
private def pr40_8_1i : List AQInterval := [⟨0, 360, 3, 5225287, 5879410, 140463629513, 136370488706, 0⟩, ⟨1, 388, 3, 5879411, 7133590, 0, 0, 0⟩, ⟨2, 357, 2, 7133591, 8400000, 270380455558, 267600965787, 0⟩]
private theorem pr40_8_1ok : Graded 40 8 1 :=
  ⟨3, pr40_8_1, pr40_8_1i, by decide +kernel⟩

private def pr41_8_1 : Nat → Ticket 41 8 1
  | 0 => entry 4023 c394_136_64 c353_128_63
  | 1 => entry 6034 c394_136_64 c353_128_63
  | _ => entry 9702 c432_136_64 c391_128_63
private def pr41_8_1i : List AQInterval := [⟨0, 373, 3, 5356358, 6046734, 273299253714, 265514329865, 0⟩, ⟨1, 385, 3, 6046735, 7405034, 0, 0, 0⟩, ⟨2, 395, 2, 7405035, 8400000, 706864473295, 694116896767, 0⟩]
private theorem pr41_8_1ok : Graded 41 8 1 :=
  ⟨3, pr41_8_1, pr41_8_1i, by decide +kernel⟩

private def pr42_8_1 : Nat → Ticket 42 8 1
  | 0 => entry 4023 c394_136_64 c352_128_63
  | 1 => entry 6270 c415_136_64 c373_128_63
  | _ => entry 9702 c432_136_64 c390_128_63
private def pr42_8_1i : List AQInterval := [⟨0, 375, 3, 5487429, 6272951, 167895001491, 162906007817, 0⟩, ⟨1, 405, 3, 6272952, 7754701, 0, 0, 0⟩, ⟨2, 402, 2, 7754702, 8400000, 631783679407, 625744509118, 0⟩]
private theorem pr42_8_1ok : Graded 42 8 1 :=
  ⟨3, pr42_8_1, pr42_8_1i, by decide +kernel⟩

private def pr43_8_1 : Nat → Ticket 43 8 1
  | 0 => entry 510 c375_135_66 c332_127_65
  | _ => entry 6197 c375_135_66 c332_127_65
private def pr43_8_1i : List AQInterval := [⟨0, 375, 3, 5618500, 6614522, 28776150979, 25320241268, 0⟩, ⟨1, 344, 2, 6614523, 8400000, 432631672236, 427094934460, 0⟩]
private theorem pr43_8_1ok : Graded 43 8 1 :=
  ⟨2, pr43_8_1, pr43_8_1i, by decide +kernel⟩

private def pr44_8_1 : Nat → Ticket 44 8 1
  | 0 => entry 514 c378_136_64 c334_128_63
  | _ => entry 6235 c378_136_64 c334_128_63
private def pr44_8_1i : List AQInterval := [⟨0, 379, 3, 5749571, 6753576, 22504272081, 18993074892, 0⟩, ⟨1, 348, 2, 6753577, 8400000, 443917732852, 438581475151, 0⟩]
private theorem pr44_8_1ok : Graded 44 8 1 :=
  ⟨2, pr44_8_1, pr44_8_1i, by decide +kernel⟩

private def pr45_8_1 : Nat → Ticket 45 8 1
  | 0 => entry 514 c378_136_64 c333_128_63
  | _ => entry 4724 c378_136_64 c333_128_63
private def pr45_8_1i : List AQInterval := [⟨0, 381, 3, 5880642, 6872191, 0, 0, 0⟩, ⟨1, 351, 2, 6872192, 8400000, 484848486270, 469840708751, 0⟩]
private theorem pr45_8_1ok : Graded 45 8 1 :=
  ⟨2, pr45_8_1, pr45_8_1i, by decide +kernel⟩

private def pr46_8_1 : Nat → Ticket 46 8 1
  | 0 => entry 526 c390_136_64 c344_128_63
  | _ => entry 4724 c378_136_64 c332_128_63
private def pr46_8_1i : List AQInterval := [⟨0, 392, 3, 6011713, 6986767, 27080892810, 23383113807, 0⟩, ⟨1, 353, 2, 6986768, 8400000, 433682928581, 428100624487, 0⟩]
private theorem pr46_8_1ok : Graded 46 8 1 :=
  ⟨2, pr46_8_1, pr46_8_1i, by decide +kernel⟩

private def pr47_8_1 : Nat → Ticket 47 8 1
  | 0 => entry 530 c394_136_64 c347_128_63
  | _ => entry 6468 c432_136_64 c385_128_63
private def pr47_8_1i : List AQInterval := [⟨0, 396, 3, 6142784, 7059672, 0, 0, 0⟩, ⟨1, 431, 3, 7059673, 8400000, 0, 0, 0⟩]
private theorem pr47_8_1ok : Graded 47 8 1 :=
  ⟨2, pr47_8_1, pr47_8_1i, by decide +kernel⟩

private def pr48_8_1 : Nat → Ticket 48 8 1
  | 0 => entry 530 c394_136_64 c346_128_63
  | _ => entry 4312 c432_136_64 c384_128_63
private def pr48_8_1i : List AQInterval := [⟨0, 399, 3, 6273855, 7219452, 0, 0, 0⟩, ⟨1, 437, 3, 7219453, 8400000, 0, 0, 0⟩]
private theorem pr48_8_1ok : Graded 48 8 1 :=
  ⟨2, pr48_8_1, pr48_8_1i, by decide +kernel⟩

private def pr49_8_1 : Nat → Ticket 49 8 1
  | _ => entry 3236 c342_123_60 c293_115_59
private def pr49_8_1i : List AQInterval := [⟨0, 317, 2, 6404926, 7541211, 259043835067, 254448307300, 0⟩, ⟨0, 335, 2, 7541212, 8400000, 0, 0, 0⟩]
private theorem pr49_8_1ok : Graded 49 8 1 :=
  ⟨1, pr49_8_1, pr49_8_1i, by decide +kernel⟩

private def pr50_8_1 : Nat → Ticket 50 8 1
  | 0 => entry 530 c394_136_64 c344_128_63
  | _ => entry 4312 c432_136_64 c382_128_63
private def pr50_8_1i : List AQInterval := [⟨0, 403, 3, 6535997, 7418071, 0, 0, 0⟩, ⟨1, 440, 3, 7418072, 8400000, 0, 0, 0⟩]
private theorem pr50_8_1ok : Graded 50 8 1 :=
  ⟨2, pr50_8_1, pr50_8_1i, by decide +kernel⟩

private def pr51_8_1 : Nat → Ticket 51 8 1
  | 0 => entry 551 c415_136_64 c364_128_63
  | _ => entry 2875 c432_136_64 c381_128_63
private def pr51_8_1i : List AQInterval := [⟨0, 421, 3, 6667068, 7543148, 28884725793, 24819723841, 0⟩, ⟨1, 443, 3, 7543149, 8400000, 0, 0, 0⟩]
private theorem pr51_8_1ok : Graded 51 8 1 :=
  ⟨2, pr51_8_1, pr51_8_1i, by decide +kernel⟩

private def pr52_8_1 : Nat → Ticket 52 8 1
  | 0 => entry 3236 c342_123_60 c290_115_59
  | _ => entry 4271 c342_123_60 c290_115_59
private def pr52_8_1i : List AQInterval := [⟨0, 321, 2, 6798139, 8241864, 89615694055, 87599845171, 0⟩, ⟨1, 343, 2, 8241865, 8400000, 0, 0, 0⟩]
private theorem pr52_8_1ok : Graded 52 8 1 :=
  ⟨2, pr52_8_1, pr52_8_1i, by decide +kernel⟩

private def pr53_8_1 : Nat → Ticket 53 8 1
  | _ => entry 3236 c342_123_60 c289_115_59
private def pr53_8_1i : List AQInterval := [⟨0, 323, 2, 6929210, 8400000, 56962333645, 55131020852, 0⟩]
private theorem pr53_8_1ok : Graded 53 8 1 :=
  ⟨1, pr53_8_1, pr53_8_1i, by decide +kernel⟩

private def pr54_8_1 : Nat → Ticket 54 8 1
  | _ => entry 465 c342_123_60 c288_115_59
private def pr54_8_1i : List AQInterval := [⟨0, 331, 2, 7060281, 8400000, 94212234953, 92242270178, 0⟩]
private theorem pr54_8_1ok : Graded 54 8 1 :=
  ⟨1, pr54_8_1, pr54_8_1i, by decide +kernel⟩

private def pr55_8_1 : Nat → Ticket 55 8 1
  | _ => entry 465 c342_123_60 c287_115_59
private def pr55_8_1i : List AQInterval := [⟨0, 331, 2, 7191352, 8400000, 39983531573, 38172546375, 0⟩]
private theorem pr55_8_1ok : Graded 55 8 1 :=
  ⟨1, pr55_8_1, pr55_8_1i, by decide +kernel⟩

private def pr56_8_1 : Nat → Ticket 56 8 1
  | _ => entry 2410 c345_112_54 c289_104_53
private def pr56_8_1i : List AQInterval := [⟨0, 331, 2, 7322423, 8400000, 61187457695, 59410007244, 0⟩]
private theorem pr56_8_1ok : Graded 56 8 1 :=
  ⟨1, pr56_8_1, pr56_8_1i, by decide +kernel⟩

private def pr57_8_1 : Nat → Ticket 57 8 1
  | _ => entry 1211 c345_112_54 c288_104_53
private def pr57_8_1i : List AQInterval := [⟨0, 334, 2, 7453494, 8400000, 46192515432, 44427268691, 0⟩]
private theorem pr57_8_1ok : Graded 57 8 1 :=
  ⟨1, pr57_8_1, pr57_8_1i, by decide +kernel⟩

private def pr58_8_1 : Nat → Ticket 58 8 1
  | _ => entry 508 c345_112_54 c287_104_53
private def pr58_8_1i : List AQInterval := [⟨0, 337, 2, 7584565, 8400000, 34271735230, 32641935368, 0⟩]
private theorem pr58_8_1ok : Graded 58 8 1 :=
  ⟨1, pr58_8_1, pr58_8_1i, by decide +kernel⟩

private def pr59_8_1 : Nat → Ticket 59 8 1
  | _ => entry 457 c345_112_54 c286_104_53
private def pr59_8_1i : List AQInterval := [⟨0, 339, 2, 7715636, 8400000, 13005379739, 11507534754, 0⟩]
private theorem pr59_8_1ok : Graded 59 8 1 :=
  ⟨1, pr59_8_1, pr59_8_1i, by decide +kernel⟩

private def pr60_8_1 : Nat → Ticket 60 8 1
  | _ => entry 476 c345_112_54 c285_104_53
private def pr60_8_1i : List AQInterval := [⟨0, 340, 2, 7846707, 8400000, 0, 0, 0⟩]
private theorem pr60_8_1ok : Graded 60 8 1 :=
  ⟨1, pr60_8_1, pr60_8_1i, by decide +kernel⟩

theorem group_8_1 (d : Nat) (h1 : 7 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 8 1) : Graded d 8 1 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact pr7_8_1ok
  | 8 => exact pr8_8_1ok
  | 9 => exact pr9_8_1ok
  | 10 => exact pr10_8_1ok
  | 11 => exact pr11_8_1ok
  | 12 => exact pr12_8_1ok
  | 13 => exact pr13_8_1ok
  | 14 => exact pr14_8_1ok
  | 15 => exact pr15_8_1ok
  | 16 => exact pr16_8_1ok
  | 17 => exact pr17_8_1ok
  | 18 => exact pr18_8_1ok
  | 19 => exact pr19_8_1ok
  | 20 => exact pr20_8_1ok
  | 21 => exact pr21_8_1ok
  | 22 => exact pr22_8_1ok
  | 23 => exact pr23_8_1ok
  | 24 => exact pr24_8_1ok
  | 25 => exact pr25_8_1ok
  | 26 => exact pr26_8_1ok
  | 27 => exact pr27_8_1ok
  | 28 => exact pr28_8_1ok
  | 29 => exact pr29_8_1ok
  | 30 => exact pr30_8_1ok
  | 31 => exact pr31_8_1ok
  | 32 => exact pr32_8_1ok
  | 33 => exact pr33_8_1ok
  | 34 => exact pr34_8_1ok
  | 35 => exact pr35_8_1ok
  | 36 => exact pr36_8_1ok
  | 37 => exact pr37_8_1ok
  | 38 => exact pr38_8_1ok
  | 39 => exact pr39_8_1ok
  | 40 => exact pr40_8_1ok
  | 41 => exact pr41_8_1ok
  | 42 => exact pr42_8_1ok
  | 43 => exact pr43_8_1ok
  | 44 => exact pr44_8_1ok
  | 45 => exact pr45_8_1ok
  | 46 => exact pr46_8_1ok
  | 47 => exact pr47_8_1ok
  | 48 => exact pr48_8_1ok
  | 49 => exact pr49_8_1ok
  | 50 => exact pr50_8_1ok
  | 51 => exact pr51_8_1ok
  | 52 => exact pr52_8_1ok
  | 53 => exact pr53_8_1ok
  | 54 => exact pr54_8_1ok
  | 55 => exact pr55_8_1ok
  | 56 => exact pr56_8_1ok
  | 57 => exact pr57_8_1ok
  | 58 => exact pr58_8_1ok
  | 59 => exact pr59_8_1ok
  | 60 => exact pr60_8_1ok
  | _ + 61 => omega

end
end Koala7049
