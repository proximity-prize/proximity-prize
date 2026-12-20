import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr5_10_5 : Nat → Ticket 5 10 5
  | 0 => entry 573 c450_123_60 c445_113_55
  | 1 => entry 6548 c417_123_60 c412_113_55
  | _ => entry 5637 c342_123_60 c337_113_55
private def pr5_10_5i : List AQInterval := [⟨0, 353, 5, 630782, 1148818, 115496932279, 103582634533, 0⟩, ⟨0, 368, 5, 1148819, 1669154, 0, 0, 0⟩, ⟨1, 338, 4, 1669155, 2591111, 208552006076, 202713420554, 0⟩, ⟨2, 251, 0, 2591112, 8400000, 1154411420869, 1153977858264, 0⟩]
private theorem pr5_10_5ok : Graded 5 10 5 :=
  ⟨3, pr5_10_5, pr5_10_5i, by decide +kernel⟩

private def pr6_10_5 : Nat → Ticket 6 10 5
  | 0 => entry 573 c450_123_60 c444_113_55
  | 1 => entry 6548 c417_123_60 c411_113_55
  | _ => entry 5637 c342_123_60 c336_113_55
private def pr6_10_5i : List AQInterval := [⟨0, 357, 5, 761853, 1292320, 68199419359, 60163599543, 0⟩, ⟨0, 372, 5, 1292321, 1792400, 0, 0, 0⟩, ⟨1, 341, 4, 1792401, 2730897, 171213373645, 165553778685, 0⟩, ⟨2, 251, 0, 2730898, 8400000, 1380401893597, 1379903735622, 0⟩]
private theorem pr6_10_5ok : Graded 6 10 5 :=
  ⟨3, pr6_10_5, pr6_10_5i, by decide +kernel⟩

private def pr7_10_5 : Nat → Ticket 7 10 5
  | 0 => entry 573 c450_123_60 c443_113_55
  | 1 => entry 6801 c437_123_60 c430_113_55
  | _ => entry 7440 c342_123_60 c335_113_55
private def pr7_10_5i : List AQInterval := [⟨0, 360, 5, 892924, 1397814, 70340782368, 55548794972, 0⟩, ⟨0, 375, 5, 1397815, 1878368, 0, 0, 0⟩, ⟨1, 357, 4, 1878369, 2834046, 171307831484, 165578919737, 0⟩, ⟨2, 248, 0, 2834047, 8400000, 1341472541781, 1341047644826, 0⟩]
private theorem pr7_10_5ok : Graded 7 10 5 :=
  ⟨3, pr7_10_5, pr7_10_5i, by decide +kernel⟩

private def pr8_10_5 : Nat → Ticket 8 10 5
  | 0 => entry 573 c450_123_60 c442_113_55
  | 1 => entry 5153 c437_123_60 c429_113_55
  | 2 => entry 6548 c417_123_60 c409_113_55
  | _ => entry 7440 c342_123_60 c334_113_55
private def pr8_10_5i : List AQInterval := [⟨0, 364, 5, 1023995, 1536200, 23041576303, 17552598852, 0⟩, ⟨1, 358, 5, 1536201, 1988973, 0, 0, 0⟩, ⟨2, 345, 4, 1988974, 2910173, 104867364857, 99916944041, 0⟩, ⟨3, 263, 1, 2910174, 8400000, 965802084643, 964671951631, 0⟩]
private theorem pr8_10_5ok : Graded 8 10 5 :=
  ⟨4, pr8_10_5, pr8_10_5i, by decide +kernel⟩

private def pr9_10_5 : Nat → Ticket 9 10 5
  | 0 => entry 585 c450_135_66 c441_125_61
  | 1 => entry 5386 c450_135_66 c441_125_61
  | 2 => entry 7109 c450_135_66 c441_125_61
  | _ => entry 6197 c375_135_66 c366_125_61
private def pr9_10_5i : List AQInterval := [⟨0, 368, 5, 1155066, 1537659, 298003029468, 284886188583, 0⟩, ⟨0, 378, 5, 1537660, 1952397, 132046476000, 114131386689, 0⟩, ⟨1, 380, 5, 1952398, 2524506, 0, 0, 0⟩, ⟨2, 382, 4, 2524507, 3674628, 190998245346, 184935348533, 0⟩, ⟨3, 276, 0, 3674629, 8400000, 0, 0, 0⟩]
private theorem pr9_10_5ok : Graded 9 10 5 :=
  ⟨4, pr9_10_5, pr9_10_5i, by decide +kernel⟩

private def pr10_10_5 : Nat → Ticket 10 10 5
  | 0 => entry 582 c450_132_66 c440_122_61
  | 1 => entry 5352 c450_132_66 c440_122_61
  | 2 => entry 7030 c447_132_66 c437_122_61
  | _ => entry 7988 c367_132_66 c357_122_61
private def pr10_10_5i : List AQInterval := [⟨0, 371, 5, 1286137, 1721476, 131628092482, 113593993530, 0⟩, ⟨0, 384, 5, 1721477, 2182401, 0, 0, 0⟩, ⟨1, 387, 5, 2182402, 2705826, 0, 0, 0⟩, ⟨2, 385, 4, 2705827, 3909775, 69988277490, 64220400402, 0⟩, ⟨3, 270, 0, 3909776, 8400000, 0, 0, 0⟩]
private theorem pr10_10_5ok : Graded 10 10 5 :=
  ⟨4, pr10_10_5, pr10_10_5i, by decide +kernel⟩

private def pr11_10_5 : Nat → Ticket 11 10 5
  | 0 => entry 582 c450_132_66 c439_122_61
  | 1 => entry 5159 c429_132_66 c418_122_61
  | 2 => entry 8181 c379_132_66 c368_122_61
  | _ => entry 7988 c367_132_66 c356_122_61
private def pr11_10_5i : List AQInterval := [⟨0, 375, 5, 1417208, 1868845, 75888085067, 65181630461, 0⟩, ⟨0, 388, 5, 1868846, 2307066, 0, 0, 0⟩, ⟨1, 362, 4, 2307067, 2954183, 334269912498, 321915006893, 0⟩, ⟨2, 322, 3, 2954184, 4511989, 481545209290, 470025443939, 0⟩, ⟨3, 270, 0, 4511990, 8400000, 0, 0, 0⟩]
private theorem pr11_10_5ok : Graded 11 10 5 :=
  ⟨4, pr11_10_5, pr11_10_5i, by decide +kernel⟩

private def pr12_10_5 : Nat → Ticket 12 10 5
  | 0 => entry 582 c450_132_66 c438_122_61
  | 1 => entry 5326 c447_132_66 c435_122_61
  | 2 => entry 8793 c417_132_66 c405_122_61
  | _ => entry 10544 c367_132_66 c355_122_61
private def pr12_10_5i : List AQInterval := [⟨0, 379, 5, 1548279, 2010703, 20173261556, 13317179276, 0⟩, ⟨0, 392, 5, 2010704, 2421210, 0, 0, 0⟩, ⟨1, 378, 4, 2421211, 3135319, 323994087615, 312893998391, 0⟩, ⟨2, 353, 3, 3135320, 4975400, 511375392771, 505109764732, 0⟩, ⟨3, 270, 0, 4975401, 8400000, 0, 0, 0⟩]
private theorem pr12_10_5ok : Graded 12 10 5 :=
  ⟨4, pr12_10_5, pr12_10_5i, by decide +kernel⟩

private def pr13_10_5 : Nat → Ticket 13 10 5
  | 0 => entry 582 c450_132_66 c437_122_61
  | 1 => entry 5352 c450_132_66 c437_122_61
  | 2 => entry 8793 c417_132_66 c404_122_61
  | _ => entry 10544 c367_132_66 c354_122_61
private def pr13_10_5i : List AQInterval := [⟨0, 382, 5, 1679350, 2114328, 24793701433, 17443020154, 0⟩, ⟨0, 395, 5, 2114329, 2499188, 0, 0, 0⟩, ⟨1, 382, 4, 2499189, 3214747, 308604341745, 294962248805, 0⟩, ⟨2, 354, 3, 3214748, 4908052, 553118312150, 544724526542, 0⟩, ⟨3, 270, 0, 4908053, 8400000, 0, 0, 0⟩]
private theorem pr13_10_5ok : Graded 13 10 5 :=
  ⟨4, pr13_10_5, pr13_10_5i, by decide +kernel⟩

private def pr14_10_5 : Nat → Ticket 14 10 5
  | 0 => entry 585 c450_135_66 c436_125_61
  | 1 => entry 5277 c439_135_66 c425_125_61
  | 2 => entry 7109 c450_135_66 c436_125_61
  | _ => entry 8180 c375_135_66 c361_125_61
private def pr14_10_5i : List AQInterval := [⟨0, 386, 5, 1810421, 2239748, 14505681818, 7104134687, 0⟩, ⟨0, 398, 5, 2239749, 2604873, 0, 0, 0⟩, ⟨1, 376, 4, 2604874, 3254657, 335185169044, 306702573101, 0⟩, ⟨2, 399, 4, 3254658, 4426596, 0, 0, 0⟩, ⟨3, 276, 0, 4426597, 8400000, 0, 0, 0⟩]
private theorem pr14_10_5ok : Graded 14 10 5 :=
  ⟨4, pr14_10_5, pr14_10_5i, by decide +kernel⟩

private def pr15_10_5 : Nat → Ticket 15 10 5
  | 0 => entry 582 c450_132_66 c435_122_61
  | 1 => entry 5326 c447_132_66 c432_122_61
  | 2 => entry 7064 c450_132_66 c435_122_61
  | _ => entry 7988 c367_132_66 c352_122_61
private def pr15_10_5i : List AQInterval := [⟨0, 390, 5, 1941492, 2363128, 0, 0, 0⟩, ⟨0, 402, 5, 2363129, 2648342, 0, 0, 0⟩, ⟨1, 382, 4, 2648343, 3329532, 208238242294, 200573566131, 0⟩, ⟨2, 400, 4, 3329533, 4412020, 0, 0, 0⟩, ⟨3, 270, 0, 4412021, 8400000, 0, 0, 0⟩]
private theorem pr15_10_5ok : Graded 15 10 5 :=
  ⟨4, pr15_10_5, pr15_10_5i, by decide +kernel⟩

private def pr16_10_5 : Nat → Ticket 16 10 5
  | 0 => entry 585 c450_135_66 c434_125_61
  | 1 => entry 5163 c427_135_66 c411_125_61
  | 2 => entry 7109 c450_135_66 c434_125_61
  | _ => entry 6197 c375_135_66 c359_125_61
private def pr16_10_5i : List AQInterval := [⟨0, 393, 5, 2072563, 2463323, 0, 0, 0⟩, ⟨0, 404, 5, 2463324, 2743402, 0, 0, 0⟩, ⟨1, 370, 4, 2743403, 3379947, 222049936961, 213720673846, 0⟩, ⟨2, 401, 4, 3379948, 4469502, 0, 0, 0⟩, ⟨3, 276, 0, 4469503, 8400000, 1481060763977, 1480474862209, 0⟩]
private theorem pr16_10_5ok : Graded 16 10 5 :=
  ⟨4, pr16_10_5, pr16_10_5i, by decide +kernel⟩

private def pr17_10_5 : Nat → Ticket 17 10 5
  | 0 => entry 585 c450_135_66 c433_125_61
  | 1 => entry 5075 c417_135_66 c400_125_61
  | 2 => entry 6965 c439_135_66 c422_125_61
  | _ => entry 8180 c375_135_66 c358_125_61
private def pr17_10_5i : List AQInterval := [⟨0, 397, 5, 2203634, 2575798, 0, 0, 0⟩, ⟨0, 407, 5, 2575799, 2793140, 0, 0, 0⟩, ⟨1, 363, 4, 2793141, 3348311, 185833062734, 177216594982, 0⟩, ⟨2, 392, 4, 3348312, 4366659, 0, 0, 0⟩, ⟨3, 296, 1, 4366660, 8400000, 1192411074935, 1190900198427, 0⟩]
private theorem pr17_10_5ok : Graded 17 10 5 :=
  ⟨4, pr17_10_5, pr17_10_5i, by decide +kernel⟩

private def pr18_10_5 : Nat → Ticket 18 10 5
  | 0 => entry 540 c417_123_60 c399_113_55
  | 1 => entry 3993 c450_123_60 c432_113_55
  | 2 => entry 5270 c450_123_60 c432_113_55
  | 3 => entry 8380 c400_123_60 c382_113_55
  | _ => entry 9820 c342_123_60 c324_113_55
private def pr18_10_5i : List AQInterval := [⟨0, 363, 4, 2334705, 2736917, 173270864107, 162864512261, 0⟩, ⟨1, 387, 4, 2736918, 3230498, 33040064607, 27788480074, 0⟩, ⟨2, 398, 4, 3230499, 3902898, 0, 0, 0⟩, ⟨3, 354, 3, 3902899, 5736056, 92366612937, 88831224389, 0⟩, ⟨4, 251, 0, 5736057, 8400000, 0, 0, 0⟩]
private theorem pr18_10_5ok : Graded 18 10 5 :=
  ⟨5, pr18_10_5, pr18_10_5i, by decide +kernel⟩

private def pr19_10_5 : Nat → Ticket 19 10 5
  | 0 => entry 540 c417_123_60 c398_113_55
  | 1 => entry 4961 c417_123_60 c398_113_55
  | 2 => entry 5772 c353_123_60 c334_113_55
  | 3 => entry 7619 c353_123_60 c334_113_55
  | _ => entry 12962 c342_123_60 c323_113_55
private def pr19_10_5i : List AQInterval := [⟨0, 366, 4, 2465776, 2906179, 114400835649, 106414093063, 0⟩, ⟨1, 365, 4, 2906180, 3415883, 0, 0, 0⟩, ⟨2, 311, 3, 3415884, 4335340, 225008647144, 217990090431, 0⟩, ⟨3, 302, 2, 4335341, 7129669, 383593715472, 381606146544, 0⟩, ⟨4, 251, 0, 7129670, 8400000, 0, 0, 0⟩]
private theorem pr19_10_5ok : Graded 19 10 5 :=
  ⟨5, pr19_10_5, pr19_10_5i, by decide +kernel⟩

private def pr20_10_5 : Nat → Ticket 20 10 5
  | 0 => entry 540 c417_123_60 c397_113_55
  | 1 => entry 3904 c437_123_60 c417_113_55
  | 2 => entry 5772 c353_123_60 c333_113_55
  | 3 => entry 10057 c353_123_60 c333_113_55
  | _ => entry 17109 c342_123_60 c322_113_55
private def pr20_10_5i : List AQInterval := [⟨0, 369, 4, 2596847, 3051827, 69000191116, 63616557680, 0⟩, ⟨1, 385, 4, 3051828, 3536759, 0, 0, 0⟩, ⟨2, 314, 3, 3536760, 4557103, 186334408532, 181052274366, 0⟩, ⟨3, 304, 2, 4557104, 8108423, 291148424780, 289347398339, 0⟩, ⟨4, 251, 0, 8108424, 8400000, 0, 0, 0⟩]
private theorem pr20_10_5ok : Graded 20 10 5 :=
  ⟨5, pr20_10_5, pr20_10_5i, by decide +kernel⟩

private def pr21_10_5 : Nat → Ticket 21 10 5
  | 0 => entry 544 c416_128_63 c395_118_58
  | 1 => entry 3912 c434_128_63 c413_118_58
  | 2 => entry 5311 c450_128_63 c429_118_58
  | 3 => entry 7922 c367_128_63 c346_118_58
  | _ => entry 10231 c356_128_63 c335_118_58
private def pr21_10_5i : List AQInterval := [⟨0, 371, 4, 2727918, 3093731, 169365627484, 158359522098, 0⟩, ⟨1, 383, 4, 3093732, 3552794, 10180623405, 7260332063, 0⟩, ⟨2, 405, 4, 3552795, 4203908, 0, 0, 0⟩, ⟨3, 335, 3, 4203909, 5914937, 0, 0, 0⟩, ⟨4, 262, 0, 5914938, 8400000, 0, 0, 0⟩]
private theorem pr21_10_5ok : Graded 21 10 5 :=
  ⟨5, pr21_10_5, pr21_10_5i, by decide +kernel⟩

private def pr22_10_5 : Nat → Ticket 22 10 5
  | 0 => entry 544 c416_128_63 c394_118_58
  | 1 => entry 4024 c450_128_63 c428_118_58
  | 2 => entry 4449 c356_128_63 c334_118_58
  | 3 => entry 8721 c416_128_63 c394_118_58
  | _ => entry 10231 c356_128_63 c334_118_58
private def pr22_10_5i : List AQInterval := [⟨0, 374, 4, 2858989, 3277081, 97455473276, 90200610643, 0⟩, ⟨1, 399, 4, 3277082, 3760352, 0, 0, 0⟩, ⟨2, 320, 3, 3760353, 4525749, 212915810391, 206551108726, 0⟩, ⟨3, 376, 3, 4525750, 6489667, 21514324682, 18094926288, 0⟩, ⟨4, 262, 0, 6489668, 8400000, 0, 0, 0⟩]
private theorem pr22_10_5ok : Graded 22 10 5 :=
  ⟨5, pr22_10_5, pr22_10_5i, by decide +kernel⟩

private def pr23_10_5 : Nat → Ticket 23 10 5
  | 0 => entry 549 c417_132_66 c394_122_61
  | 1 => entry 4035 c447_132_66 c424_122_61
  | 2 => entry 5326 c447_132_66 c424_122_61
  | 3 => entry 8181 c379_132_66 c356_122_61
  | _ => entry 7988 c367_132_66 c344_122_61
private def pr23_10_5i : List AQInterval := [⟨0, 377, 4, 2990060, 3318090, 168621363547, 150354548987, 0⟩, ⟨1, 397, 4, 3318091, 3756188, 19462671398, 37250441149, 0⟩, ⟨2, 407, 4, 3756189, 4385898, 0, 0, 0⟩, ⟨3, 346, 3, 4385899, 6128182, 0, 0, 0⟩, ⟨4, 270, 0, 6128183, 8400000, 0, 0, 0⟩]
private theorem pr23_10_5ok : Graded 23 10 5 :=
  ⟨5, pr23_10_5, pr23_10_5i, by decide +kernel⟩

private def pr24_10_5 : Nat → Ticket 24 10 5
  | 0 => entry 561 c429_132_66 c405_122_61
  | 1 => entry 4035 c447_132_66 c423_122_61
  | 2 => entry 6052 c367_132_66 c343_122_61
  | 3 => entry 8181 c379_132_66 c355_122_61
  | _ => entry 13918 c367_132_66 c343_122_61
private def pr24_10_5i : List AQInterval := [⟨0, 389, 4, 3121131, 3513362, 126106506810, 118588500214, 0⟩, ⟨1, 402, 4, 3513363, 3987756, 0, 0, 0⟩, ⟨2, 331, 3, 3987757, 5075068, 195690643791, 190406311113, 0⟩, ⟨3, 329, 2, 5075069, 8137773, 444041524571, 441627503438, 0⟩, ⟨4, 270, 0, 8137774, 8400000, 0, 0, 0⟩]
private theorem pr24_10_5ok : Graded 24 10 5 :=
  ⟨5, pr24_10_5, pr24_10_5i, by decide +kernel⟩

private def pr25_10_5 : Nat → Ticket 25 10 5
  | 0 => entry 558 c435_123_60 c410_113_55
  | 1 => entry 4509 c450_144_69 c425_134_64
  | 2 => entry 5670 c375_123_60 c350_113_55
  | _ => entry 8776 c391_123_60 c366_113_55
private def pr25_10_5i : List AQInterval := [⟨0, 397, 4, 3252202, 3617633, 0, 0, 0⟩, ⟨1, 406, 4, 3617634, 4136126, 125891917822, 117271083317, 0⟩, ⟨2, 341, 3, 4136127, 5321901, 64606435885, 61409757173, 0⟩, ⟨3, 343, 2, 5321902, 8400000, 445841704925, 442781921327, 0⟩]
private theorem pr25_10_5ok : Graded 25 10 5 :=
  ⟨4, pr25_10_5, pr25_10_5i, by decide +kernel⟩

private def pr26_10_5 : Nat → Ticket 26 10 5
  | 0 => entry 562 c427_135_66 c401_125_61
  | 1 => entry 4081 c450_135_66 c424_125_61
  | _ => entry 6197 c375_135_66 c349_125_61
private def pr26_10_5i : List AQInterval := [⟨0, 394, 4, 3383273, 3816633, 73711198940, 64899067281, 0⟩, ⟨1, 411, 4, 3816634, 4286796, 0, 0, 0⟩, ⟨2, 342, 3, 4286797, 5525002, 119384211047, 115448580445, 0⟩, ⟨2, 336, 2, 5525003, 8400000, 440169278552, 437613829968, 0⟩]
private theorem pr26_10_5ok : Graded 26 10 5 :=
  ⟨3, pr26_10_5, pr26_10_5i, by decide +kernel⟩

private def pr27_10_5 : Nat → Ticket 27 10 5
  | 0 => entry 582 c450_132_66 c423_122_61
  | 1 => entry 4035 c447_132_66 c420_122_61
  | 2 => entry 6198 c379_132_66 c352_122_61
  | _ => entry 7988 c367_132_66 c340_122_61
private def pr27_10_5i : List AQInterval := [⟨0, 414, 4, 3514344, 3929490, 64280427022, 57318647491, 0⟩, ⟨1, 411, 4, 3929491, 4293636, 0, 0, 0⟩, ⟨2, 344, 3, 4293637, 5434889, 105773032008, 101912702712, 0⟩, ⟨3, 327, 2, 5434890, 8400000, 399062133753, 396337789714, 0⟩]
private theorem pr27_10_5ok : Graded 27 10 5 :=
  ⟨4, pr27_10_5, pr27_10_5i, by decide +kernel⟩

private def pr28_10_5 : Nat → Ticket 28 10 5
  | 0 => entry 574 c439_135_66 c411_125_61
  | 1 => entry 4081 c450_135_66 c422_125_61
  | 2 => entry 4695 c375_135_66 c347_125_61
  | _ => entry 8180 c375_135_66 c347_125_61
private def pr28_10_5i : List AQInterval := [⟨0, 409, 4, 3645415, 4097755, 16790334364, 11013040801, 0⟩, ⟨1, 417, 4, 4097756, 4481771, 0, 0, 0⟩, ⟨2, 347, 3, 4481772, 5549424, 85940665469, 82275815276, 0⟩, ⟨3, 334, 2, 5549425, 8400000, 468506451420, 465229171917, 0⟩]
private theorem pr28_10_5ok : Graded 28 10 5 :=
  ⟨4, pr28_10_5, pr28_10_5i, by decide +kernel⟩

private def pr29_10_5 : Nat → Ticket 29 10 5
  | 0 => entry 574 c439_135_66 c410_125_61
  | 1 => entry 4081 c450_135_66 c421_125_61
  | 2 => entry 4800 c387_135_66 c358_125_61
  | _ => entry 8180 c375_135_66 c346_125_61
private def pr29_10_5i : List AQInterval := [⟨0, 412, 4, 3776486, 4215676, 0, 0, 0⟩, ⟨1, 420, 4, 4215677, 4565639, 0, 0, 0⟩, ⟨2, 357, 3, 4565640, 5629202, 121224892442, 116842197262, 0⟩, ⟨3, 335, 2, 5629203, 8400000, 492434691953, 487393110648, 0⟩]
private theorem pr29_10_5ok : Graded 29 10 5 :=
  ⟨4, pr29_10_5, pr29_10_5i, by decide +kernel⟩

private def pr30_10_5 : Nat → Ticket 30 10 5
  | 0 => entry 589 c445_144_69 c415_134_64
  | 1 => entry 4139 c450_144_69 c420_134_64
  | 2 => entry 5006 c400_144_69 c370_134_64
  | _ => entry 6607 c400_144_69 c370_134_64
private def pr30_10_5i : List AQInterval := [⟨0, 419, 4, 3907557, 4380430, 68952682914, 61858811810, 0⟩, ⟨1, 424, 4, 4380431, 4859813, 0, 0, 0⟩, ⟨2, 372, 3, 4859814, 6106843, 142914362609, 137563956135, 0⟩, ⟨3, 362, 2, 6106844, 8400000, 636926094972, 632095877068, 0⟩]
private theorem pr30_10_5ok : Graded 30 10 5 :=
  ⟨4, pr30_10_5, pr30_10_5i, by decide +kernel⟩

private def pr31_10_5 : Nat → Ticket 31 10 5
  | 0 => entry 583 c439_144_69 c408_134_64
  | 1 => entry 5851 c391_123_60 c360_113_55
  | 2 => entry 6634 c439_144_69 c408_134_64
  | _ => entry 10144 c450_144_69 c419_134_64
private def pr31_10_5i : List AQInterval := [⟨0, 418, 4, 4038628, 4530880, 0, 0, 0⟩, ⟨1, 357, 3, 4530881, 5494884, 45040494473, 41682431476, 0⟩, ⟨2, 412, 3, 5494885, 7241228, 79764738635, 74804982132, 0⟩, ⟨3, 331, 0, 7241229, 8400000, 0, 0, 0⟩]
private theorem pr31_10_5ok : Graded 31 10 5 :=
  ⟨4, pr31_10_5, pr31_10_5i, by decide +kernel⟩

private def pr32_10_5 : Nat → Ticket 32 10 5
  | 0 => entry 594 c450_144_69 c418_134_64
  | 1 => entry 3901 c391_123_60 c359_113_55
  | 2 => entry 6634 c439_144_69 c407_134_64
  | _ => entry 10144 c450_144_69 c418_134_64
private def pr32_10_5i : List AQInterval := [⟨0, 429, 4, 4169699, 4656333, 0, 0, 0⟩, ⟨1, 362, 3, 4656334, 5439650, 49513594216, 45925299969, 0⟩, ⟨2, 410, 3, 5439651, 7085718, 100227806340, 95325066706, 0⟩, ⟨3, 328, 0, 7085719, 8400000, 2333371077662, 2332401745685, 0⟩]
private theorem pr32_10_5ok : Graded 32 10 5 :=
  ⟨4, pr32_10_5, pr32_10_5i, by decide +kernel⟩

private def pr33_10_5 : Nat → Ticket 33 10 5
  | 0 => entry 594 c450_144_69 c417_134_64
  | 1 => entry 5851 c391_123_60 c358_113_55
  | 2 => entry 6634 c439_144_69 c406_134_64
  | _ => entry 10144 c450_144_69 c417_134_64
private def pr33_10_5i : List AQInterval := [⟨0, 432, 4, 4300770, 4762695, 0, 0, 0⟩, ⟨1, 361, 3, 4762696, 5720643, 0, 0, 0⟩, ⟨2, 416, 3, 5720644, 7484777, 2727223398, 0, 0⟩, ⟨3, 331, 0, 7484778, 8400000, 1431498832390, 1430638123078, 0⟩]
private theorem pr33_10_5ok : Graded 33 10 5 :=
  ⟨4, pr33_10_5, pr33_10_5i, by decide +kernel⟩

private def pr34_10_5 : Nat → Ticket 34 10 5
  | 0 => entry 465 c342_123_60 c308_113_55
  | 1 => entry 4810 c400_123_60 c366_113_55
  | _ => entry 7440 c342_123_60 c308_113_55
private def pr34_10_5i : List AQInterval := [⟨0, 330, 3, 4431841, 4991990, 4954413146, 1816804292, 0⟩, ⟨1, 372, 3, 4991991, 5807173, 0, 0, 0⟩, ⟨2, 311, 2, 5807174, 8400000, 107161794391, 105235491483, 0⟩]
private theorem pr34_10_5ok : Graded 34 10 5 :=
  ⟨3, pr34_10_5, pr34_10_5i, by decide +kernel⟩

private def pr35_10_5 : Nat → Ticket 35 10 5
  | 0 => entry 486 c363_123_60 c328_113_55
  | 1 => entry 4961 c417_123_60 c382_113_55
  | _ => entry 7440 c342_123_60 c307_113_55
private def pr35_10_5i : List AQInterval := [⟨0, 348, 3, 4562912, 5143526, 50433831983, 46900341447, 0⟩, ⟨1, 387, 3, 5143527, 5969610, 10441460680, 7158219163, 0⟩, ⟨2, 313, 2, 5969611, 8400000, 65653331298, 63830166843, 0⟩]
private theorem pr35_10_5ok : Graded 35 10 5 :=
  ⟨3, pr35_10_5, pr35_10_5i, by decide +kernel⟩

private def pr36_10_5 : Nat → Ticket 36 10 5
  | 0 => entry 484 c356_128_63 c320_118_58
  | 1 => entry 5006 c416_128_63 c380_118_58
  | _ => entry 4449 c356_128_63 c320_118_58
private def pr36_10_5i : List AQInterval := [⟨0, 345, 3, 4693983, 5346291, 11274054050, 8280567439, 0⟩, ⟨1, 390, 3, 5346292, 6282337, 0, 0, 0⟩, ⟨2, 332, 2, 6282338, 8400000, 230557594353, 227324119275, 0⟩]
private theorem pr36_10_5ok : Graded 36 10 5 :=
  ⟨3, pr36_10_5, pr36_10_5i, by decide +kernel⟩

private def pr37_10_5 : Nat → Ticket 37 10 5
  | 0 => entry 510 c375_135_66 c338_125_61
  | 1 => entry 5163 c427_135_66 c390_125_61
  | _ => entry 4695 c375_135_66 c338_125_61
private def pr37_10_5i : List AQInterval := [⟨0, 361, 3, 4825054, 5478468, 128165913371, 121465819555, 0⟩, ⟨1, 400, 3, 5478469, 6528446, 12244006760, 8280110199, 0⟩, ⟨2, 348, 2, 6528447, 8400000, 317553929881, 313013232782, 0⟩]
private theorem pr37_10_5ok : Graded 37 10 5 :=
  ⟨3, pr37_10_5, pr37_10_5i, by decide +kernel⟩

private def pr38_10_5 : Nat → Ticket 38 10 5
  | 0 => entry 499 c367_132_66 c329_122_61
  | 1 => entry 5159 c429_132_66 c391_122_61
  | _ => entry 4585 c367_132_66 c329_122_61
private def pr38_10_5i : List AQInterval := [⟨0, 358, 3, 4956125, 5697334, 828646468, 0, 0⟩, ⟨1, 406, 3, 5697335, 6733111, 0, 0, 0⟩, ⟨2, 345, 2, 6733112, 8400000, 153248608097, 150744538086, 0⟩]
private theorem pr38_10_5ok : Graded 38 10 5 :=
  ⟨3, pr38_10_5, pr38_10_5i, by decide +kernel⟩

private def pr39_10_5 : Nat → Ticket 39 10 5
  | 0 => entry 499 c367_132_66 c328_122_61
  | 1 => entry 5326 c447_132_66 c408_122_61
  | _ => entry 4585 c367_132_66 c328_122_61
private def pr39_10_5i : List AQInterval := [⟨0, 360, 3, 5087196, 5796357, 0, 0, 0⟩, ⟨1, 420, 3, 5796358, 6765608, 41733395409, 37186977148, 0⟩, ⟨2, 345, 2, 6765609, 8400000, 142770938441, 140260462282, 0⟩]
private theorem pr39_10_5ok : Graded 39 10 5 :=
  ⟨3, pr39_10_5, pr39_10_5i, by decide +kernel⟩

private def pr40_10_5 : Nat → Ticket 40 10 5
  | 0 => entry 514 c391_123_60 c351_113_55
  | 1 => entry 4423 c439_144_69 c399_134_64
  | _ => entry 5851 c391_123_60 c351_113_55
private def pr40_10_5i : List AQInterval := [⟨0, 379, 3, 5218267, 5739149, 5232518071, 2037096637, 0⟩, ⟨1, 415, 3, 5739150, 6794003, 103855376626, 98204852363, 0⟩, ⟨2, 360, 2, 6794004, 8400000, 297416256510, 289791583514, 0⟩]
private theorem pr40_10_5ok : Graded 40 10 5 :=
  ⟨3, pr40_10_5, pr40_10_5i, by decide +kernel⟩

private def pr41_10_5 : Nat → Ticket 41 10 5
  | 0 => entry 514 c391_123_60 c350_113_55
  | 1 => entry 4558 c305_96_46 c264_86_41
  | _ => entry 5851 c391_123_60 c350_113_55
private def pr41_10_5i : List AQInterval := [⟨0, 381, 3, 5349338, 5818977, 0, 0, 0⟩, ⟨1, 284, 2, 5818978, 6879636, 0, 0, 0⟩, ⟨2, 361, 2, 6879637, 8400000, 270413032361, 265034997159, 0⟩]
private theorem pr41_10_5ok : Graded 41 10 5 :=
  ⟨3, pr41_10_5, pr41_10_5i, by decide +kernel⟩

private def pr42_10_5 : Nat → Ticket 42 10 5
  | 0 => entry 544 c400_144_69 c358_134_64
  | 1 => entry 5463 c450_144_69 c408_134_64
  | _ => entry 6607 c400_144_69 c358_134_64
private def pr42_10_5i : List AQInterval := [⟨0, 390, 3, 5480409, 6321924, 38771458736, 34581385028, 0⟩, ⟨1, 432, 3, 6321925, 7553437, 0, 0, 0⟩, ⟨2, 378, 2, 7553438, 8400000, 153140393555, 150034253157, 0⟩]
private theorem pr42_10_5ok : Graded 42 10 5 :=
  ⟨3, pr42_10_5, pr42_10_5i, by decide +kernel⟩

private def pr43_10_5 : Nat → Ticket 43 10 5
  | 0 => entry 544 c400_144_69 c357_134_64
  | 1 => entry 5463 c450_144_69 c407_134_64
  | _ => entry 6607 c400_144_69 c357_134_64
private def pr43_10_5i : List AQInterval := [⟨0, 393, 3, 5611480, 6508656, 0, 0, 0⟩, ⟨1, 435, 3, 6508657, 7698530, 0, 0, 0⟩, ⟨2, 380, 2, 7698531, 8400000, 114744015836, 111773026533, 0⟩]
private theorem pr43_10_5ok : Graded 43 10 5 :=
  ⟨3, pr43_10_5, pr43_10_5i, by decide +kernel⟩

private def pr44_10_5 : Nat → Ticket 44 10 5
  | 0 => entry 544 c400_144_69 c356_134_64
  | 1 => entry 5463 c450_144_69 c406_134_64
  | _ => entry 6607 c400_144_69 c356_134_64
private def pr44_10_5i : List AQInterval := [⟨0, 395, 3, 5742551, 6612758, 0, 0, 0⟩, ⟨1, 437, 3, 6612759, 7781142, 0, 0, 0⟩, ⟨2, 380, 2, 7781143, 8400000, 58909526616, 56104715562, 0⟩]
private theorem pr44_10_5ok : Graded 44 10 5 :=
  ⟨3, pr44_10_5, pr44_10_5i, by decide +kernel⟩

private def pr45_10_5 : Nat → Ticket 45 10 5
  | 0 => entry 532 c404_128_63 c359_118_58
  | 1 => entry 3371 c356_128_63 c311_118_58
  | _ => entry 4449 c356_128_63 c311_118_58
private def pr45_10_5i : List AQInterval := [⟨0, 400, 3, 5873622, 6359347, 0, 0, 0⟩, ⟨1, 329, 2, 6359348, 7702588, 241533334885, 236805412197, 0⟩, ⟨2, 348, 2, 7702589, 8400000, 0, 0, 0⟩]
private theorem pr45_10_5ok : Graded 45 10 5 :=
  ⟨3, pr45_10_5, pr45_10_5i, by decide +kernel⟩

private def pr46_10_5 : Nat → Ticket 46 10 5
  | 0 => entry 583 c439_144_69 c393_134_64
  | _ => entry 5670 c375_123_60 c329_113_55
private def pr46_10_5i : List AQInterval := [⟨0, 428, 3, 6004693, 6750106, 177674406570, 169588814440, 0⟩, ⟨1, 346, 2, 6750107, 8400000, 217664774957, 213070447882, 0⟩]
private theorem pr46_10_5ok : Graded 46 10 5 :=
  ⟨2, pr46_10_5, pr46_10_5i, by decide +kernel⟩

private def pr47_10_5 : Nat → Ticket 47 10 5
  | 0 => entry 583 c439_144_69 c392_134_64
  | _ => entry 3780 c375_123_60 c328_113_55
private def pr47_10_5i : List AQInterval := [⟨0, 430, 3, 6135764, 6933278, 96151514288, 89659449021, 0⟩, ⟨1, 350, 2, 6933279, 8400000, 195684028313, 192093274372, 0⟩]
private theorem pr47_10_5ok : Graded 47 10 5 :=
  ⟨2, pr47_10_5, pr47_10_5i, by decide +kernel⟩

private def pr48_10_5 : Nat → Ticket 48 10 5
  | 0 => entry 2452 c342_123_60 c294_113_55
  | _ => entry 3236 c342_123_60 c294_113_55
private def pr48_10_5i : List AQInterval := [⟨0, 317, 2, 6266835, 7215731, 164264158969, 161268556418, 0⟩, ⟨1, 331, 2, 7215732, 8400000, 0, 0, 0⟩]
private theorem pr48_10_5ok : Graded 48 10 5 :=
  ⟨2, pr48_10_5, pr48_10_5i, by decide +kernel⟩

private def pr49_10_5 : Nat → Ticket 49 10 5
  | _ => entry 3236 c342_123_60 c293_113_55
private def pr49_10_5i : List AQInterval := [⟨0, 317, 2, 6397906, 7528664, 100127882103, 98006318814, 0⟩, ⟨0, 335, 2, 7528665, 8400000, 0, 0, 0⟩]
private theorem pr49_10_5ok : Graded 49 10 5 :=
  ⟨1, pr49_10_5, pr49_10_5i, by decide +kernel⟩

private def pr50_10_5 : Nat → Ticket 50 10 5
  | _ => entry 2554 c356_128_63 c306_118_58
private def pr50_10_5i : List AQInterval := [⟨0, 330, 2, 6528977, 7532654, 213845403833, 209629509235, 0⟩, ⟨0, 346, 2, 7532655, 8400000, 0, 0, 0⟩]
private theorem pr50_10_5ok : Graded 50 10 5 :=
  ⟨1, pr50_10_5, pr50_10_5i, by decide +kernel⟩

private def pr51_10_5 : Nat → Ticket 51 10 5
  | 0 => entry 594 c450_144_69 c399_134_64
  | _ => entry 4761 c395_123_60 c344_113_55
private def pr51_10_5i : List AQInterval := [⟨0, 447, 3, 6660048, 7446204, 0, 0, 0⟩, ⟨1, 368, 2, 7446205, 8400000, 190234325222, 186795875581, 0⟩]
private theorem pr51_10_5ok : Graded 51 10 5 :=
  ⟨2, pr51_10_5, pr51_10_5i, by decide +kernel⟩

private def pr52_10_5 : Nat → Ticket 52 10 5
  | 0 => entry 465 c342_123_60 c290_113_55
  | _ => entry 4271 c342_123_60 c290_113_55
private def pr52_10_5i : List AQInterval := [⟨0, 331, 2, 6791119, 8125699, 74366945242, 72062616743, 0⟩, ⟨1, 341, 2, 8125700, 8400000, 0, 0, 0⟩]
private theorem pr52_10_5ok : Graded 52 10 5 :=
  ⟨2, pr52_10_5, pr52_10_5i, by decide +kernel⟩

private def pr53_10_5 : Nat → Ticket 53 10 5
  | 0 => entry 465 c342_123_60 c289_113_55
  | _ => entry 4271 c342_123_60 c289_113_55
private def pr53_10_5i : List AQInterval := [⟨0, 333, 2, 6922190, 8332856, 45122556477, 43241253162, 0⟩, ⟨1, 344, 2, 8332857, 8400000, 0, 0, 0⟩]
private theorem pr53_10_5ok : Graded 53 10 5 :=
  ⟨2, pr53_10_5, pr53_10_5i, by decide +kernel⟩

private def pr54_10_5 : Nat → Ticket 54 10 5
  | _ => entry 465 c342_123_60 c288_113_55
private def pr54_10_5i : List AQInterval := [⟨0, 333, 2, 7053261, 8400000, 0, 0, 0⟩]
private theorem pr54_10_5ok : Graded 54 10 5 :=
  ⟨1, pr54_10_5, pr54_10_5i, by decide +kernel⟩

private def pr55_10_5 : Nat → Ticket 55 10 5
  | _ => entry 484 c356_128_63 c301_118_58
private def pr55_10_5i : List AQInterval := [⟨0, 342, 2, 7184332, 8400000, 29020435231, 26971133285, 0⟩]
private theorem pr55_10_5ok : Graded 55 10 5 :=
  ⟨1, pr55_10_5, pr55_10_5i, by decide +kernel⟩

private def pr56_10_5 : Nat → Ticket 56 10 5
  | _ => entry 484 c356_128_63 c300_118_58
private def pr56_10_5i : List AQInterval := [⟨0, 343, 2, 7315403, 8400000, 0, 0, 0⟩]
private theorem pr56_10_5ok : Graded 56 10 5 :=
  ⟨1, pr56_10_5, pr56_10_5i, by decide +kernel⟩

private def pr57_10_5 : Nat → Ticket 57 10 5
  | _ => entry 484 c356_128_63 c299_118_58
private def pr57_10_5i : List AQInterval := [⟨0, 345, 2, 7446474, 8400000, 0, 0, 0⟩]
private theorem pr57_10_5ok : Graded 57 10 5 :=
  ⟨1, pr57_10_5, pr57_10_5i, by decide +kernel⟩

private def pr58_10_5 : Nat → Ticket 58 10 5
  | _ => entry 484 c356_128_63 c298_118_58
private def pr58_10_5i : List AQInterval := [⟨0, 346, 2, 7577545, 8400000, 0, 0, 0⟩]
private theorem pr58_10_5ok : Graded 58 10 5 :=
  ⟨1, pr58_10_5, pr58_10_5i, by decide +kernel⟩

private def pr59_10_5 : Nat → Ticket 59 10 5
  | _ => entry 498 c375_123_60 c316_113_55
private def pr59_10_5i : List AQInterval := [⟨0, 362, 2, 7708616, 8400000, 66561951653, 64133880163, 0⟩]
private theorem pr59_10_5ok : Graded 59 10 5 :=
  ⟨1, pr59_10_5, pr59_10_5i, by decide +kernel⟩

private def pr60_10_5 : Nat → Ticket 60 10 5
  | _ => entry 484 c356_128_63 c296_118_58
private def pr60_10_5i : List AQInterval := [⟨0, 349, 2, 7839687, 8400000, 0, 0, 0⟩]
private theorem pr60_10_5ok : Graded 60 10 5 :=
  ⟨1, pr60_10_5, pr60_10_5i, by decide +kernel⟩

theorem group_10_5 (d : Nat) (h1 : 5 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 10 5) : Graded d 10 5 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact pr5_10_5ok
  | 6 => exact pr6_10_5ok
  | 7 => exact pr7_10_5ok
  | 8 => exact pr8_10_5ok
  | 9 => exact pr9_10_5ok
  | 10 => exact pr10_10_5ok
  | 11 => exact pr11_10_5ok
  | 12 => exact pr12_10_5ok
  | 13 => exact pr13_10_5ok
  | 14 => exact pr14_10_5ok
  | 15 => exact pr15_10_5ok
  | 16 => exact pr16_10_5ok
  | 17 => exact pr17_10_5ok
  | 18 => exact pr18_10_5ok
  | 19 => exact pr19_10_5ok
  | 20 => exact pr20_10_5ok
  | 21 => exact pr21_10_5ok
  | 22 => exact pr22_10_5ok
  | 23 => exact pr23_10_5ok
  | 24 => exact pr24_10_5ok
  | 25 => exact pr25_10_5ok
  | 26 => exact pr26_10_5ok
  | 27 => exact pr27_10_5ok
  | 28 => exact pr28_10_5ok
  | 29 => exact pr29_10_5ok
  | 30 => exact pr30_10_5ok
  | 31 => exact pr31_10_5ok
  | 32 => exact pr32_10_5ok
  | 33 => exact pr33_10_5ok
  | 34 => exact pr34_10_5ok
  | 35 => exact pr35_10_5ok
  | 36 => exact pr36_10_5ok
  | 37 => exact pr37_10_5ok
  | 38 => exact pr38_10_5ok
  | 39 => exact pr39_10_5ok
  | 40 => exact pr40_10_5ok
  | 41 => exact pr41_10_5ok
  | 42 => exact pr42_10_5ok
  | 43 => exact pr43_10_5ok
  | 44 => exact pr44_10_5ok
  | 45 => exact pr45_10_5ok
  | 46 => exact pr46_10_5ok
  | 47 => exact pr47_10_5ok
  | 48 => exact pr48_10_5ok
  | 49 => exact pr49_10_5ok
  | 50 => exact pr50_10_5ok
  | 51 => exact pr51_10_5ok
  | 52 => exact pr52_10_5ok
  | 53 => exact pr53_10_5ok
  | 54 => exact pr54_10_5ok
  | 55 => exact pr55_10_5ok
  | 56 => exact pr56_10_5ok
  | 57 => exact pr57_10_5ok
  | 58 => exact pr58_10_5ok
  | 59 => exact pr59_10_5ok
  | 60 => exact pr60_10_5ok
  | _ + 61 => omega

end
end Koala7049
