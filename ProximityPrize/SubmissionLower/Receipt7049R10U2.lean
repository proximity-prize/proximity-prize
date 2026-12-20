import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_10_2 : Nat → Ticket 8 10 2
  | 0 => entry 558 c435_123_60 c427_113_58
  | 1 => entry 4234 c435_123_60 c427_113_58
  | 2 => entry 6351 c435_123_60 c427_113_58
  | _ => entry 9702 c432_136_64 c424_126_62
private def pr8_10_2i : List AQInterval := [⟨0, 353, 5, 1023995, 1513836, 22118795004, 16549913779, 0⟩, ⟨1, 358, 5, 1513837, 1967957, 0, 0, 0⟩, ⟨2, 359, 4, 1967958, 2912085, 177949240837, 171545507236, 0⟩, ⟨3, 328, 1, 2912086, 8400000, 1681145718023, 1679074535249, 0⟩]
private theorem pr8_10_2ok : Graded 8 10 2 :=
  ⟨4, pr8_10_2, pr8_10_2i, by decide +kernel⟩

private def pr9_10_2 : Nat → Ticket 9 10 2
  | 0 => entry 558 c435_123_60 c426_113_58
  | 1 => entry 4447 c450_136_64 c441_126_62
  | 2 => entry 6351 c435_123_60 c426_113_58
  | _ => entry 8776 c391_123_60 c382_113_58
private def pr9_10_2i : List AQInterval := [⟨0, 357, 5, 1155066, 1647076, 0, 0, 0⟩, ⟨1, 372, 5, 1647077, 2107118, 115167671347, 100682363722, 0⟩, ⟨2, 362, 4, 2107119, 3061873, 124352052071, 118517081657, 0⟩, ⟨3, 300, 1, 3061874, 8400000, 1198951506113, 1197006765694, 0⟩]
private theorem pr9_10_2ok : Graded 9 10 2 :=
  ⟨4, pr9_10_2, pr9_10_2i, by decide +kernel⟩

private def pr10_10_2 : Nat → Ticket 10 10 2
  | 0 => entry 518 c395_123_60 c385_113_58
  | 1 => entry 586 c450_136_64 c440_126_62
  | 2 => entry 4761 c395_123_60 c385_113_58
  | _ => entry 7114 c450_136_64 c440_126_62
private def pr10_10_2i : List AQInterval := [⟨0, 330, 5, 1286137, 1627843, 0, 0, 0⟩, ⟨1, 381, 5, 1627844, 2018682, 227744782608, 212607389324, 0⟩, ⟨2, 331, 4, 2018683, 2645138, 150916607401, 144585711199, 0⟩, ⟨3, 385, 4, 2645139, 3793079, 242987143857, 236169223292, 0⟩, ⟨3, 331, 0, 3793080, 8400000, 0, 0, 0⟩]
private theorem pr10_10_2ok : Graded 10 10 2 :=
  ⟨4, pr10_10_2, pr10_10_2i, by decide +kernel⟩

private def pr11_10_2 : Nat → Ticket 11 10 2
  | 0 => entry 586 c450_136_64 c439_126_62
  | 1 => entry 4084 c450_136_64 c439_126_62
  | _ => entry 7114 c450_136_64 c439_126_62
private def pr11_10_2i : List AQInterval := [⟨0, 375, 5, 1417208, 1773257, 293182858571, 277320126590, 0⟩, ⟨0, 385, 5, 1773258, 2187022, 134795791258, 125242256470, 0⟩, ⟨1, 389, 5, 2187023, 2705353, 0, 0, 0⟩, ⟨2, 386, 4, 2705354, 3815960, 231570802853, 224035754094, 0⟩, ⟨2, 331, 0, 3815961, 8400000, 0, 0, 0⟩]
private theorem pr11_10_2ok : Graded 11 10 2 :=
  ⟨3, pr11_10_2, pr11_10_2i, by decide +kernel⟩

private def pr12_10_2 : Nat → Ticket 12 10 2
  | 0 => entry 586 c450_136_64 c438_126_62
  | 1 => entry 5390 c450_136_64 c438_126_62
  | _ => entry 7114 c450_136_64 c438_126_62
private def pr12_10_2i : List AQInterval := [⟨0, 379, 5, 1548279, 1956999, 198390960481, 186251996270, 0⟩, ⟨0, 390, 5, 1957000, 2370113, 52919301391, 44431329745, 0⟩, ⟨1, 392, 5, 2370114, 2908843, 0, 0, 0⟩, ⟨2, 391, 4, 2908844, 4076977, 134117011356, 127524325789, 0⟩, ⟨2, 331, 0, 4076978, 8400000, 0, 0, 0⟩]
private theorem pr12_10_2ok : Graded 12 10 2 :=
  ⟨3, pr12_10_2, pr12_10_2i, by decide +kernel⟩

private def pr13_10_2 : Nat → Ticket 13 10 2
  | 0 => entry 586 c450_136_64 c437_126_62
  | 1 => entry 5390 c450_136_64 c437_126_62
  | _ => entry 7114 c450_136_64 c437_126_62
private def pr13_10_2i : List AQInterval := [⟨0, 382, 5, 1679350, 2077534, 136121757118, 122732272748, 0⟩, ⟨0, 394, 5, 2077535, 2510328, 10731765107, 3373255068, 0⟩, ⟨1, 396, 5, 2510329, 3015246, 0, 0, 0⟩, ⟨2, 393, 4, 3015247, 4170342, 83516900892, 77470996736, 0⟩, ⟨2, 331, 0, 4170343, 8400000, 0, 0, 0⟩]
private theorem pr13_10_2ok : Graded 13 10 2 :=
  ⟨3, pr13_10_2, pr13_10_2i, by decide +kernel⟩

private def pr14_10_2 : Nat → Ticket 14 10 2
  | 0 => entry 586 c450_136_64 c436_126_62
  | 1 => entry 5390 c450_136_64 c436_126_62
  | _ => entry 7114 c450_136_64 c436_126_62
private def pr14_10_2i : List AQInterval := [⟨0, 386, 5, 1810421, 2227281, 76165524764, 64678041679, 0⟩, ⟨0, 398, 5, 2227282, 2636964, 0, 0, 0⟩, ⟨1, 399, 5, 2636965, 3084294, 0, 0, 0⟩, ⟨2, 394, 4, 3084295, 4206863, 53176680787, 47143722496, 0⟩, ⟨2, 331, 0, 4206864, 8400000, 1286927036195, 1285924831243, 0⟩]
private theorem pr14_10_2ok : Graded 14 10 2 :=
  ⟨3, pr14_10_2, pr14_10_2i, by decide +kernel⟩

private def pr15_10_2 : Nat → Ticket 15 10 2
  | 0 => entry 586 c450_136_64 c435_126_62
  | 1 => entry 5390 c450_136_64 c435_126_62
  | _ => entry 9390 c450_136_64 c435_126_62
private def pr15_10_2i : List AQInterval := [⟨0, 390, 5, 1941492, 2370821, 16234441576, 8874108644, 0⟩, ⟨0, 402, 5, 2370822, 2751676, 0, 0, 0⟩, ⟨1, 402, 5, 2751677, 3147305, 0, 0, 0⟩, ⟨1, 398, 4, 3147306, 4102113, 109684386275, 103037078386, 0⟩, ⟨2, 348, 1, 4102114, 8400000, 1652365535802, 1650261831969, 0⟩]
private theorem pr15_10_2ok : Graded 15 10 2 :=
  ⟨3, pr15_10_2, pr15_10_2i, by decide +kernel⟩

private def pr16_10_2 : Nat → Ticket 16 10 2
  | 0 => entry 586 c450_136_64 c434_126_62
  | 1 => entry 5211 c430_136_64 c414_126_62
  | 2 => entry 7114 c450_136_64 c434_126_62
  | _ => entry 8230 c378_136_64 c362_126_62
private def pr16_10_2i : List AQInterval := [⟨0, 393, 5, 2072563, 2475133, 22825881067, 14403646536, 0⟩, ⟨0, 405, 5, 2475134, 2829743, 0, 0, 0⟩, ⟨1, 374, 4, 2829744, 3476398, 265600460857, 254463418770, 0⟩, ⟨2, 404, 4, 3476399, 4641634, 0, 0, 0⟩, ⟨3, 278, 0, 4641635, 8400000, 0, 0, 0⟩]
private theorem pr16_10_2ok : Graded 16 10 2 :=
  ⟨4, pr16_10_2, pr16_10_2i, by decide +kernel⟩

private def pr17_10_2 : Nat → Ticket 17 10 2
  | 0 => entry 586 c450_136_64 c433_126_62
  | 1 => entry 5390 c450_136_64 c433_126_62
  | _ => entry 7114 c450_136_64 c433_126_62
private def pr17_10_2i : List AQInterval := [⟨0, 397, 5, 2203634, 2603770, 0, 0, 0⟩, ⟨0, 408, 5, 2603771, 2899192, 0, 0, 0⟩, ⟨1, 390, 4, 2899193, 3521385, 338510325275, 321623225452, 0⟩, ⟨2, 404, 4, 3521386, 4618606, 0, 0, 0⟩, ⟨2, 329, 0, 4618607, 8400000, 2201232295755, 2200241740668, 0⟩]
private theorem pr17_10_2ok : Graded 17 10 2 :=
  ⟨3, pr17_10_2, pr17_10_2i, by decide +kernel⟩

private def pr18_10_2 : Nat → Ticket 18 10 2
  | 0 => entry 586 c450_136_64 c432_126_62
  | 1 => entry 5211 c430_136_64 c412_126_62
  | 2 => entry 7114 c450_136_64 c432_126_62
  | _ => entry 8230 c378_136_64 c360_126_62
private def pr18_10_2i : List AQInterval := [⟨0, 401, 5, 2334705, 2721217, 0, 0, 0⟩, ⟨0, 412, 5, 2721218, 2972143, 0, 0, 0⟩, ⟨1, 377, 4, 2972144, 3607251, 208016147331, 198902837145, 0⟩, ⟨2, 406, 4, 3607252, 4683397, 0, 0, 0⟩, ⟨3, 276, 0, 4683398, 8400000, 1791072584791, 1790402632424, 0⟩]
private theorem pr18_10_2ok : Graded 18 10 2 :=
  ⟨4, pr18_10_2, pr18_10_2i, by decide +kernel⟩

private def pr19_10_2 : Nat → Ticket 19 10 2
  | 0 => entry 518 c395_123_60 c376_113_58
  | 1 => entry 3607 c395_123_60 c376_113_58
  | 2 => entry 5390 c450_136_64 c431_126_62
  | 3 => entry 8294 c395_123_60 c376_113_58
  | _ => entry 9390 c450_136_64 c431_126_62
private def pr19_10_2i : List AQInterval := [⟨0, 350, 4, 2465776, 2869689, 99262846095, 92770160435, 0⟩, ⟨1, 350, 4, 2869690, 3267939, 0, 0, 0⟩, ⟨2, 399, 4, 3267940, 4060501, 97827774675, 90825574458, 0⟩, ⟨3, 353, 3, 4060502, 5908548, 30552318133, 27387798504, 0⟩, ⟨4, 331, 0, 5908549, 8400000, 0, 0, 0⟩]
private theorem pr19_10_2ok : Graded 19 10 2 :=
  ⟨5, pr19_10_2, pr19_10_2i, by decide +kernel⟩

private def pr20_10_2 : Nat → Ticket 20 10 2
  | 0 => entry 523 c400_123_60 c380_113_58
  | 1 => entry 3904 c437_123_60 c417_113_58
  | 2 => entry 5772 c353_123_60 c333_113_58
  | 3 => entry 10057 c353_123_60 c333_113_58
  | _ => entry 17109 c342_123_60 c322_113_58
private def pr20_10_2i : List AQInterval := [⟨0, 357, 4, 2596847, 3048257, 55375931496, 49919152804, 0⟩, ⟨1, 385, 4, 3048258, 3540004, 0, 0, 0⟩, ⟨2, 314, 3, 3540005, 4558052, 189648238456, 184328069515, 0⟩, ⟨3, 304, 2, 4558053, 8112495, 293279155679, 291477545786, 0⟩, ⟨4, 251, 0, 8112496, 8400000, 0, 0, 0⟩]
private theorem pr20_10_2ok : Graded 20 10 2 :=
  ⟨5, pr20_10_2, pr20_10_2i, by decide +kernel⟩

private def pr21_10_2 : Nat → Ticket 21 10 2
  | 0 => entry 518 c395_123_60 c374_113_58
  | 1 => entry 4761 c395_123_60 c374_113_58
  | 2 => entry 5463 c450_144_69 c429_134_67
  | 3 => entry 8294 c395_123_60 c374_113_58
  | _ => entry 9390 c450_136_64 c429_126_62
private def pr21_10_2i : List AQInterval := [⟨0, 355, 4, 2727918, 3119734, 4449815807, 177719213, 0⟩, ⟨1, 354, 4, 3119735, 3504443, 0, 0, 0⟩, ⟨2, 404, 4, 3504444, 4291436, 128102325514, 120120547013, 0⟩, ⟨3, 356, 3, 4291437, 6058027, 0, 0, 0⟩, ⟨4, 331, 0, 6058028, 8400000, 0, 0, 0⟩]
private theorem pr21_10_2ok : Graded 21 10 2 :=
  ⟨5, pr21_10_2, pr21_10_2i, by decide +kernel⟩

private def pr22_10_2 : Nat → Ticket 22 10 2
  | 0 => entry 558 c435_123_60 c413_113_58
  | 1 => entry 4312 c432_136_64 c410_126_62
  | 2 => entry 5670 c375_123_60 c353_113_58
  | _ => entry 9702 c432_136_64 c410_126_62
private def pr22_10_2i : List AQInterval := [⟨0, 388, 4, 2858989, 3298024, 46099469285, 40676899871, 0⟩, ⟨1, 387, 4, 3298025, 3856462, 113179354522, 105450910440, 0⟩, ⟨2, 337, 3, 3856463, 5022918, 173993741771, 168560093737, 0⟩, ⟨3, 369, 2, 5022919, 8400000, 854747325695, 850734642015, 0⟩]
private theorem pr22_10_2ok : Graded 22 10 2 :=
  ⟨4, pr22_10_2, pr22_10_2i, by decide +kernel⟩

private def pr23_10_2 : Nat → Ticket 23 10 2
  | 0 => entry 558 c435_123_60 c412_113_58
  | 1 => entry 4447 c450_136_64 c427_126_62
  | 2 => entry 5670 c375_123_60 c352_113_58
  | _ => entry 9702 c432_136_64 c409_126_62
private def pr23_10_2i : List AQInterval := [⟨0, 391, 4, 2990060, 3422647, 13042865675, 8359646001, 0⟩, ⟨1, 402, 4, 3422648, 3965102, 104793266778, 97119857173, 0⟩, ⟨2, 339, 3, 3965103, 5169108, 136689333826, 132277544943, 0⟩, ⟨3, 371, 2, 5169109, 8400000, 865621439993, 860074453318, 0⟩]
private theorem pr23_10_2ok : Graded 23 10 2 :=
  ⟨4, pr23_10_2, pr23_10_2i, by decide +kernel⟩

private def pr24_10_2 : Nat → Ticket 24 10 2
  | 0 => entry 558 c435_123_60 c411_113_58
  | 1 => entry 4447 c450_136_64 c426_126_62
  | 2 => entry 5670 c375_123_60 c351_113_58
  | _ => entry 9702 c432_136_64 c408_126_62
private def pr24_10_2i : List AQInterval := [⟨0, 394, 4, 3121131, 3531793, 0, 0, 0⟩, ⟨1, 405, 4, 3531794, 4102023, 69871280258, 63316910669, 0⟩, ⟨2, 341, 3, 4102024, 5340672, 77374160637, 73908459045, 0⟩, ⟨3, 373, 2, 5340673, 8400000, 797521260191, 793627511117, 0⟩]
private theorem pr24_10_2ok : Graded 24 10 2 :=
  ⟨4, pr24_10_2, pr24_10_2i, by decide +kernel⟩

private def pr25_10_2 : Nat → Ticket 25 10 2
  | 0 => entry 535 c412_123_60 c387_113_58
  | 1 => entry 4447 c450_136_64 c425_126_62
  | 2 => entry 5851 c391_123_60 c366_113_58
  | _ => entry 8776 c391_123_60 c366_113_58
private def pr25_10_2i : List AQInterval := [⟨0, 380, 4, 3252202, 3593147, 0, 0, 0⟩, ⟨1, 406, 4, 3593148, 4127998, 54254934601, 47540287781, 0⟩, ⟨2, 352, 3, 4127999, 5273839, 138820923330, 134270288296, 0⟩, ⟨3, 340, 2, 5273840, 8400000, 380314241207, 378057454800, 0⟩]
private theorem pr25_10_2ok : Graded 25 10 2 :=
  ⟨4, pr25_10_2, pr25_10_2i, by decide +kernel⟩

private def pr26_10_2 : Nat → Ticket 26 10 2
  | 0 => entry 562 c427_135_66 c401_125_64
  | 1 => entry 4081 c450_135_66 c424_125_64
  | _ => entry 6197 c375_135_66 c349_125_64
private def pr26_10_2i : List AQInterval := [⟨0, 394, 4, 3383273, 3810872, 85904341181, 77088063366, 0⟩, ⟨1, 411, 4, 3810873, 4291305, 0, 0, 0⟩, ⟨2, 342, 3, 4291306, 5528981, 120118321654, 116178878758, 0⟩, ⟨2, 336, 2, 5528982, 8400000, 438689206803, 436133752058, 0⟩]
private theorem pr26_10_2ok : Graded 26 10 2 :=
  ⟨3, pr26_10_2, pr26_10_2i, by decide +kernel⟩

private def pr27_10_2 : Nat → Ticket 27 10 2
  | 0 => entry 556 c420_136_64 c393_126_62
  | 1 => entry 4084 c450_136_64 c423_126_62
  | 2 => entry 4724 c378_136_64 c351_126_62
  | _ => entry 8230 c378_136_64 c351_126_62
private def pr27_10_2i : List AQInterval := [⟨0, 392, 4, 3514344, 3939454, 82861909351, 76008152936, 0⟩, ⟨1, 414, 4, 3939455, 4434198, 0, 0, 0⟩, ⟨2, 349, 3, 4434199, 5519550, 182327185943, 177470511645, 0⟩, ⟨3, 336, 2, 5519551, 8400000, 480886982798, 477804250290, 0⟩]
private theorem pr27_10_2ok : Graded 27 10 2 :=
  ⟨4, pr27_10_2, pr27_10_2i, by decide +kernel⟩

private def pr28_10_2 : Nat → Ticket 28 10 2
  | 0 => entry 556 c420_136_64 c392_126_62
  | 1 => entry 4084 c450_136_64 c422_126_62
  | 2 => entry 4724 c378_136_64 c350_126_62
  | _ => entry 8230 c378_136_64 c350_126_62
private def pr28_10_2i : List AQInterval := [⟨0, 395, 4, 3645415, 4092051, 22075661187, 16518711462, 0⟩, ⟨1, 417, 4, 4092052, 4540858, 0, 0, 0⟩, ⟨2, 350, 3, 4540859, 5633375, 107810870283, 103624183419, 0⟩, ⟨3, 337, 2, 5633376, 8400000, 445675244332, 442685226981, 0⟩]
private theorem pr28_10_2ok : Graded 28 10 2 :=
  ⟨4, pr28_10_2, pr28_10_2i, by decide +kernel⟩

private def pr29_10_2 : Nat → Ticket 29 10 2
  | 0 => entry 568 c432_136_64 c403_126_62
  | 1 => entry 3780 c375_123_60 c346_113_58
  | 2 => entry 6034 c394_136_64 c365_126_62
  | _ => entry 9702 c432_136_64 c403_126_62
private def pr29_10_2i : List AQInterval := [⟨0, 406, 4, 3776486, 4201151, 6541875115, 839720931, 0⟩, ⟨1, 342, 3, 4201152, 4818945, 148786828502, 138887095122, 0⟩, ⟨2, 367, 3, 4818946, 6261112, 72114508400, 67765199680, 0⟩, ⟨3, 386, 2, 6261113, 8400000, 613258753336, 610255181372, 0⟩]
private theorem pr29_10_2ok : Graded 29 10 2 :=
  ⟨4, pr29_10_2, pr29_10_2i, by decide +kernel⟩

private def pr30_10_2 : Nat → Ticket 30 10 2
  | 0 => entry 578 c442_136_64 c412_126_62
  | 1 => entry 4084 c450_136_64 c420_126_62
  | 2 => entry 4839 c390_136_64 c360_126_62
  | _ => entry 6235 c378_136_64 c348_126_62
private def pr30_10_2i : List AQInterval := [⟨0, 417, 4, 3907557, 4355205, 3167171432, 0, 0⟩, ⟨1, 423, 4, 4355206, 4724624, 0, 0, 0⟩, ⟨2, 362, 3, 4724625, 5840155, 116542336811, 112110782798, 0⟩, ⟨3, 340, 2, 5840156, 8400000, 448640085904, 445253274568, 0⟩]
private theorem pr30_10_2ok : Graded 30 10 2 :=
  ⟨4, pr30_10_2, pr30_10_2i, by decide +kernel⟩

private def pr31_10_2 : Nat → Ticket 31 10 2
  | 0 => entry 586 c450_136_64 c419_126_62
  | 1 => entry 4084 c450_136_64 c419_126_62
  | 2 => entry 4839 c390_136_64 c359_126_62
  | _ => entry 8230 c378_136_64 c347_126_62
private def pr31_10_2i : List AQInterval := [⟨0, 426, 4, 4038628, 4465116, 4473141279, 0, 0⟩, ⟨1, 425, 4, 4465117, 4766470, 0, 0, 0⟩, ⟨2, 362, 3, 4766471, 5833830, 96294632965, 92429149580, 0⟩, ⟨3, 339, 2, 5833831, 8400000, 497260353880, 491377042024, 0⟩]
private theorem pr31_10_2ok : Graded 31 10 2 :=
  ⟨4, pr31_10_2, pr31_10_2i, by decide +kernel⟩

private def pr32_10_2 : Nat → Ticket 32 10 2
  | 0 => entry 586 c450_136_64 c418_126_62
  | 1 => entry 3579 c378_136_64 c346_126_62
  | _ => entry 6235 c378_136_64 c346_126_62
private def pr32_10_2i : List AQInterval := [⟨0, 429, 4, 4169699, 4560643, 0, 0, 0⟩, ⟨1, 349, 3, 4560644, 5107020, 222059244866, 210623458480, 0⟩, ⟨2, 358, 3, 5107021, 6371911, 0, 0, 0⟩, ⟨2, 349, 2, 6371912, 8400000, 315242496460, 312514166445, 0⟩]
private theorem pr32_10_2ok : Graded 32 10 2 :=
  ⟨3, pr32_10_2, pr32_10_2i, by decide +kernel⟩

private def pr33_10_2 : Nat → Ticket 33 10 2
  | 0 => entry 586 c450_136_64 c417_126_62
  | 1 => entry 3579 c378_136_64 c345_126_62
  | 2 => entry 5012 c409_136_64 c376_126_62
  | _ => entry 6235 c378_136_64 c345_126_62
private def pr33_10_2i : List AQInterval := [⟨0, 432, 4, 4300770, 4637901, 0, 0, 0⟩, ⟨1, 351, 3, 4637902, 5264771, 186304707893, 179984163151, 0⟩, ⟨2, 385, 3, 5264772, 6508359, 0, 0, 0⟩, ⟨3, 350, 2, 6508360, 8400000, 252503142520, 250016954572, 0⟩]
private theorem pr33_10_2ok : Graded 33 10 2 :=
  ⟨4, pr33_10_2, pr33_10_2i, by decide +kernel⟩

private def pr34_10_2 : Nat → Ticket 34 10 2
  | 0 => entry 465 c342_123_60 c308_113_58
  | 1 => entry 4810 c400_123_60 c366_113_58
  | _ => entry 7440 c342_123_60 c308_113_58
private def pr34_10_2i : List AQInterval := [⟨0, 330, 3, 4431841, 4990088, 10401769421, 7071695643, 0⟩, ⟨1, 372, 3, 4990089, 5813506, 0, 0, 0⟩, ⟨2, 311, 2, 5813507, 8400000, 106576138267, 104649175304, 0⟩]
private theorem pr34_10_2ok : Graded 34 10 2 :=
  ⟨3, pr34_10_2, pr34_10_2i, by decide +kernel⟩

private def pr35_10_2 : Nat → Ticket 35 10 2
  | 0 => entry 476 c353_123_60 c318_113_58
  | 1 => entry 4961 c417_123_60 c382_113_58
  | _ => entry 7440 c342_123_60 c307_113_58
private def pr35_10_2i : List AQInterval := [⟨0, 340, 3, 4562912, 5144414, 2770547142, 0, 0⟩, ⟨1, 387, 3, 5144415, 5971108, 15327024782, 12042242842, 0⟩, ⟨2, 313, 2, 5971109, 8400000, 67863165278, 66039181795, 0⟩]
private theorem pr35_10_2ok : Graded 35 10 2 :=
  ⟨3, pr35_10_2, pr35_10_2i, by decide +kernel⟩

private def pr36_10_2 : Nat → Ticket 36 10 2
  | 0 => entry 498 c375_123_60 c339_113_58
  | 1 => entry 6034 c394_136_64 c358_126_62
  | _ => entry 8776 c391_123_60 c355_113_58
private def pr36_10_2i : List AQInterval := [⟨0, 359, 3, 4693983, 5234252, 82626446865, 77027509756, 0⟩, ⟨1, 371, 3, 5234253, 6369621, 0, 0, 0⟩, ⟨2, 353, 2, 6369622, 8400000, 320078801378, 315428208638, 0⟩]
private theorem pr36_10_2ok : Graded 36 10 2 :=
  ⟨3, pr36_10_2, pr36_10_2i, by decide +kernel⟩

private def pr37_10_2 : Nat → Ticket 37 10 2
  | 0 => entry 493 c370_123_60 c333_113_58
  | 1 => entry 4961 c417_123_60 c380_113_58
  | _ => entry 5637 c342_123_60 c305_113_58
private def pr37_10_2i : List AQInterval := [⟨0, 357, 3, 4825054, 5415144, 842802228, 0, 0⟩, ⟨1, 392, 3, 5415145, 6210683, 0, 0, 0⟩, ⟨2, 318, 2, 6210684, 8400000, 60702223057, 58830905932, 0⟩]
private theorem pr37_10_2ok : Graded 37 10 2 :=
  ⟨3, pr37_10_2, pr37_10_2i, by decide +kernel⟩

private def pr38_10_2 : Nat → Ticket 38 10 2
  | 0 => entry 498 c375_123_60 c337_113_58
  | 1 => entry 6034 c394_136_64 c356_126_62
  | _ => entry 8776 c391_123_60 c353_113_58
private def pr38_10_2i : List AQInterval := [⟨0, 364, 3, 4956125, 5587029, 0, 0, 0⟩, ⟨1, 377, 3, 5587030, 6665735, 0, 0, 0⟩, ⟨2, 358, 2, 6665736, 8400000, 278637707418, 274251658631, 0⟩]
private theorem pr38_10_2ok : Graded 38 10 2 :=
  ⟨3, pr38_10_2, pr38_10_2i, by decide +kernel⟩

private def pr39_10_2 : Nat → Ticket 39 10 2
  | 0 => entry 514 c378_136_64 c339_126_62
  | 1 => entry 5311 c442_136_64 c403_126_62
  | _ => entry 4724 c378_136_64 c339_126_62
private def pr39_10_2i : List AQInterval := [⟨0, 368, 3, 5087196, 5854850, 66244739428, 62251161848, 0⟩, ⟨1, 418, 3, 5854851, 6982830, 32836480596, 28292853648, 0⟩, ⟨2, 356, 2, 6982831, 8400000, 196570952875, 193517542732, 0⟩]
private theorem pr39_10_2ok : Graded 39 10 2 :=
  ⟨3, pr39_10_2, pr39_10_2i, by decide +kernel⟩

private def pr40_10_2 : Nat → Ticket 40 10 2
  | 0 => entry 514 c378_136_64 c338_126_62
  | 1 => entry 5390 c450_136_64 c410_126_62
  | _ => entry 6235 c378_136_64 c338_126_62
private def pr40_10_2i : List AQInterval := [⟨0, 370, 3, 5218267, 6007306, 9725318311, 6185551136, 0⟩, ⟨1, 426, 3, 6007307, 7107105, 32706565987, 28413601871, 0⟩, ⟨2, 357, 2, 7107106, 8400000, 139687546469, 136851578304, 0⟩]
private theorem pr40_10_2ok : Graded 40 10 2 :=
  ⟨3, pr40_10_2, pr40_10_2i, by decide +kernel⟩

private def pr41_10_2 : Nat → Ticket 41 10 2
  | 0 => entry 530 c394_136_64 c353_126_62
  | _ => entry 6468 c432_136_64 c391_126_62
private def pr41_10_2i : List AQInterval := [⟨0, 383, 3, 5349338, 6077821, 50940715630, 46572951740, 0⟩, ⟨1, 413, 3, 6077822, 7255086, 0, 0, 0⟩, ⟨1, 438, 3, 7255087, 8400000, 0, 0, 0⟩]
private theorem pr41_10_2ok : Graded 41 10 2 :=
  ⟨2, pr41_10_2, pr41_10_2i, by decide +kernel⟩

private def pr42_10_2 : Nat → Ticket 42 10 2
  | 0 => entry 526 c390_136_64 c348_126_62
  | 1 => entry 5311 c442_136_64 c400_126_62
  | _ => entry 6235 c378_136_64 c336_126_62
private def pr42_10_2i : List AQInterval := [⟨0, 383, 3, 5480409, 6262476, 0, 0, 0⟩, ⟨1, 425, 3, 6262477, 7331371, 0, 0, 0⟩, ⟨2, 359, 2, 7331372, 8400000, 57815565071, 55442238017, 0⟩]
private theorem pr42_10_2ok : Graded 42 10 2 :=
  ⟨3, pr42_10_2, pr42_10_2i, by decide +kernel⟩

private def pr43_10_2 : Nat → Ticket 43 10 2
  | 0 => entry 518 c395_123_60 c352_113_58
  | 1 => entry 4139 c450_144_69 c407_134_67
  | _ => entry 6284 c395_123_60 c352_113_58
private def pr43_10_2i : List AQInterval := [⟨0, 389, 3, 5611480, 5990992, 0, 0, 0⟩, ⟨1, 426, 3, 5990993, 6865382, 124143351505, 118133766783, 0⟩, ⟨2, 361, 2, 6865383, 8400000, 285959584247, 280763573207, 0⟩]
private theorem pr43_10_2ok : Graded 43 10 2 :=
  ⟨3, pr43_10_2, pr43_10_2i, by decide +kernel⟩

private def pr44_10_2 : Nat → Ticket 44 10 2
  | 0 => entry 537 c401_136_64 c357_126_62
  | 1 => entry 5390 c450_136_64 c406_126_62
  | _ => entry 4724 c378_136_64 c334_126_62
private def pr44_10_2i : List AQInterval := [⟨0, 396, 3, 5742551, 6535563, 0, 0, 0⟩, ⟨1, 435, 3, 6535564, 7532985, 0, 0, 0⟩, ⟨2, 362, 2, 7532986, 8400000, 27614828405, 25237876890, 0⟩]
private theorem pr44_10_2ok : Graded 44 10 2 :=
  ⟨3, pr44_10_2, pr44_10_2i, by decide +kernel⟩

private def pr45_10_2 : Nat → Ticket 45 10 2
  | 0 => entry 545 c409_136_64 c364_126_62
  | _ => entry 4724 c378_136_64 c333_126_62
private def pr45_10_2i : List AQInterval := [⟨0, 404, 3, 5873622, 6651176, 0, 0, 0⟩, ⟨1, 347, 2, 6651177, 8400000, 338931228123, 333621604275, 0⟩]
private theorem pr45_10_2ok : Graded 45 10 2 :=
  ⟨2, pr45_10_2, pr45_10_2i, by decide +kernel⟩

private def pr46_10_2 : Nat → Ticket 46 10 2
  | 0 => entry 551 c415_136_64 c369_126_62
  | _ => entry 5670 c375_123_60 c329_113_58
private def pr46_10_2i : List AQInterval := [⟨0, 410, 3, 6004693, 6735605, 0, 0, 0⟩, ⟨1, 346, 2, 6735606, 8400000, 248942981838, 243896705125, 0⟩]
private theorem pr46_10_2ok : Graded 46 10 2 :=
  ⟨2, pr46_10_2, pr46_10_2i, by decide +kernel⟩

private def pr47_10_2 : Nat → Ticket 47 10 2
  | 0 => entry 562 c427_135_66 c380_125_64
  | _ => entry 3557 c375_135_66 c328_125_64
private def pr47_10_2i : List AQInterval := [⟨0, 421, 3, 6135764, 6787413, 4855196182, 613152211, 0⟩, ⟨1, 348, 2, 6787414, 8400000, 267063915552, 263447391136, 0⟩]
private theorem pr47_10_2ok : Graded 47 10 2 :=
  ⟨2, pr47_10_2, pr47_10_2i, by decide +kernel⟩

private def pr48_10_2 : Nat → Ticket 48 10 2
  | 0 => entry 2452 c342_123_60 c294_113_58
  | _ => entry 3236 c342_123_60 c294_113_58
private def pr48_10_2i : List AQInterval := [⟨0, 317, 2, 6266835, 7208622, 169305784604, 166308466854, 0⟩, ⟨1, 331, 2, 7208623, 8400000, 0, 0, 0⟩]
private theorem pr48_10_2ok : Graded 48 10 2 :=
  ⟨2, pr48_10_2, pr48_10_2i, by decide +kernel⟩

private def pr49_10_2 : Nat → Ticket 49 10 2
  | _ => entry 3236 c342_123_60 c293_113_58
private def pr49_10_2i : List AQInterval := [⟨0, 317, 2, 6397906, 7527069, 103728172933, 101605384688, 0⟩, ⟨0, 335, 2, 7527070, 8400000, 0, 0, 0⟩]
private theorem pr49_10_2ok : Graded 49 10 2 :=
  ⟨1, pr49_10_2, pr49_10_2i, by decide +kernel⟩

private def pr50_10_2 : Nat → Ticket 50 10 2
  | 0 => entry 566 c430_136_64 c380_126_62
  | _ => entry 2055 c378_136_64 c328_126_62
private def pr50_10_2i : List AQInterval := [⟨0, 430, 3, 6528977, 7147018, 0, 0, 0⟩, ⟨1, 357, 2, 7147019, 8400000, 254332486768, 250569477041, 0⟩]
private theorem pr50_10_2ok : Graded 50 10 2 :=
  ⟨2, pr50_10_2, pr50_10_2i, by decide +kernel⟩

private def pr51_10_2 : Nat → Ticket 51 10 2
  | 0 => entry 566 c430_136_64 c379_126_62
  | _ => entry 1557 c378_136_64 c327_126_62
private def pr51_10_2i : List AQInterval := [⟨0, 432, 3, 6660048, 7218575, 0, 0, 0⟩, ⟨1, 358, 2, 7218576, 8400000, 230761506409, 226782606654, 0⟩]
private theorem pr51_10_2ok : Graded 51 10 2 :=
  ⟨2, pr51_10_2, pr51_10_2i, by decide +kernel⟩

private def pr52_10_2 : Nat → Ticket 52 10 2
  | 0 => entry 578 c442_136_64 c390_126_62
  | _ => entry 1557 c378_136_64 c326_126_62
private def pr52_10_2i : List AQInterval := [⟨0, 443, 3, 6791119, 7294373, 3368727453, 0, 0⟩, ⟨1, 359, 2, 7294374, 8400000, 205310343653, 201844897895, 0⟩]
private theorem pr52_10_2ok : Graded 52 10 2 :=
  ⟨2, pr52_10_2, pr52_10_2i, by decide +kernel⟩

private def pr53_10_2 : Nat → Ticket 53 10 2
  | _ => entry 2695 c375_135_66 c322_125_64
private def pr53_10_2i : List AQInterval := [⟨0, 348, 2, 6922190, 8063785, 265061438441, 259638232328, 0⟩, ⟨0, 366, 2, 8063786, 8400000, 0, 0, 0⟩]
private theorem pr53_10_2ok : Graded 53 10 2 :=
  ⟨1, pr53_10_2, pr53_10_2i, by decide +kernel⟩

private def pr54_10_2 : Nat → Ticket 54 10 2
  | _ => entry 465 c342_123_60 c288_113_58
private def pr54_10_2i : List AQInterval := [⟨0, 333, 2, 7053261, 8400000, 554148473, 0, 0⟩]
private theorem pr54_10_2ok : Graded 54 10 2 :=
  ⟨1, pr54_10_2, pr54_10_2i, by decide +kernel⟩

private def pr55_10_2 : Nat → Ticket 55 10 2
  | _ => entry 2712 c378_136_64 c323_126_62
private def pr55_10_2i : List AQInterval := [⟨0, 353, 2, 7184332, 8400000, 196064965061, 192573792668, 0⟩]
private theorem pr55_10_2ok : Graded 55 10 2 :=
  ⟨1, pr55_10_2, pr55_10_2i, by decide +kernel⟩

private def pr56_10_2 : Nat → Ticket 56 10 2
  | _ => entry 514 c378_136_64 c322_126_62
private def pr56_10_2i : List AQInterval := [⟨0, 359, 2, 7315403, 8400000, 206124208804, 202619004836, 0⟩]
private theorem pr56_10_2ok : Graded 56 10 2 :=
  ⟨1, pr56_10_2, pr56_10_2i, by decide +kernel⟩

private def pr57_10_2 : Nat → Ticket 57 10 2
  | _ => entry 1680 c375_123_60 c318_113_58
private def pr57_10_2i : List AQInterval := [⟨0, 356, 2, 7446474, 8400000, 108521836789, 105563301037, 0⟩]
private theorem pr57_10_2ok : Graded 57 10 2 :=
  ⟨1, pr57_10_2, pr57_10_2i, by decide +kernel⟩

private def pr58_10_2 : Nat → Ticket 58 10 2
  | _ => entry 498 c375_123_60 c317_113_58
private def pr58_10_2i : List AQInterval := [⟨0, 360, 2, 7577545, 8400000, 101758082010, 99050959267, 0⟩]
private theorem pr58_10_2ok : Graded 58 10 2 :=
  ⟨1, pr58_10_2, pr58_10_2i, by decide +kernel⟩

private def pr59_10_2 : Nat → Ticket 59 10 2
  | _ => entry 498 c375_123_60 c316_113_58
private def pr59_10_2i : List AQInterval := [⟨0, 362, 2, 7708616, 8400000, 70690461536, 68260986262, 0⟩]
private theorem pr59_10_2ok : Graded 59 10 2 :=
  ⟨1, pr59_10_2, pr59_10_2i, by decide +kernel⟩

private def pr60_10_2 : Nat → Ticket 60 10 2
  | _ => entry 2601 c391_123_60 c331_113_58
private def pr60_10_2i : List AQInterval := [⟨0, 370, 2, 7839687, 8400000, 163831986095, 159047314088, 0⟩]
private theorem pr60_10_2ok : Graded 60 10 2 :=
  ⟨1, pr60_10_2, pr60_10_2i, by decide +kernel⟩

theorem group_10_2 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 10 2) : Graded d 10 2 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact pr8_10_2ok
  | 9 => exact pr9_10_2ok
  | 10 => exact pr10_10_2ok
  | 11 => exact pr11_10_2ok
  | 12 => exact pr12_10_2ok
  | 13 => exact pr13_10_2ok
  | 14 => exact pr14_10_2ok
  | 15 => exact pr15_10_2ok
  | 16 => exact pr16_10_2ok
  | 17 => exact pr17_10_2ok
  | 18 => exact pr18_10_2ok
  | 19 => exact pr19_10_2ok
  | 20 => exact pr20_10_2ok
  | 21 => exact pr21_10_2ok
  | 22 => exact pr22_10_2ok
  | 23 => exact pr23_10_2ok
  | 24 => exact pr24_10_2ok
  | 25 => exact pr25_10_2ok
  | 26 => exact pr26_10_2ok
  | 27 => exact pr27_10_2ok
  | 28 => exact pr28_10_2ok
  | 29 => exact pr29_10_2ok
  | 30 => exact pr30_10_2ok
  | 31 => exact pr31_10_2ok
  | 32 => exact pr32_10_2ok
  | 33 => exact pr33_10_2ok
  | 34 => exact pr34_10_2ok
  | 35 => exact pr35_10_2ok
  | 36 => exact pr36_10_2ok
  | 37 => exact pr37_10_2ok
  | 38 => exact pr38_10_2ok
  | 39 => exact pr39_10_2ok
  | 40 => exact pr40_10_2ok
  | 41 => exact pr41_10_2ok
  | 42 => exact pr42_10_2ok
  | 43 => exact pr43_10_2ok
  | 44 => exact pr44_10_2ok
  | 45 => exact pr45_10_2ok
  | 46 => exact pr46_10_2ok
  | 47 => exact pr47_10_2ok
  | 48 => exact pr48_10_2ok
  | 49 => exact pr49_10_2ok
  | 50 => exact pr50_10_2ok
  | 51 => exact pr51_10_2ok
  | 52 => exact pr52_10_2ok
  | 53 => exact pr53_10_2ok
  | 54 => exact pr54_10_2ok
  | 55 => exact pr55_10_2ok
  | 56 => exact pr56_10_2ok
  | 57 => exact pr57_10_2ok
  | 58 => exact pr58_10_2ok
  | 59 => exact pr59_10_2ok
  | 60 => exact pr60_10_2ok
  | _ + 61 => omega

end
end Koala7049
