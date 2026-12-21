import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr13_15_2 : Nat → Ticket 13 15 2
  | 0 => entry 558 c435_123_60 c422_108_58
  | 1 => entry 6468 c432_136_64 c419_121_62
  | 2 => entry 9526 c435_123_60 c422_108_58
  | _ => entry 14553 c432_136_64 c419_121_62
private def pr13_15_2i : List AQInterval := [⟨0, 353, 3, 1661716, 2571616, 27534389568, 25199591718, 0⟩, ⟨1, 356, 3, 2571617, 3749316, 140028440660, 137296717188, 0⟩, ⟨3, 352, 2, 3749317, 6893050, 716590239680, 714500652533, 0⟩, ⟨3, 317, 0, 6893051, 8400000, 0, 0, 0⟩]
private theorem pr13_15_2ok : Graded 13 15 2 :=
  ⟨4, pr13_15_2, pr13_15_2i, by decide +kernel⟩

private def pr14_15_2 : Nat → Ticket 14 15 2
  | 0 => entry 573 c450_123_60 c436_108_58
  | 1 => entry 5270 c450_123_60 c436_108_58
  | 2 => entry 9820 c342_123_60 c328_108_58
  | _ => entry 12962 c342_123_60 c328_108_58
private def pr14_15_2i : List AQInterval := [⟨0, 367, 3, 1792787, 2774981, 9129060736, 6697583886, 0⟩, ⟨1, 374, 3, 2774982, 3729095, 0, 0, 0⟩, ⟨3, 287, 2, 3729096, 6446167, 279481708085, 278234593729, 0⟩, ⟨3, 251, 0, 6446168, 8400000, 0, 0, 0⟩]
private theorem pr14_15_2ok : Graded 14 15 2 :=
  ⟨4, pr14_15_2, pr14_15_2i, by decide +kernel⟩

private def pr15_15_2 : Nat → Ticket 15 15 2
  | 0 => entry 518 c395_123_60 c380_108_58
  | 1 => entry 4084 c450_136_64 c435_121_62
  | 2 => entry 7211 c450_144_69 c435_129_67
  | _ => entry 9390 c450_136_64 c435_121_62
private def pr15_15_2i : List AQInterval := [⟨0, 328, 3, 1923858, 2650541, 5808932823, 3715832473, 0⟩, ⟨1, 373, 3, 2650542, 3594631, 133622141271, 130733283263, 0⟩, ⟨2, 389, 3, 3594632, 5225711, 0, 0, 0⟩, ⟨3, 332, 0, 5225712, 8400000, 2155267250000, 2154534459135, 0⟩]
private theorem pr15_15_2ok : Graded 15 15 2 :=
  ⟨4, pr15_15_2, pr15_15_2i, by decide +kernel⟩

private def pr16_15_2 : Nat → Ticket 16 15 2
  | 0 => entry 558 c435_123_60 c419_108_58
  | 1 => entry 6670 c450_136_64 c434_121_62
  | 2 => entry 9526 c435_123_60 c419_108_58
  | _ => entry 14553 c432_136_64 c416_121_62
private def pr16_15_2i : List AQInterval := [⟨0, 360, 3, 2054929, 2951985, 0, 0, 0⟩, ⟨1, 376, 3, 2951986, 4255286, 56180283956, 11551454101, 0⟩, ⟨3, 360, 2, 4255287, 7482254, 645803520904, 643722999211, 0⟩, ⟨3, 317, 0, 7482255, 8400000, 0, 0, 0⟩]
private theorem pr16_15_2ok : Graded 16 15 2 :=
  ⟨4, pr16_15_2, pr16_15_2i, by decide +kernel⟩

private def pr17_15_2 : Nat → Ticket 17 15 2
  | 0 => entry 558 c435_123_60 c418_108_58
  | 1 => entry 6468 c432_136_64 c415_121_62
  | 2 => entry 9526 c435_123_60 c418_108_58
  | _ => entry 14553 c432_136_64 c415_121_62
private def pr17_15_2i : List AQInterval := [⟨0, 362, 3, 2186000, 3049307, 0, 0, 0⟩, ⟨1, 364, 3, 3049308, 4199229, 0, 0, 0⟩, ⟨3, 353, 2, 4199230, 7164744, 614019836801, 612002773286, 0⟩, ⟨3, 317, 0, 7164745, 8400000, 0, 0, 0⟩]
private theorem pr17_15_2ok : Graded 17 15 2 :=
  ⟨4, pr17_15_2, pr17_15_2i, by decide +kernel⟩

private def pr18_15_2 : Nat → Ticket 18 15 2
  | 0 => entry 586 c450_136_64 c432_121_62
  | 1 => entry 4084 c450_136_64 c432_121_62
  | 2 => entry 7114 c450_136_64 c432_121_62
  | _ => entry 9390 c450_136_64 c432_121_62
private def pr18_15_2i : List AQInterval := [⟨0, 376, 3, 2317071, 2983683, 352834587044, 349668070144, 0⟩, ⟨1, 378, 3, 2983684, 3885743, 60398505495, 57545909303, 0⟩, ⟨2, 393, 3, 3885744, 5216537, 0, 0, 0⟩, ⟨3, 356, 1, 5216538, 8400000, 1325076821195, 1323644479463, 0⟩]
private theorem pr18_15_2ok : Graded 18 15 2 :=
  ⟨4, pr18_15_2, pr18_15_2i, by decide +kernel⟩

private def pr19_15_2 : Nat → Ticket 19 15 2
  | 0 => entry 586 c450_136_64 c431_121_62
  | 1 => entry 5390 c450_136_64 c431_121_62
  | 2 => entry 7114 c450_136_64 c431_121_62
  | _ => entry 9390 c450_136_64 c431_121_62
private def pr19_15_2i : List AQInterval := [⟨0, 378, 3, 2448142, 3211286, 272062793100, 268968527373, 0⟩, ⟨1, 380, 3, 3211287, 4213458, 0, 0, 0⟩, ⟨2, 400, 3, 4213459, 5512558, 0, 0, 0⟩, ⟨3, 361, 1, 5512559, 8400000, 1334201852386, 1332751379746, 0⟩]
private theorem pr19_15_2ok : Graded 19 15 2 :=
  ⟨4, pr19_15_2, pr19_15_2i, by decide +kernel⟩

private def pr20_15_2 : Nat → Ticket 20 15 2
  | 0 => entry 586 c450_136_64 c430_121_62
  | 1 => entry 5390 c450_136_64 c430_121_62
  | 2 => entry 7114 c450_136_64 c430_121_62
  | _ => entry 9390 c450_136_64 c430_121_62
private def pr20_15_2i : List AQInterval := [⟨0, 380, 3, 2579213, 3364562, 234089157164, 231019039614, 0⟩, ⟨1, 383, 3, 3364563, 4371653, 0, 0, 0⟩, ⟨2, 402, 3, 4371654, 5571130, 0, 0, 0⟩, ⟨3, 359, 1, 5571131, 8400000, 1296232916485, 1294806618389, 0⟩]
private theorem pr20_15_2ok : Graded 20 15 2 :=
  ⟨4, pr20_15_2, pr20_15_2i, by decide +kernel⟩

private def pr21_15_2 : Nat → Ticket 21 15 2
  | 0 => entry 586 c450_136_64 c429_121_62
  | 1 => entry 5390 c450_136_64 c429_121_62
  | 2 => entry 7114 c450_136_64 c429_121_62
  | _ => entry 12394 c450_136_64 c429_121_62
private def pr21_15_2i : List AQInterval := [⟨0, 382, 3, 2710284, 3501837, 196136671246, 193090709064, 0⟩, ⟨1, 385, 3, 3501838, 4462737, 0, 0, 0⟩, ⟨2, 404, 3, 4462738, 5625559, 0, 0, 0⟩, ⟨3, 357, 1, 5625560, 8400000, 1282830875910, 1281416665086, 0⟩]
private theorem pr21_15_2ok : Graded 21 15 2 :=
  ⟨4, pr21_15_2, pr21_15_2i, by decide +kernel⟩

private def pr22_15_2 : Nat → Ticket 22 15 2
  | 0 => entry 586 c450_136_64 c428_121_62
  | 1 => entry 5390 c450_136_64 c428_121_62
  | 2 => entry 7114 c450_136_64 c428_121_62
  | _ => entry 9390 c450_136_64 c428_121_62
private def pr22_15_2i : List AQInterval := [⟨0, 384, 3, 2841355, 3631803, 158207685345, 155185884124, 0⟩, ⟨1, 387, 3, 3631804, 4550134, 0, 0, 0⟩, ⟨2, 405, 3, 4550135, 5635656, 0, 0, 0⟩, ⟨3, 394, 2, 5635657, 8400000, 511007350084, 508836173851, 0⟩]
private theorem pr22_15_2ok : Graded 22 15 2 :=
  ⟨4, pr22_15_2, pr22_15_2i, by decide +kernel⟩

private def pr23_15_2 : Nat → Ticket 23 15 2
  | 0 => entry 586 c450_136_64 c427_121_62
  | 1 => entry 5390 c450_136_64 c427_121_62
  | _ => entry 7114 c450_136_64 c427_121_62
private def pr23_15_2i : List AQInterval := [⟨0, 386, 3, 2972426, 3756140, 120302199460, 117304563994, 0⟩, ⟨1, 389, 3, 3756141, 4633631, 0, 0, 0⟩, ⟨2, 406, 3, 4633632, 5643162, 0, 0, 0⟩, ⟨2, 395, 2, 5643163, 8400000, 479728859467, 477575814142, 0⟩]
private theorem pr23_15_2ok : Graded 23 15 2 :=
  ⟨3, pr23_15_2, pr23_15_2i, by decide +kernel⟩

private def pr24_15_2 : Nat → Ticket 24 15 2
  | 0 => entry 586 c450_136_64 c426_121_62
  | 1 => entry 5541 c375_112_54 c351_97_52
  | 2 => entry 9702 c432_136_64 c408_121_62
  | _ => entry 7041 c375_112_54 c351_97_52
private def pr24_15_2i : List AQInterval := [⟨0, 389, 3, 3103497, 3935136, 84751399460, 81765851266, 0⟩, ⟨3, 315, 2, 3935137, 5342063, 196026195041, 194836983416, 0⟩, ⟨2, 374, 2, 5342064, 8400000, 387533858501, 385571187710, 0⟩]
private theorem pr24_15_2ok : Graded 24 15 2 :=
  ⟨4, pr24_15_2, pr24_15_2i, by decide +kernel⟩

private def pr25_15_2 : Nat → Ticket 25 15 2
  | 0 => entry 586 c450_136_64 c425_121_62
  | 1 => entry 5541 c375_112_54 c350_97_52
  | 2 => entry 9702 c432_136_64 c407_121_62
  | _ => entry 7041 c375_112_54 c350_97_52
private def pr25_15_2i : List AQInterval := [⟨0, 391, 3, 3234568, 4052222, 46869413590, 43908035146, 0⟩, ⟨3, 317, 2, 4052223, 5532185, 178753695041, 177570356066, 0⟩, ⟨2, 378, 2, 5532186, 8400000, 477924183505, 475870858973, 0⟩]
private theorem pr25_15_2ok : Graded 25 15 2 :=
  ⟨4, pr25_15_2, pr25_15_2i, by decide +kernel⟩

private def pr26_15_2 : Nat → Ticket 26 15 2
  | 0 => entry 586 c450_136_64 c424_121_62
  | 1 => entry 5541 c375_112_54 c349_97_52
  | 2 => entry 9702 c432_136_64 c406_121_62
  | _ => entry 5741 c375_112_54 c349_97_52
private def pr26_15_2i : List AQInterval := [⟨0, 393, 3, 3365639, 4159768, 0, 0, 0⟩, ⟨3, 318, 2, 4159769, 5659488, 116575077383, 115438719608, 0⟩, ⟨2, 380, 2, 5659489, 8400000, 451261083505, 449216824427, 0⟩]
private theorem pr26_15_2ok : Graded 26 15 2 :=
  ⟨4, pr26_15_2, pr26_15_2i, by decide +kernel⟩

private def pr27_15_2 : Nat → Ticket 27 15 2
  | 0 => entry 586 c450_136_64 c423_121_62
  | 1 => entry 5541 c375_112_54 c348_97_52
  | 2 => entry 9702 c432_136_64 c405_121_62
  | _ => entry 5741 c375_112_54 c348_97_52
private def pr27_15_2i : List AQInterval := [⟨0, 395, 3, 3496710, 4260795, 0, 0, 0⟩, ⟨3, 319, 2, 4260796, 5764698, 97262783865, 96138171390, 0⟩, ⟨2, 381, 2, 5764699, 8400000, 419860392834, 417834263865, 0⟩]
private theorem pr27_15_2ok : Graded 27 15 2 :=
  ⟨4, pr27_15_2, pr27_15_2i, by decide +kernel⟩

private def pr28_15_2 : Nat → Ticket 28 15 2
  | 0 => entry 586 c450_136_64 c422_121_62
  | 1 => entry 5541 c345_112_54 c317_97_52
  | _ => entry 9390 c450_136_64 c422_121_62
private def pr28_15_2i : List AQInterval := [⟨0, 397, 3, 3627781, 4356408, 0, 0, 0⟩, ⟨1, 297, 2, 4356409, 5626928, 31761389742, 30783593517, 0⟩, ⟨2, 387, 2, 5626929, 8400000, 372714672773, 370688543804, 0⟩]
private theorem pr28_15_2ok : Graded 28 15 2 :=
  ⟨3, pr28_15_2, pr28_15_2i, by decide +kernel⟩

private def pr29_15_2 : Nat → Ticket 29 15 2
  | 0 => entry 594 c450_144_69 c421_129_67
  | 1 => entry 5541 c345_112_54 c316_97_52
  | _ => entry 9390 c450_136_64 c421_121_62
private def pr29_15_2i : List AQInterval := [⟨0, 400, 3, 3758852, 4510330, 86499384920, 83182024810, 0⟩, ⟨1, 299, 2, 4510331, 5821139, 14488889742, 13516966167, 0⟩, ⟨2, 392, 2, 5821140, 8400000, 466042487680, 463916638717, 0⟩]
private theorem pr29_15_2ok : Graded 29 15 2 :=
  ⟨3, pr29_15_2, pr29_15_2i, by decide +kernel⟩

private def pr30_15_2 : Nat → Ticket 30 15 2
  | 0 => entry 594 c450_144_69 c420_129_67
  | 1 => entry 5541 c345_112_54 c315_97_52
  | _ => entry 9390 c450_136_64 c420_121_62
private def pr30_15_2i : List AQInterval := [⟨0, 402, 3, 3889923, 4627115, 43000900580, 39710842300, 0⟩, ⟨1, 300, 2, 4627116, 5869435, 16603883291, 15626087066, 0⟩, ⟨2, 392, 2, 5869436, 8400000, 466042487680, 463916638717, 0⟩]
private theorem pr30_15_2ok : Graded 30 15 2 :=
  ⟨3, pr30_15_2, pr30_15_2i, by decide +kernel⟩

private def pr31_15_2 : Nat → Ticket 31 15 2
  | 0 => entry 594 c450_144_69 c419_129_67
  | 1 => entry 5541 c345_112_54 c314_97_52
  | _ => entry 8294 c395_123_60 c364_108_58
private def pr31_15_2i : List AQInterval := [⟨0, 404, 3, 4020994, 4733553, 0, 0, 0⟩, ⟨1, 301, 2, 4733554, 5915840, 0, 0, 0⟩, ⟨2, 352, 2, 5915841, 8400000, 0, 0, 0⟩]
private theorem pr31_15_2ok : Graded 31 15 2 :=
  ⟨3, pr31_15_2, pr31_15_2i, by decide +kernel⟩

private def pr32_15_2 : Nat → Ticket 32 15 2
  | 0 => entry 594 c450_144_69 c418_129_67
  | 1 => entry 5541 c375_112_54 c343_97_52
  | _ => entry 6468 c432_136_64 c400_121_62
private def pr32_15_2i : List AQInterval := [⟨0, 406, 3, 4152065, 4833509, 0, 0, 0⟩, ⟨1, 326, 2, 4833510, 6326062, 26140040350, 25044791125, 0⟩, ⟨2, 388, 2, 6326063, 8400000, 344587533505, 342579543434, 0⟩]
private theorem pr32_15_2ok : Graded 32 15 2 :=
  ⟨3, pr32_15_2, pr32_15_2i, by decide +kernel⟩

private def pr33_15_2 : Nat → Ticket 33 15 2
  | 0 => entry 594 c450_144_69 c417_129_67
  | 1 => entry 5328 c356_112_54 c323_97_52
  | _ => entry 6468 c432_136_64 c399_121_62
private def pr33_15_2i : List AQInterval := [⟨0, 408, 3, 4283136, 4924334, 0, 0, 0⟩, ⟨1, 313, 2, 4924335, 6216010, 76274809, 0, 0⟩, ⟨2, 386, 2, 6216011, 8400000, 299183220905, 297220550114, 0⟩]
private theorem pr33_15_2ok : Graded 33 15 2 :=
  ⟨3, pr33_15_2, pr33_15_2i, by decide +kernel⟩

private def pr34_15_2 : Nat → Ticket 34 15 2
  | 0 => entry 594 c450_144_69 c416_129_67
  | 1 => entry 4139 c450_144_69 c416_129_67
  | 2 => entry 6284 c395_123_60 c361_108_58
  | _ => entry 7114 c450_136_64 c416_121_62
private def pr34_15_2i : List AQInterval := [⟨0, 410, 3, 4414207, 5008927, 0, 0, 0⟩, ⟨1, 411, 3, 5008928, 5383572, 0, 0, 0⟩, ⟨2, 346, 2, 5383573, 7167883, 94754997923, 93362820323, 0⟩, ⟨3, 412, 2, 7167884, 8400000, 271039450084, 268949862937, 0⟩]
private theorem pr34_15_2ok : Graded 34 15 2 :=
  ⟨4, pr34_15_2, pr34_15_2i, by decide +kernel⟩

private def pr35_15_2 : Nat → Ticket 35 15 2
  | 0 => entry 457 c345_112_54 c310_97_52
  | 1 => entry 4761 c395_123_60 c360_108_58
  | 2 => entry 8294 c395_123_60 c360_108_58
  | _ => entry 1957 c345_112_54 c310_97_52
private def pr35_15_2i : List AQInterval := [⟨3, 308, 2, 4545278, 5182055, 97514294101, 96437725496, 0⟩, ⟨2, 340, 2, 5182056, 6171913, 213620316838, 212162888903, 0⟩, ⟨2, 354, 2, 6171914, 8400000, 0, 0, 0⟩]
private theorem pr35_15_2ok : Graded 35 15 2 :=
  ⟨4, pr35_15_2, pr35_15_2i, by decide +kernel⟩

private def pr36_15_2 : Nat → Ticket 36 15 2
  | 0 => entry 468 c356_112_54 c320_97_52
  | 1 => entry 5851 c391_123_60 c355_108_58
  | 2 => entry 6468 c432_136_64 c396_121_62
  | _ => entry 1968 c356_112_54 c320_97_52
private def pr36_15_2i : List AQInterval := [⟨3, 319, 2, 4676349, 5450978, 98339085291, 97215247047, 0⟩, ⟨1, 345, 2, 5450979, 7042033, 119535740319, 118129061668, 0⟩, ⟨2, 395, 2, 7042034, 8400000, 0, 0, 0⟩]
private theorem pr36_15_2ok : Graded 36 15 2 :=
  ⟨4, pr36_15_2, pr36_15_2i, by decide +kernel⟩

private def pr37_15_2 : Nat → Ticket 37 15 2
  | 0 => entry 468 c356_112_54 c319_97_52
  | 1 => entry 5851 c391_123_60 c354_108_58
  | 2 => entry 6468 c432_136_64 c395_121_62
  | _ => entry 968 c356_112_54 c319_97_52
private def pr37_15_2i : List AQInterval := [⟨3, 320, 2, 4807420, 5606771, 57801604278, 56706718598, 0⟩, ⟨1, 346, 2, 5606772, 7256520, 67614863598, 66244438773, 0⟩, ⟨2, 398, 2, 7256521, 8400000, 0, 0, 0⟩]
private theorem pr37_15_2ok : Graded 37 15 2 :=
  ⟨4, pr37_15_2, pr37_15_2i, by decide +kernel⟩

private def pr38_15_2 : Nat → Ticket 38 15 2
  | 0 => entry 466 c354_112_54 c316_97_52
  | 1 => entry 4695 c398_112_54 c360_97_52
  | 2 => entry 8180 c398_112_54 c360_97_52
  | _ => entry 966 c354_112_54 c316_97_52
private def pr38_15_2i : List AQInterval := [⟨3, 320, 2, 4938491, 5753228, 36487117257, 35409849527, 0⟩, ⟨1, 354, 2, 5753229, 6925020, 0, 0, 0⟩, ⟨2, 367, 2, 6925021, 8400000, 0, 0, 0⟩]
private theorem pr38_15_2ok : Graded 38 15 2 :=
  ⟨4, pr38_15_2, pr38_15_2i, by decide +kernel⟩

private def pr39_15_2 : Nat → Ticket 39 15 2
  | 0 => entry 468 c356_112_54 c317_97_52
  | 1 => entry 5851 c391_123_60 c352_108_58
  | 2 => entry 9702 c432_136_64 c393_121_62
  | _ => entry 968 c356_112_54 c317_97_52
private def pr39_15_2i : List AQInterval := [⟨3, 323, 2, 5069562, 5897643, 21136910635, 20059570195, 0⟩, ⟨1, 350, 2, 5897644, 7616005, 24962363598, 23606440623, 0⟩, ⟨2, 402, 2, 7616006, 8400000, 0, 0, 0⟩]
private theorem pr39_15_2ok : Graded 39 15 2 :=
  ⟨4, pr39_15_2, pr39_15_2i, by decide +kernel⟩

private def pr40_15_2 : Nat → Ticket 40 15 2
  | 0 => entry 457 c345_112_54 c305_97_52
  | 1 => entry 4761 c395_123_60 c355_108_58
  | _ => entry 5390 c450_136_64 c410_121_62
private def pr40_15_2i : List AQInterval := [⟨0, 317, 2, 5200633, 5895294, 0, 0, 0⟩, ⟨1, 352, 2, 5895295, 7248984, 30776247923, 29405823098, 0⟩, ⟨2, 413, 2, 7248985, 8400000, 275659540714, 273560896103, 0⟩]
private theorem pr40_15_2ok : Graded 40 15 2 :=
  ⟨3, pr40_15_2, pr40_15_2i, by decide +kernel⟩

private def pr41_15_2 : Nat → Ticket 41 15 2
  | 0 => entry 457 c345_112_54 c304_97_52
  | 1 => entry 4761 c395_123_60 c354_108_58
  | _ => entry 5390 c450_136_64 c409_121_62
private def pr41_15_2i : List AQInterval := [⟨0, 318, 2, 5331704, 5945366, 0, 0, 0⟩, ⟨1, 352, 2, 5945367, 7221700, 30776247923, 29405823097, 0⟩, ⟨2, 412, 2, 7221701, 8400000, 271015950084, 268926370927, 0⟩]
private theorem pr41_15_2ok : Graded 41 15 2 :=
  ⟨3, pr41_15_2, pr41_15_2i, by decide +kernel⟩

private def pr42_15_2 : Nat → Ticket 42 15 2
  | 0 => entry 457 c345_112_54 c303_97_52
  | 1 => entry 4761 c395_123_60 c353_108_58
  | _ => entry 5390 c450_136_64 c408_121_62
private def pr42_15_2i : List AQInterval := [⟨0, 320, 2, 5462775, 6032913, 0, 0, 0⟩, ⟨1, 353, 2, 6032914, 7281093, 33817140141, 32439464391, 0⟩, ⟨2, 413, 2, 7281094, 8400000, 275600790714, 273502166078, 0⟩]
private theorem pr42_15_2ok : Graded 42 15 2 :=
  ⟨3, pr42_15_2, pr42_15_2i, by decide +kernel⟩

private def pr43_15_2 : Nat → Ticket 43 15 2
  | 0 => entry 457 c345_112_54 c302_97_52
  | 1 => entry 4761 c395_123_60 c352_108_58
  | _ => entry 5390 c450_136_64 c407_121_62
private def pr43_15_2i : List AQInterval := [⟨0, 322, 2, 5593846, 6064455, 0, 0, 0⟩, ⟨1, 353, 2, 6064456, 7240199, 33817140141, 32439464391, 0⟩, ⟨2, 412, 2, 7240200, 8400000, 270957200084, 268867640902, 0⟩]
private theorem pr43_15_2ok : Graded 43 15 2 :=
  ⟨3, pr43_15_2, pr43_15_2i, by decide +kernel⟩

private def pr44_15_2 : Nat → Ticket 44 15 2
  | 0 => entry 498 c375_123_60 c331_108_58
  | 1 => entry 6270 c415_136_64 c371_121_62
  | 2 => entry 1998 c375_123_60 c331_108_58
  | _ => entry 6770 c415_136_64 c371_121_62
private def pr44_15_2i : List AQInterval := [⟨2, 344, 2, 5724917, 6537756, 115843900422, 114446549297, 0⟩, ⟨3, 373, 2, 6537757, 8400000, 135762051011, 133998848173, 0⟩]
private theorem pr44_15_2ok : Graded 44 15 2 :=
  ⟨4, pr44_15_2, pr44_15_2i, by decide +kernel⟩

private def pr45_15_2 : Nat → Ticket 45 15 2
  | 0 => entry 498 c375_123_60 c330_108_58
  | 1 => entry 6468 c432_136_64 c387_121_62
  | _ => entry 1998 c375_123_60 c330_108_58
private def pr45_15_2i : List AQInterval := [⟨2, 346, 2, 5855988, 6743677, 94517650422, 93127550222, 0⟩, ⟨1, 389, 2, 6743678, 8400000, 240959630287, 239024251738, 0⟩]
private theorem pr45_15_2ok : Graded 45 15 2 :=
  ⟨3, pr45_15_2, pr45_15_2i, by decide +kernel⟩

private def pr46_15_2 : Nat → Ticket 46 15 2
  | 0 => entry 514 c391_123_60 c345_108_58
  | 1 => entry 6468 c432_136_64 c386_121_62
  | _ => entry 1014 c391_123_60 c345_108_58
private def pr46_15_2i : List AQInterval := [⟨2, 358, 2, 5987059, 6773206, 103330071037, 101873545972, 0⟩, ⟨1, 388, 2, 6773207, 8400000, 200809908501, 198910723853, 0⟩]
private theorem pr46_15_2ok : Graded 46 15 2 :=
  ⟨3, pr46_15_2, pr46_15_2i, by decide +kernel⟩

private def pr47_15_2 : Nat → Ticket 47 15 2
  | 0 => entry 498 c375_123_60 c328_108_58
  | 1 => entry 4312 c432_136_64 c385_121_62
  | _ => entry 998 c375_123_60 c328_108_58
private def pr47_15_2i : List AQInterval := [⟨2, 349, 2, 6118130, 7065705, 22384423117, 21036981527, 0⟩, ⟨1, 396, 2, 7065706, 8400000, 236642633505, 234671344700, 0⟩]
private theorem pr47_15_2ok : Graded 47 15 2 :=
  ⟨3, pr47_15_2, pr47_15_2i, by decide +kernel⟩

private def pr48_15_2 : Nat → Ticket 48 15 2
  | 0 => entry 514 c391_123_60 c343_108_58
  | 1 => entry 4509 c450_144_69 c402_129_67
  | _ => entry 2014 c391_123_60 c343_108_58
private def pr48_15_2i : List AQInterval := [⟨2, 361, 2, 6249201, 7110421, 84454863404, 82998657939, 0⟩, ⟨1, 405, 2, 7110422, 8400000, 285536435272, 283310233507, 0⟩]
private theorem pr48_15_2ok : Graded 48 15 2 :=
  ⟨3, pr48_15_2, pr48_15_2i, by decide +kernel⟩

private def pr49_15_2 : Nat → Ticket 49 15 2
  | 0 => entry 514 c378_136_64 c329_121_62
  | 1 => entry 4724 c378_136_64 c329_121_62
  | _ => entry 2014 c378_136_64 c329_121_62
private def pr49_15_2i : List AQInterval := [⟨2, 351, 2, 6380272, 7204661, 174863840213, 173198566011, 0⟩, ⟨1, 354, 2, 7204662, 8400000, 0, 0, 0⟩]
private theorem pr49_15_2ok : Graded 49 15 2 :=
  ⟨3, pr49_15_2, pr49_15_2i, by decide +kernel⟩

private def pr50_15_2 : Nat → Ticket 50 15 2
  | 0 => entry 518 c395_123_60 c345_108_58
  | 1 => entry 3094 c450_136_64 c400_121_62
  | 2 => entry 1018 c395_123_60 c345_108_58
  | _ => entry 3294 c450_136_64 c400_121_62
private def pr50_15_2i : List AQInterval := [⟨2, 367, 2, 6511343, 7369374, 21047162787, 19612022957, 0⟩, ⟨3, 411, 2, 7369375, 8400000, 230330428265, 228277198814, 0⟩]
private theorem pr50_15_2ok : Graded 50 15 2 :=
  ⟨4, pr50_15_2, pr50_15_2i, by decide +kernel⟩

private def pr51_15_2 : Nat → Ticket 51 15 2
  | 0 => entry 518 c395_123_60 c344_108_58
  | _ => entry 3094 c450_136_64 c399_121_62
private def pr51_15_2i : List AQInterval := [⟨0, 370, 2, 6642414, 7490296, 2691305113, 1256273947, 0⟩, ⟨1, 413, 2, 7490297, 8400000, 239088859466, 237017631741, 0⟩]
private theorem pr51_15_2ok : Graded 51 15 2 :=
  ⟨2, pr51_15_2, pr51_15_2i, by decide +kernel⟩

private def pr52_15_2 : Nat → Ticket 52 15 2
  | 0 => entry 518 c395_123_60 c343_108_58
  | _ => entry 2344 c450_136_64 c398_121_62
private def pr52_15_2i : List AQInterval := [⟨0, 371, 2, 6773485, 7543723, 0, 0, 0⟩, ⟨1, 413, 2, 7543724, 8400000, 168102447106, 166085428335, 0⟩]
private theorem pr52_15_2ok : Graded 52 15 2 :=
  ⟨2, pr52_15_2, pr52_15_2i, by decide +kernel⟩

private def pr53_15_2 : Nat → Ticket 53 15 2
  | 0 => entry 526 c390_136_64 c337_121_62
  | _ => entry 3579 c378_136_64 c325_121_62
private def pr53_15_2i : List AQInterval := [⟨0, 372, 2, 6904556, 8069865, 91551535317, 89830774560, 0⟩, ⟨1, 368, 2, 8069866, 8400000, 0, 0, 0⟩]
private theorem pr53_15_2ok : Graded 53 15 2 :=
  ⟨2, pr53_15_2, pr53_15_2i, by decide +kernel⟩

private def pr54_15_2 : Nat → Ticket 54 15 2
  | 0 => entry 518 c395_123_60 c341_108_58
  | _ => entry 2344 c450_136_64 c396_121_62
private def pr54_15_2i : List AQInterval := [⟨0, 374, 2, 7035627, 7675564, 0, 0, 0⟩, ⟨1, 415, 2, 7675565, 8400000, 212028609466, 174734209623, 0⟩]
private theorem pr54_15_2ok : Graded 54 15 2 :=
  ⟨2, pr54_15_2, pr54_15_2i, by decide +kernel⟩

private def pr55_15_2 : Nat → Ticket 55 15 2
  | _ => entry 544 c400_144_69 c345_129_67
private def pr55_15_2i : List AQInterval := [⟨0, 380, 2, 7166698, 8400000, 108537079331, 106606011387, 0⟩]
private theorem pr55_15_2ok : Graded 55 15 2 :=
  ⟨1, pr55_15_2, pr55_15_2i, by decide +kernel⟩

private def pr56_15_2 : Nat → Ticket 56 15 2
  | 0 => entry 551 c415_136_64 c359_121_62
  | _ => entry 751 c415_136_64 c359_121_62
private def pr56_15_2i : List AQInterval := [⟨1, 391, 2, 7297769, 8400000, 71082907677, 69267121850, 0⟩]
private theorem pr56_15_2ok : Graded 56 15 2 :=
  ⟨2, pr56_15_2, pr56_15_2i, by decide +kernel⟩

private def pr57_15_2 : Nat → Ticket 57 15 2
  | _ => entry 551 c415_136_64 c358_121_62
private def pr57_15_2i : List AQInterval := [⟨0, 391, 2, 7428840, 8400000, 35922226223, 34133214087, 0⟩]
private theorem pr57_15_2ok : Graded 57 15 2 :=
  ⟨1, pr57_15_2, pr57_15_2i, by decide +kernel⟩

private def pr58_15_2 : Nat → Ticket 58 15 2
  | _ => entry 571 c427_144_69 c369_129_67
private def pr58_15_2i : List AQInterval := [⟨0, 399, 2, 7559911, 8400000, 129139364925, 127069931754, 0⟩]
private theorem pr58_15_2ok : Graded 58 15 2 :=
  ⟨1, pr58_15_2, pr58_15_2i, by decide +kernel⟩

private def pr59_15_2 : Nat → Ticket 59 15 2
  | _ => entry 571 c427_144_69 c368_129_67
private def pr59_15_2i : List AQInterval := [⟨0, 400, 2, 7690982, 8400000, 133195454565, 131116364680, 0⟩]
private theorem pr59_15_2ok : Graded 59 15 2 :=
  ⟨1, pr59_15_2, pr59_15_2i, by decide +kernel⟩

private def pr60_15_2 : Nat → Ticket 60 15 2
  | _ => entry 594 c450_144_69 c390_129_67
private def pr60_15_2i : List AQInterval := [⟨0, 419, 2, 7822053, 8400000, 272218880584, 269913561839, 0⟩]
private theorem pr60_15_2ok : Graded 60 15 2 :=
  ⟨1, pr60_15_2, pr60_15_2i, by decide +kernel⟩

theorem group_15_2 (d : Nat) (h1 : 13 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 15 2) : Graded d 15 2 := by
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
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => omega
  | 13 => exact pr13_15_2ok
  | 14 => exact pr14_15_2ok
  | 15 => exact pr15_15_2ok
  | 16 => exact pr16_15_2ok
  | 17 => exact pr17_15_2ok
  | 18 => exact pr18_15_2ok
  | 19 => exact pr19_15_2ok
  | 20 => exact pr20_15_2ok
  | 21 => exact pr21_15_2ok
  | 22 => exact pr22_15_2ok
  | 23 => exact pr23_15_2ok
  | 24 => exact pr24_15_2ok
  | 25 => exact pr25_15_2ok
  | 26 => exact pr26_15_2ok
  | 27 => exact pr27_15_2ok
  | 28 => exact pr28_15_2ok
  | 29 => exact pr29_15_2ok
  | 30 => exact pr30_15_2ok
  | 31 => exact pr31_15_2ok
  | 32 => exact pr32_15_2ok
  | 33 => exact pr33_15_2ok
  | 34 => exact pr34_15_2ok
  | 35 => exact pr35_15_2ok
  | 36 => exact pr36_15_2ok
  | 37 => exact pr37_15_2ok
  | 38 => exact pr38_15_2ok
  | 39 => exact pr39_15_2ok
  | 40 => exact pr40_15_2ok
  | 41 => exact pr41_15_2ok
  | 42 => exact pr42_15_2ok
  | 43 => exact pr43_15_2ok
  | 44 => exact pr44_15_2ok
  | 45 => exact pr45_15_2ok
  | 46 => exact pr46_15_2ok
  | 47 => exact pr47_15_2ok
  | 48 => exact pr48_15_2ok
  | 49 => exact pr49_15_2ok
  | 50 => exact pr50_15_2ok
  | 51 => exact pr51_15_2ok
  | 52 => exact pr52_15_2ok
  | 53 => exact pr53_15_2ok
  | 54 => exact pr54_15_2ok
  | 55 => exact pr55_15_2ok
  | 56 => exact pr56_15_2ok
  | 57 => exact pr57_15_2ok
  | 58 => exact pr58_15_2ok
  | 59 => exact pr59_15_2ok
  | 60 => exact pr60_15_2ok
  | _ + 61 => omega

end
end Koala7049
