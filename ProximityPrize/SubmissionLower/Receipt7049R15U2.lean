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
private def pr13_15_2i : List AQInterval := [⟨0, 352, 3, 1661800, 2571616, 26619435469, 23412382349, 0⟩, ⟨1, 355, 3, 2571617, 3749316, 88971923743, 84410262298, 0⟩, ⟨2, 357, 2, 3749317, 6893050, 358987739949, 356057515308, 0⟩, ⟨3, 317, 0, 6893051, 8400000, 0, 0, 0⟩]
private theorem pr13_15_2ok : Graded 13 15 2 :=
  ⟨4, pr13_15_2, pr13_15_2i, by decide +kernel⟩

private def pr14_15_2 : Nat → Ticket 14 15 2
  | 0 => entry 573 c450_123_60 c436_108_58
  | 1 => entry 5270 c450_123_60 c436_108_58
  | 2 => entry 9820 c342_123_60 c328_108_58
  | _ => entry 12962 c342_123_60 c328_108_58
private def pr14_15_2i : List AQInterval := [⟨0, 366, 3, 1792871, 2774981, 8216935866, 5147244468, 0⟩, ⟨1, 373, 3, 2774982, 3729095, 0, 0, 0⟩, ⟨2, 287, 2, 3729096, 6446167, 164433710734, 162283810611, 0⟩, ⟨3, 251, 0, 6446168, 8400000, 0, 0, 0⟩]
private theorem pr14_15_2ok : Graded 14 15 2 :=
  ⟨4, pr14_15_2, pr14_15_2i, by decide +kernel⟩

private def pr15_15_2 : Nat → Ticket 15 15 2
  | 0 => entry 518 c395_123_60 c380_108_58
  | 1 => entry 4084 c450_136_64 c435_121_62
  | 2 => entry 7211 c450_144_69 c435_129_67
  | _ => entry 9390 c450_136_64 c435_121_62
private def pr15_15_2i : List AQInterval := [⟨0, 327, 3, 1923942, 2650541, 4681181165, 1241055216, 0⟩, ⟨1, 372, 3, 2650542, 3594631, 105863407094, 100611558825, 0⟩, ⟨2, 388, 3, 3594632, 5225711, 0, 0, 0⟩, ⟨3, 331, 0, 5225712, 8400000, 517115567996, 516598391490, 0⟩]
private theorem pr15_15_2ok : Graded 15 15 2 :=
  ⟨4, pr15_15_2, pr15_15_2i, by decide +kernel⟩

private def pr16_15_2 : Nat → Ticket 16 15 2
  | 0 => entry 558 c435_123_60 c419_108_58
  | 1 => entry 6670 c450_136_64 c434_121_62
  | 2 => entry 9526 c435_123_60 c419_108_58
  | _ => entry 14553 c432_136_64 c416_121_62
private def pr16_15_2i : List AQInterval := [⟨0, 359, 3, 2055013, 2951985, 0, 0, 0⟩, ⟨1, 375, 3, 2951986, 4255286, 0, 0, 0⟩, ⟨2, 363, 2, 4255287, 7482254, 267287737840, 264649421733, 0⟩, ⟨3, 317, 0, 7482255, 8400000, 0, 0, 0⟩]
private theorem pr16_15_2ok : Graded 16 15 2 :=
  ⟨4, pr16_15_2, pr16_15_2i, by decide +kernel⟩

private def pr17_15_2 : Nat → Ticket 17 15 2
  | 0 => entry 558 c435_123_60 c418_108_58
  | 1 => entry 6468 c432_136_64 c415_121_62
  | 2 => entry 9526 c435_123_60 c418_108_58
  | _ => entry 14553 c432_136_64 c415_121_62
private def pr17_15_2i : List AQInterval := [⟨0, 361, 3, 2186084, 3049307, 0, 0, 0⟩, ⟨1, 363, 3, 3049308, 4199229, 0, 0, 0⟩, ⟨2, 361, 2, 4199230, 7164744, 300430623717, 297444809455, 0⟩, ⟨3, 317, 0, 7164745, 8400000, 0, 0, 0⟩]
private theorem pr17_15_2ok : Graded 17 15 2 :=
  ⟨4, pr17_15_2, pr17_15_2i, by decide +kernel⟩

private def pr18_15_2 : Nat → Ticket 18 15 2
  | 0 => entry 586 c450_136_64 c432_121_62
  | 1 => entry 4084 c450_136_64 c432_121_62
  | 2 => entry 7114 c450_136_64 c432_121_62
  | _ => entry 9390 c450_136_64 c432_121_62
private def pr18_15_2i : List AQInterval := [⟨0, 374, 3, 2317155, 2983683, 293658046338, 284532459890, 0⟩, ⟨1, 377, 3, 2983684, 3885743, 15885817395, 13636486814, 0⟩, ⟨2, 392, 3, 3885744, 5216537, 0, 0, 0⟩, ⟨3, 356, 1, 5216538, 8400000, 1250481863006, 1248557046437, 0⟩]
private theorem pr18_15_2ok : Graded 18 15 2 :=
  ⟨4, pr18_15_2, pr18_15_2i, by decide +kernel⟩

private def pr19_15_2 : Nat → Ticket 19 15 2
  | 0 => entry 586 c450_136_64 c431_121_62
  | 1 => entry 5390 c450_136_64 c431_121_62
  | 2 => entry 7114 c450_136_64 c431_121_62
  | _ => entry 9390 c450_136_64 c431_121_62
private def pr19_15_2i : List AQInterval := [⟨0, 377, 3, 2448226, 3211286, 237404148725, 229387786823, 0⟩, ⟨1, 379, 3, 3211287, 4213458, 0, 0, 0⟩, ⟨2, 399, 3, 4213459, 5512558, 0, 0, 0⟩, ⟨3, 361, 1, 5512559, 8400000, 1273688248287, 1271467119698, 0⟩]
private theorem pr19_15_2ok : Graded 19 15 2 :=
  ⟨4, pr19_15_2, pr19_15_2i, by decide +kernel⟩

private def pr20_15_2 : Nat → Ticket 20 15 2
  | 0 => entry 586 c450_136_64 c430_121_62
  | 1 => entry 5390 c450_136_64 c430_121_62
  | 2 => entry 7114 c450_136_64 c430_121_62
  | _ => entry 9390 c450_136_64 c430_121_62
private def pr20_15_2i : List AQInterval := [⟨0, 379, 3, 2579297, 3364562, 185464448775, 179492906340, 0⟩, ⟨1, 382, 3, 3364563, 4371653, 0, 0, 0⟩, ⟨2, 401, 3, 4371654, 5571130, 0, 0, 0⟩, ⟨3, 359, 1, 5571131, 8400000, 1243007218330, 1240891705614, 0⟩]
private theorem pr20_15_2ok : Graded 20 15 2 :=
  ⟨4, pr20_15_2, pr20_15_2i, by decide +kernel⟩

private def pr21_15_2 : Nat → Ticket 21 15 2
  | 0 => entry 586 c450_136_64 c429_121_62
  | 1 => entry 5390 c450_136_64 c429_121_62
  | 2 => entry 7114 c450_136_64 c429_121_62
  | _ => entry 12394 c450_136_64 c429_121_62
private def pr21_15_2i : List AQInterval := [⟨0, 381, 3, 2710368, 3501837, 140786402906, 135287086710, 0⟩, ⟨1, 384, 3, 3501838, 4462737, 0, 0, 0⟩, ⟨2, 403, 3, 4462738, 5625559, 0, 0, 0⟩, ⟨3, 357, 1, 5625560, 8400000, 1237311304909, 1234444281070, 0⟩]
private theorem pr21_15_2ok : Graded 21 15 2 :=
  ⟨4, pr21_15_2, pr21_15_2i, by decide +kernel⟩

private def pr22_15_2 : Nat → Ticket 22 15 2
  | 0 => entry 586 c450_136_64 c428_121_62
  | 1 => entry 5390 c450_136_64 c428_121_62
  | 2 => entry 7114 c450_136_64 c428_121_62
  | _ => entry 9390 c450_136_64 c428_121_62
private def pr22_15_2i : List AQInterval := [⟨0, 383, 3, 2841439, 3631803, 99425986311, 94341060581, 0⟩, ⟨1, 386, 3, 3631804, 4550134, 0, 0, 0⟩, ⟨2, 404, 3, 4550135, 5635656, 0, 0, 0⟩, ⟨3, 393, 2, 5635657, 8400000, 289283107313, 286279672563, 0⟩]
private theorem pr22_15_2ok : Graded 22 15 2 :=
  ⟨4, pr22_15_2, pr22_15_2i, by decide +kernel⟩

private def pr23_15_2 : Nat → Ticket 23 15 2
  | 0 => entry 586 c450_136_64 c427_121_62
  | 1 => entry 5390 c450_136_64 c427_121_62
  | _ => entry 7114 c450_136_64 c427_121_62
private def pr23_15_2i : List AQInterval := [⟨0, 385, 3, 2972510, 3756140, 75474355146, 56058641972, 0⟩, ⟨1, 388, 3, 3756141, 4633631, 0, 0, 0⟩, ⟨2, 405, 3, 4633632, 5643162, 0, 0, 0⟩, ⟨2, 394, 2, 5643163, 8400000, 379536460436, 375667993854, 0⟩]
private theorem pr23_15_2ok : Graded 23 15 2 :=
  ⟨3, pr23_15_2, pr23_15_2i, by decide +kernel⟩

private def pr24_15_2 : Nat → Ticket 24 15 2
  | 0 => entry 586 c450_136_64 c426_121_62
  | 1 => entry 5541 c375_112_54 c351_97_52
  | _ => entry 9702 c432_136_64 c408_121_62
private def pr24_15_2i : List AQInterval := [⟨0, 388, 3, 3103581, 3935136, 39926462108, 23666811401, 0⟩, ⟨1, 315, 2, 3935137, 5342063, 147452614560, 144039993174, 0⟩, ⟨2, 375, 2, 5342064, 8400000, 439413800202, 430429108487, 0⟩]
private theorem pr24_15_2ok : Graded 24 15 2 :=
  ⟨3, pr24_15_2, pr24_15_2i, by decide +kernel⟩

private def pr25_15_2 : Nat → Ticket 25 15 2
  | 0 => entry 586 c450_136_64 c425_121_62
  | 1 => entry 5541 c375_112_54 c350_97_52
  | _ => entry 9702 c432_136_64 c407_121_62
private def pr25_15_2i : List AQInterval := [⟨0, 390, 3, 3234652, 4052222, 2023359275, 0, 0⟩, ⟨1, 317, 2, 4052223, 5532185, 131715092246, 128760621832, 0⟩, ⟨2, 377, 2, 5532186, 8400000, 329353069435, 325448546226, 0⟩]
private theorem pr25_15_2ok : Graded 25 15 2 :=
  ⟨3, pr25_15_2, pr25_15_2i, by decide +kernel⟩

private def pr26_15_2 : Nat → Ticket 26 15 2
  | 0 => entry 586 c450_136_64 c424_121_62
  | 1 => entry 5541 c375_112_54 c349_97_52
  | _ => entry 9702 c432_136_64 c406_121_62
private def pr26_15_2i : List AQInterval := [⟨0, 392, 3, 3365723, 4159768, 0, 0, 0⟩, ⟨1, 318, 2, 4159769, 5659488, 109243071361, 106667267933, 0⟩, ⟨2, 379, 2, 5659489, 8400000, 324359731355, 319961342146, 0⟩]
private theorem pr26_15_2ok : Graded 26 15 2 :=
  ⟨3, pr26_15_2, pr26_15_2i, by decide +kernel⟩

private def pr27_15_2 : Nat → Ticket 27 15 2
  | 0 => entry 586 c450_136_64 c423_121_62
  | 1 => entry 5541 c375_112_54 c348_97_52
  | _ => entry 9702 c432_136_64 c405_121_62
private def pr27_15_2i : List AQInterval := [⟨0, 394, 3, 3496794, 4260795, 0, 0, 0⟩, ⟨1, 319, 2, 4260796, 5764698, 91955536482, 89670849252, 0⟩, ⟨2, 380, 2, 5764699, 8400000, 292067716164, 287863367975, 0⟩]
private theorem pr27_15_2ok : Graded 27 15 2 :=
  ⟨3, pr27_15_2, pr27_15_2i, by decide +kernel⟩

private def pr28_15_2 : Nat → Ticket 28 15 2
  | 0 => entry 586 c450_136_64 c422_121_62
  | 1 => entry 5541 c345_112_54 c317_97_52
  | _ => entry 9390 c450_136_64 c422_121_62
private def pr28_15_2i : List AQInterval := [⟨0, 396, 3, 3627865, 4356408, 0, 0, 0⟩, ⟨1, 296, 2, 4356409, 5626928, 21252001902, 19689271600, 0⟩, ⟨2, 388, 2, 5626929, 8400000, 402100625504, 396018384621, 0⟩]
private theorem pr28_15_2ok : Graded 28 15 2 :=
  ⟨3, pr28_15_2, pr28_15_2i, by decide +kernel⟩

private def pr29_15_2 : Nat → Ticket 29 15 2
  | 0 => entry 594 c450_144_69 c421_129_67
  | 1 => entry 5541 c345_112_54 c316_97_52
  | _ => entry 9390 c450_136_64 c421_121_62
private def pr29_15_2i : List AQInterval := [⟨0, 399, 3, 3758936, 4510330, 30637664302, 25711679096, 0⟩, ⟨1, 298, 2, 4510331, 5821139, 0, 0, 0⟩, ⟨2, 391, 2, 5821140, 8400000, 344122183949, 339123090333, 0⟩]
private theorem pr29_15_2ok : Graded 29 15 2 :=
  ⟨3, pr29_15_2, pr29_15_2i, by decide +kernel⟩

private def pr30_15_2 : Nat → Ticket 30 15 2
  | 0 => entry 594 c450_144_69 c420_129_67
  | 1 => entry 5541 c345_112_54 c315_97_52
  | _ => entry 9390 c450_136_64 c420_121_62
private def pr30_15_2i : List AQInterval := [⟨0, 401, 3, 3890007, 4627115, 0, 0, 0⟩, ⟨1, 299, 2, 4627116, 5869435, 0, 0, 0⟩, ⟨2, 391, 2, 5869436, 8400000, 329574594138, 324155835703, 0⟩]
private theorem pr30_15_2ok : Graded 30 15 2 :=
  ⟨3, pr30_15_2, pr30_15_2i, by decide +kernel⟩

private def pr31_15_2 : Nat → Ticket 31 15 2
  | 0 => entry 594 c450_144_69 c419_129_67
  | 1 => entry 5541 c345_112_54 c314_97_52
  | _ => entry 8294 c395_123_60 c364_108_58
private def pr31_15_2i : List AQInterval := [⟨0, 403, 3, 4021078, 4733553, 0, 0, 0⟩, ⟨1, 300, 2, 4733554, 5915840, 0, 0, 0⟩, ⟨2, 352, 2, 5915841, 8400000, 0, 0, 0⟩]
private theorem pr31_15_2ok : Graded 31 15 2 :=
  ⟨3, pr31_15_2, pr31_15_2i, by decide +kernel⟩

private def pr32_15_2 : Nat → Ticket 32 15 2
  | 0 => entry 594 c450_144_69 c418_129_67
  | 1 => entry 5541 c375_112_54 c343_97_52
  | _ => entry 6468 c432_136_64 c400_121_62
private def pr32_15_2i : List AQInterval := [⟨0, 405, 3, 4152149, 4833509, 0, 0, 0⟩, ⟨1, 325, 2, 4833510, 6326062, 8974185836, 7227426110, 0⟩, ⟨2, 387, 2, 6326063, 8400000, 167683441256, 163957350844, 0⟩]
private theorem pr32_15_2ok : Graded 32 15 2 :=
  ⟨3, pr32_15_2, pr32_15_2i, by decide +kernel⟩

private def pr33_15_2 : Nat → Ticket 33 15 2
  | 0 => entry 594 c450_144_69 c417_129_67
  | 1 => entry 5328 c356_112_54 c323_97_52
  | _ => entry 6468 c432_136_64 c399_121_62
private def pr33_15_2i : List AQInterval := [⟨0, 407, 3, 4283220, 4924334, 0, 0, 0⟩, ⟨1, 312, 2, 4924335, 6216010, 0, 0, 0⟩, ⟨2, 386, 2, 6216011, 8400000, 261832157889, 257136447813, 0⟩]
private theorem pr33_15_2ok : Graded 33 15 2 :=
  ⟨3, pr33_15_2, pr33_15_2i, by decide +kernel⟩

private def pr34_15_2 : Nat → Ticket 34 15 2
  | 0 => entry 594 c450_144_69 c416_129_67
  | 1 => entry 4139 c450_144_69 c416_129_67
  | 2 => entry 6284 c395_123_60 c361_108_58
  | _ => entry 7114 c450_136_64 c416_121_62
private def pr34_15_2i : List AQInterval := [⟨0, 409, 3, 4414291, 5008927, 0, 0, 0⟩, ⟨1, 410, 3, 5008928, 5383572, 0, 0, 0⟩, ⟨2, 345, 2, 5383573, 7167883, 74816033156, 72275297276, 0⟩, ⟨3, 411, 2, 7167884, 8400000, 31860289516, 28835819046, 0⟩]
private theorem pr34_15_2ok : Graded 34 15 2 :=
  ⟨4, pr34_15_2, pr34_15_2i, by decide +kernel⟩

private def pr35_15_2 : Nat → Ticket 35 15 2
  | 0 => entry 457 c345_112_54 c310_97_52
  | 1 => entry 4761 c395_123_60 c360_108_58
  | _ => entry 8294 c395_123_60 c360_108_58
private def pr35_15_2i : List AQInterval := [⟨0, 308, 2, 4545362, 5182055, 70616678358, 68144868631, 0⟩, ⟨1, 342, 2, 5182056, 6171913, 186020429881, 179859688600, 0⟩, ⟨2, 354, 2, 6171914, 8400000, 0, 0, 0⟩]
private theorem pr35_15_2ok : Graded 35 15 2 :=
  ⟨3, pr35_15_2, pr35_15_2i, by decide +kernel⟩

private def pr36_15_2 : Nat → Ticket 36 15 2
  | 0 => entry 468 c356_112_54 c320_97_52
  | 1 => entry 5851 c391_123_60 c355_108_58
  | _ => entry 6468 c432_136_64 c396_121_62
private def pr36_15_2i : List AQInterval := [⟨0, 319, 2, 4676433, 5450978, 73056949999, 70629467488, 0⟩, ⟨1, 343, 2, 5450979, 7042033, 75236741485, 72667989905, 0⟩, ⟨2, 395, 2, 7042034, 8400000, 0, 0, 0⟩]
private theorem pr36_15_2ok : Graded 36 15 2 :=
  ⟨3, pr36_15_2, pr36_15_2i, by decide +kernel⟩

private def pr37_15_2 : Nat → Ticket 37 15 2
  | 0 => entry 468 c356_112_54 c319_97_52
  | 1 => entry 5851 c391_123_60 c354_108_58
  | _ => entry 6468 c432_136_64 c395_121_62
private def pr37_15_2i : List AQInterval := [⟨0, 320, 2, 4807504, 5606771, 45804338002, 43719648942, 0⟩, ⟨1, 345, 2, 5606772, 7256520, 42930366640, 40554691096, 0⟩, ⟨2, 398, 2, 7256521, 8400000, 0, 0, 0⟩]
private theorem pr37_15_2ok : Graded 37 15 2 :=
  ⟨3, pr37_15_2, pr37_15_2i, by decide +kernel⟩

private def pr38_15_2 : Nat → Ticket 38 15 2
  | 0 => entry 466 c354_112_54 c316_97_52
  | 1 => entry 4695 c398_112_54 c360_97_52
  | _ => entry 8180 c398_112_54 c360_97_52
private def pr38_15_2i : List AQInterval := [⟨0, 320, 2, 4938575, 5753228, 21901942631, 20097411308, 0⟩, ⟨1, 353, 2, 5753229, 6925020, 0, 0, 0⟩, ⟨2, 367, 2, 6925021, 8400000, 0, 0, 0⟩]
private theorem pr38_15_2ok : Graded 38 15 2 :=
  ⟨3, pr38_15_2, pr38_15_2i, by decide +kernel⟩

private def pr39_15_2 : Nat → Ticket 39 15 2
  | 0 => entry 468 c356_112_54 c317_97_52
  | 1 => entry 5851 c391_123_60 c352_108_58
  | _ => entry 9702 c432_136_64 c393_121_62
private def pr39_15_2i : List AQInterval := [⟨0, 323, 2, 5069646, 5897643, 7469071560, 5867412044, 0⟩, ⟨1, 349, 2, 5897644, 7616005, 0, 0, 0⟩, ⟨2, 402, 2, 7616006, 8400000, 0, 0, 0⟩]
private theorem pr39_15_2ok : Graded 39 15 2 :=
  ⟨3, pr39_15_2, pr39_15_2i, by decide +kernel⟩

private def pr40_15_2 : Nat → Ticket 40 15 2
  | 0 => entry 457 c345_112_54 c305_97_52
  | 1 => entry 4761 c395_123_60 c355_108_58
  | _ => entry 5390 c450_136_64 c410_121_62
private def pr40_15_2i : List AQInterval := [⟨0, 316, 2, 5200717, 5895294, 0, 0, 0⟩, ⟨1, 351, 2, 5895295, 7248984, 10539723752, 8445781845, 0⟩, ⟨2, 412, 2, 7248985, 8400000, 117149873405, 113580797228, 0⟩]
private theorem pr40_15_2ok : Graded 40 15 2 :=
  ⟨3, pr40_15_2, pr40_15_2i, by decide +kernel⟩

private def pr41_15_2 : Nat → Ticket 41 15 2
  | 0 => entry 457 c345_112_54 c304_97_52
  | 1 => entry 4761 c395_123_60 c354_108_58
  | _ => entry 5390 c450_136_64 c409_121_62
private def pr41_15_2i : List AQInterval := [⟨0, 317, 2, 5331788, 5945366, 0, 0, 0⟩, ⟨1, 351, 2, 5945367, 7221700, 5128507922, 3036159136, 0⟩, ⟨2, 411, 2, 7221701, 8400000, 120548102711, 117009611348, 0⟩]
private theorem pr41_15_2ok : Graded 41 15 2 :=
  ⟨3, pr41_15_2, pr41_15_2i, by decide +kernel⟩

private def pr42_15_2 : Nat → Ticket 42 15 2
  | 0 => entry 457 c345_112_54 c303_97_52
  | 1 => entry 4761 c395_123_60 c353_108_58
  | _ => entry 5390 c450_136_64 c408_121_62
private def pr42_15_2i : List AQInterval := [⟨0, 319, 2, 5462859, 6032913, 0, 0, 0⟩, ⟨1, 352, 2, 6032914, 7281093, 0, 0, 0⟩, ⟨2, 412, 2, 7281094, 8400000, 129974891343, 125952226863, 0⟩]
private theorem pr42_15_2ok : Graded 42 15 2 :=
  ⟨3, pr42_15_2, pr42_15_2i, by decide +kernel⟩

private def pr43_15_2 : Nat → Ticket 43 15 2
  | 0 => entry 457 c345_112_54 c302_97_52
  | 1 => entry 4761 c395_123_60 c352_108_58
  | _ => entry 5390 c450_136_64 c407_121_62
private def pr43_15_2i : List AQInterval := [⟨0, 320, 2, 5593930, 6064455, 0, 0, 0⟩, ⟨1, 352, 2, 6064456, 7240199, 0, 0, 0⟩, ⟨2, 411, 2, 7240200, 8400000, 148277147594, 144269533816, 0⟩]
private theorem pr43_15_2ok : Graded 43 15 2 :=
  ⟨3, pr43_15_2, pr43_15_2i, by decide +kernel⟩

private def pr44_15_2 : Nat → Ticket 44 15 2
  | 0 => entry 498 c375_123_60 c331_108_58
  | _ => entry 6270 c415_136_64 c371_121_62
private def pr44_15_2i : List AQInterval := [⟨0, 344, 2, 5725001, 6537756, 87285927443, 84289844772, 0⟩, ⟨1, 373, 2, 6537757, 8400000, 115089470084, 111763940725, 0⟩]
private theorem pr44_15_2ok : Graded 44 15 2 :=
  ⟨2, pr44_15_2, pr44_15_2i, by decide +kernel⟩

private def pr45_15_2 : Nat → Ticket 45 15 2
  | 0 => entry 498 c375_123_60 c330_108_58
  | _ => entry 6468 c432_136_64 c387_121_62
private def pr45_15_2i : List AQInterval := [⟨0, 346, 2, 5856072, 6743677, 59978325017, 57376712710, 0⟩, ⟨1, 388, 2, 6743678, 8400000, 153485537240, 149668567841, 0⟩]
private theorem pr45_15_2ok : Graded 45 15 2 :=
  ⟨2, pr45_15_2, pr45_15_2i, by decide +kernel⟩

private def pr46_15_2 : Nat → Ticket 46 15 2
  | 0 => entry 514 c391_123_60 c345_108_58
  | _ => entry 6468 c432_136_64 c386_121_62
private def pr46_15_2i : List AQInterval := [⟨0, 358, 2, 5987143, 6773206, 86303983152, 82833708212, 0⟩, ⟨1, 387, 2, 6773207, 8400000, 135214390105, 131375669836, 0⟩]
private theorem pr46_15_2ok : Graded 46 15 2 :=
  ⟨2, pr46_15_2, pr46_15_2i, by decide +kernel⟩

private def pr47_15_2 : Nat → Ticket 47 15 2
  | 0 => entry 498 c375_123_60 c328_108_58
  | _ => entry 4312 c432_136_64 c385_121_62
private def pr47_15_2i : List AQInterval := [⟨0, 349, 2, 6118214, 7065705, 6303581883, 4277474211, 0⟩, ⟨1, 395, 2, 7065706, 8400000, 128687274807, 124442317912, 0⟩]
private theorem pr47_15_2ok : Graded 47 15 2 :=
  ⟨2, pr47_15_2, pr47_15_2i, by decide +kernel⟩

private def pr48_15_2 : Nat → Ticket 48 15 2
  | 0 => entry 514 c391_123_60 c343_108_58
  | _ => entry 4509 c450_144_69 c402_129_67
private def pr48_15_2i : List AQInterval := [⟨0, 361, 2, 6249285, 7110421, 28901018258, 26561054381, 0⟩, ⟨1, 406, 2, 7110422, 8400000, 319137681140, 309462839153, 0⟩]
private theorem pr48_15_2ok : Graded 48 15 2 :=
  ⟨2, pr48_15_2, pr48_15_2i, by decide +kernel⟩

private def pr49_15_2 : Nat → Ticket 49 15 2
  | 0 => entry 514 c378_136_64 c329_121_62
  | _ => entry 4724 c378_136_64 c329_121_62
private def pr49_15_2i : List AQInterval := [⟨0, 353, 2, 6380356, 7204661, 147456546885, 142805754325, 0⟩, ⟨1, 354, 2, 7204662, 8400000, 0, 0, 0⟩]
private theorem pr49_15_2ok : Graded 49 15 2 :=
  ⟨2, pr49_15_2, pr49_15_2i, by decide +kernel⟩

private def pr50_15_2 : Nat → Ticket 50 15 2
  | 0 => entry 518 c395_123_60 c345_108_58
  | _ => entry 3094 c450_136_64 c400_121_62
private def pr50_15_2i : List AQInterval := [⟨0, 367, 2, 6511427, 7369374, 1199120574, 0, 0⟩, ⟨1, 411, 2, 7369375, 8400000, 193338933515, 187791959189, 0⟩]
private theorem pr50_15_2ok : Graded 50 15 2 :=
  ⟨2, pr50_15_2, pr50_15_2i, by decide +kernel⟩

private def pr51_15_2 : Nat → Ticket 51 15 2
  | 0 => entry 518 c395_123_60 c344_108_58
  | _ => entry 3094 c450_136_64 c399_121_62
private def pr51_15_2i : List AQInterval := [⟨0, 369, 2, 6642498, 7490296, 0, 0, 0⟩, ⟨1, 413, 2, 7490297, 8400000, 180388880970, 173267305393, 0⟩]
private theorem pr51_15_2ok : Graded 51 15 2 :=
  ⟨2, pr51_15_2, pr51_15_2i, by decide +kernel⟩

private def pr52_15_2 : Nat → Ticket 52 15 2
  | 0 => entry 518 c395_123_60 c343_108_58
  | _ => entry 2344 c450_136_64 c398_121_62
private def pr52_15_2i : List AQInterval := [⟨0, 370, 2, 6773569, 7543723, 0, 0, 0⟩, ⟨1, 414, 2, 7543724, 8400000, 202376658338, 193751361876, 0⟩]
private theorem pr52_15_2ok : Graded 52 15 2 :=
  ⟨2, pr52_15_2, pr52_15_2i, by decide +kernel⟩

private def pr53_15_2 : Nat → Ticket 53 15 2
  | 0 => entry 526 c390_136_64 c337_121_62
  | _ => entry 3579 c378_136_64 c325_121_62
private def pr53_15_2i : List AQInterval := [⟨0, 369, 2, 6904640, 8069865, 33830090939, 31097150234, 0⟩, ⟨1, 368, 2, 8069866, 8400000, 0, 0, 0⟩]
private theorem pr53_15_2ok : Graded 53 15 2 :=
  ⟨2, pr53_15_2, pr53_15_2i, by decide +kernel⟩

private def pr54_15_2 : Nat → Ticket 54 15 2
  | 0 => entry 518 c395_123_60 c341_108_58
  | _ => entry 2344 c450_136_64 c396_121_62
private def pr54_15_2i : List AQInterval := [⟨0, 373, 2, 7035711, 7675564, 0, 0, 0⟩, ⟨1, 415, 2, 7675565, 8400000, 138670490377, 134327524951, 0⟩]
private theorem pr54_15_2ok : Graded 54 15 2 :=
  ⟨2, pr54_15_2, pr54_15_2i, by decide +kernel⟩

private def pr55_15_2 : Nat → Ticket 55 15 2
  | _ => entry 544 c400_144_69 c345_129_67
private def pr55_15_2i : List AQInterval := [⟨0, 379, 2, 7166782, 8400000, 68833054739, 65383822831, 0⟩]
private theorem pr55_15_2ok : Graded 55 15 2 :=
  ⟨1, pr55_15_2, pr55_15_2i, by decide +kernel⟩

private def pr56_15_2 : Nat → Ticket 56 15 2
  | _ => entry 551 c415_136_64 c359_121_62
private def pr56_15_2i : List AQInterval := [⟨0, 391, 2, 7297853, 8400000, 60409478277, 57175523852, 0⟩]
private theorem pr56_15_2ok : Graded 56 15 2 :=
  ⟨1, pr56_15_2, pr56_15_2i, by decide +kernel⟩

private def pr57_15_2 : Nat → Ticket 57 15 2
  | _ => entry 551 c415_136_64 c358_121_62
private def pr57_15_2i : List AQInterval := [⟨0, 390, 2, 7428924, 8400000, 878013358, 0, 0⟩]
private theorem pr57_15_2ok : Graded 57 15 2 :=
  ⟨1, pr57_15_2, pr57_15_2i, by decide +kernel⟩

private def pr58_15_2 : Nat → Ticket 58 15 2
  | _ => entry 571 c427_144_69 c369_129_67
private def pr58_15_2i : List AQInterval := [⟨0, 398, 2, 7559995, 8400000, 63678148321, 60103225644, 0⟩]
private theorem pr58_15_2ok : Graded 58 15 2 :=
  ⟨1, pr58_15_2, pr58_15_2i, by decide +kernel⟩

private def pr59_15_2 : Nat → Ticket 59 15 2
  | _ => entry 571 c427_144_69 c368_129_67
private def pr59_15_2i : List AQInterval := [⟨0, 399, 2, 7691066, 8400000, 19492842185, 16210351626, 0⟩]
private theorem pr59_15_2ok : Graded 59 15 2 :=
  ⟨1, pr59_15_2, pr59_15_2i, by decide +kernel⟩

private def pr60_15_2 : Nat → Ticket 60 15 2
  | _ => entry 594 c450_144_69 c390_129_67
private def pr60_15_2i : List AQInterval := [⟨0, 418, 2, 7822137, 8400000, 175536343417, 170354755223, 0⟩]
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
