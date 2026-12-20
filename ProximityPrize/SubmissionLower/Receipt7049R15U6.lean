import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_15_6 : Nat → Ticket 9 15 6
  | 0 => entry 582 c450_132_66 c441_117_60
  | 1 => entry 4055 c450_132_66 c441_117_60
  | 2 => entry 7030 c447_132_66 c438_117_60
  | _ => entry 11606 c417_132_66 c408_117_60
private def pr9_15_6i : List AQInterval := [⟨0, 361, 4, 1137516, 1569000, 0, 0, 0⟩, ⟨1, 352, 3, 1569001, 2258605, 289440661910, 280892946695, 0⟩, ⟨2, 360, 3, 2258606, 3634333, 0, 0, 0⟩, ⟨3, 321, 1, 3634334, 8400000, 1174369720282, 1172162596922, 0⟩]
private theorem pr9_15_6ok : Graded 9 15 6 :=
  ⟨4, pr9_15_6, pr9_15_6i, by decide +kernel⟩

private def pr10_15_6 : Nat → Ticket 10 15 6
  | 0 => entry 573 c450_123_60 c440_108_54
  | 1 => entry 5270 c450_123_60 c440_108_54
  | 2 => entry 9181 c450_123_60 c440_108_54
  | _ => entry 17109 c342_123_60 c332_108_54
private def pr10_15_6i : List AQInterval := [⟨0, 357, 3, 1268587, 2260777, 93518695597, 84590411810, 0⟩, ⟨1, 365, 3, 2260778, 3418422, 0, 0, 0⟩, ⟨2, 365, 2, 3418423, 6688547, 425760373369, 422870766535, 0⟩, ⟨3, 251, 0, 6688548, 8400000, 0, 0, 0⟩]
private theorem pr10_15_6ok : Graded 10 15 6 :=
  ⟨4, pr10_15_6, pr10_15_6i, by decide +kernel⟩

private def pr11_15_6 : Nat → Ticket 11 15 6
  | 0 => entry 573 c450_123_60 c439_108_54
  | 1 => entry 5270 c450_123_60 c439_108_54
  | 2 => entry 9181 c450_123_60 c439_108_54
  | _ => entry 17109 c342_123_60 c331_108_54
private def pr11_15_6i : List AQInterval := [⟨0, 359, 3, 1399658, 2378380, 64174177570, 58211135879, 0⟩, ⟨1, 366, 3, 2378381, 3449782, 0, 0, 0⟩, ⟨2, 364, 2, 3449783, 6494108, 437694866628, 434602051645, 0⟩, ⟨3, 251, 0, 6494109, 8400000, 0, 0, 0⟩]
private theorem pr11_15_6ok : Graded 11 15 6 :=
  ⟨4, pr11_15_6, pr11_15_6i, by decide +kernel⟩

private def pr12_15_6 : Nat → Ticket 12 15 6
  | 0 => entry 582 c450_132_66 c438_117_60
  | 1 => entry 5326 c447_132_66 c435_117_60
  | 2 => entry 7064 c450_132_66 c438_117_60
  | _ => entry 7988 c367_132_66 c355_117_60
private def pr12_15_6i : List AQInterval := [⟨0, 361, 3, 1530729, 2223903, 342360237591, 330144111111, 0⟩, ⟨1, 360, 3, 2223904, 3230623, 47749783177, 43567309005, 0⟩, ⟨2, 382, 3, 3230624, 4709339, 0, 0, 0⟩, ⟨3, 270, 0, 4709340, 8400000, 4630807945, 4532662338, 0⟩]
private theorem pr12_15_6ok : Graded 12 15 6 :=
  ⟨4, pr12_15_6, pr12_15_6i, by decide +kernel⟩

private def pr13_15_6 : Nat → Ticket 13 15 6
  | 0 => entry 582 c450_132_66 c437_117_60
  | 1 => entry 5352 c450_132_66 c437_117_60
  | 2 => entry 9279 c447_132_66 c434_117_60
  | _ => entry 10544 c367_132_66 c354_117_60
private def pr13_15_6i : List AQInterval := [⟨0, 363, 3, 1661800, 2411041, 278645256862, 271103398839, 0⟩, ⟨1, 366, 3, 2411042, 3490915, 0, 0, 0⟩, ⟨2, 381, 3, 3490916, 5052053, 0, 0, 0⟩, ⟨3, 270, 0, 5052054, 8400000, 0, 0, 0⟩]
private theorem pr13_15_6ok : Graded 13 15 6 :=
  ⟨4, pr13_15_6, pr13_15_6i, by decide +kernel⟩

private def pr14_15_6 : Nat → Ticket 14 15 6
  | 0 => entry 573 c450_123_60 c436_108_54
  | 1 => entry 5270 c450_123_60 c436_108_54
  | 2 => entry 9820 c342_123_60 c328_108_54
  | _ => entry 12962 c342_123_60 c328_108_54
private def pr14_15_6i : List AQInterval := [⟨0, 366, 3, 1792871, 2774981, 8216935866, 5147244468, 0⟩, ⟨1, 373, 3, 2774982, 3729095, 0, 0, 0⟩, ⟨2, 287, 2, 3729096, 6446167, 164433710734, 162283810611, 0⟩, ⟨3, 251, 0, 6446168, 8400000, 0, 0, 0⟩]
private theorem pr14_15_6ok : Graded 14 15 6 :=
  ⟨4, pr14_15_6, pr14_15_6i, by decide +kernel⟩

private def pr15_15_6 : Nat → Ticket 15 15 6
  | 0 => entry 582 c450_132_66 c435_117_60
  | 1 => entry 5352 c450_132_66 c435_117_60
  | 2 => entry 9279 c447_132_66 c432_117_60
  | _ => entry 10544 c367_132_66 c352_117_60
private def pr15_15_6i : List AQInterval := [⟨0, 368, 3, 1923942, 2772653, 185677202750, 180261138315, 0⟩, ⟨1, 372, 3, 2772654, 3830852, 0, 0, 0⟩, ⟨2, 387, 3, 3830853, 5270560, 0, 0, 0⟩, ⟨3, 270, 0, 5270561, 8400000, 0, 0, 0⟩]
private theorem pr15_15_6ok : Graded 15 15 6 :=
  ⟨4, pr15_15_6, pr15_15_6i, by decide +kernel⟩

private def pr16_15_6 : Nat → Ticket 16 15 6
  | 0 => entry 582 c450_132_66 c434_117_60
  | 1 => entry 5352 c450_132_66 c434_117_60
  | 2 => entry 9324 c450_132_66 c434_117_60
  | _ => entry 10544 c367_132_66 c351_117_60
private def pr16_15_6i : List AQInterval := [⟨0, 370, 3, 2055013, 2905993, 145423454914, 140241822283, 0⟩, ⟨1, 374, 3, 2905994, 3925483, 0, 0, 0⟩, ⟨2, 391, 3, 3925484, 5335993, 0, 0, 0⟩, ⟨3, 270, 0, 5335994, 8400000, 748328961098, 748020934321, 0⟩]
private theorem pr16_15_6ok : Graded 16 15 6 :=
  ⟨4, pr16_15_6, pr16_15_6i, by decide +kernel⟩

private def pr17_15_6 : Nat → Ticket 17 15 6
  | 0 => entry 578 c450_128_63 c433_113_57
  | 1 => entry 5311 c450_128_63 c433_113_57
  | 2 => entry 9253 c450_128_63 c433_113_57
  | _ => entry 10231 c356_128_63 c339_113_57
private def pr17_15_6i : List AQInterval := [⟨0, 372, 3, 2186084, 3081846, 21313946002, 17605128307, 0⟩, ⟨1, 378, 3, 3081847, 4043784, 0, 0, 0⟩, ⟨2, 393, 3, 4043785, 5183496, 0, 0, 0⟩, ⟨3, 258, 0, 5183497, 8400000, 1322416047142, 1321977580665, 0⟩]
private theorem pr17_15_6ok : Graded 17 15 6 :=
  ⟨4, pr17_15_6, pr17_15_6i, by decide +kernel⟩

private def pr18_15_6 : Nat → Ticket 18 15 6
  | 0 => entry 582 c450_132_66 c432_117_60
  | 1 => entry 5352 c450_132_66 c432_117_60
  | 2 => entry 9279 c447_132_66 c429_117_60
  | _ => entry 10544 c367_132_66 c349_117_60
private def pr18_15_6i : List AQInterval := [⟨0, 374, 3, 2317155, 3156771, 84188672196, 73033056283, 0⟩, ⟨1, 379, 3, 3156772, 4158447, 0, 0, 0⟩, ⟨2, 392, 3, 4158448, 5385695, 0, 0, 0⟩, ⟨3, 267, 0, 5385696, 8400000, 1465704127700, 1465204145038, 0⟩]
private theorem pr18_15_6ok : Graded 18 15 6 :=
  ⟨4, pr18_15_6, pr18_15_6i, by decide +kernel⟩

private def pr19_15_6 : Nat → Ticket 19 15 6
  | 0 => entry 582 c450_132_66 c431_117_60
  | 1 => entry 5352 c450_132_66 c431_117_60
  | 2 => entry 8181 c379_132_66 c360_117_60
  | _ => entry 10544 c367_132_66 c348_117_60
private def pr19_15_6i : List AQInterval := [⟨0, 377, 3, 2448226, 3335606, 50911322408, 43239762301, 0⟩, ⟨1, 382, 3, 3335607, 4292104, 0, 0, 0⟩, ⟨2, 320, 2, 4292105, 6484841, 334924472988, 330098850209, 0⟩, ⟨3, 270, 0, 6484842, 8400000, 0, 0, 0⟩]
private theorem pr19_15_6ok : Graded 19 15 6 :=
  ⟨4, pr19_15_6, pr19_15_6i, by decide +kernel⟩

private def pr20_15_6 : Nat → Ticket 20 15 6
  | 0 => entry 578 c450_128_63 c430_113_57
  | 1 => entry 5311 c450_128_63 c430_113_57
  | 2 => entry 7010 c450_128_63 c430_113_57
  | _ => entry 10457 c367_128_63 c347_113_57
private def pr20_15_6i : List AQInterval := [⟨0, 379, 3, 2579297, 3459588, 0, 0, 0⟩, ⟨1, 384, 3, 3459589, 4249898, 0, 0, 0⟩, ⟨2, 399, 3, 4249899, 4975537, 0, 0, 0⟩, ⟨3, 321, 2, 4975538, 8400000, 0, 0, 0⟩]
private theorem pr20_15_6ok : Graded 20 15 6 :=
  ⟨4, pr20_15_6, pr20_15_6i, by decide +kernel⟩

private def pr21_15_6 : Nat → Ticket 21 15 6
  | 0 => entry 582 c450_132_66 c429_117_60
  | 1 => entry 5352 c450_132_66 c429_117_60
  | 2 => entry 8181 c379_132_66 c358_117_60
  | _ => entry 10544 c367_132_66 c346_117_60
private def pr21_15_6i : List AQInterval := [⟨0, 381, 3, 2710368, 3564163, 19303645440, 14618622853, 0⟩, ⟨1, 386, 3, 3564164, 4439955, 0, 0, 0⟩, ⟨2, 322, 2, 4439956, 6459082, 366396981442, 343194902934, 0⟩, ⟨3, 270, 0, 6459083, 8400000, 0, 0, 0⟩]
private theorem pr21_15_6ok : Graded 21 15 6 :=
  ⟨4, pr21_15_6, pr21_15_6i, by decide +kernel⟩

private def pr22_15_6 : Nat → Ticket 22 15 6
  | 0 => entry 582 c450_132_66 c428_117_60
  | 1 => entry 5352 c450_132_66 c428_117_60
  | 2 => entry 7064 c450_132_66 c428_117_60
  | _ => entry 10544 c367_132_66 c345_117_60
private def pr22_15_6i : List AQInterval := [⟨0, 383, 3, 2841439, 3672619, 0, 0, 0⟩, ⟨1, 387, 3, 3672620, 4460672, 0, 0, 0⟩, ⟨2, 402, 3, 4460673, 5255752, 0, 0, 0⟩, ⟨3, 324, 2, 5255753, 8400000, 0, 0, 0⟩]
private theorem pr22_15_6ok : Graded 22 15 6 :=
  ⟨4, pr22_15_6, pr22_15_6i, by decide +kernel⟩

private def pr23_15_6 : Nat → Ticket 23 15 6
  | 0 => entry 582 c450_132_66 c427_117_60
  | 1 => entry 5352 c450_132_66 c427_117_60
  | 2 => entry 7064 c450_132_66 c427_117_60
  | _ => entry 10544 c367_132_66 c344_117_60
private def pr23_15_6i : List AQInterval := [⟨0, 385, 3, 2972510, 3775738, 0, 0, 0⟩, ⟨1, 389, 3, 3775739, 4524860, 0, 0, 0⟩, ⟨2, 403, 3, 4524861, 5242710, 0, 0, 0⟩, ⟨3, 323, 2, 5242711, 8400000, 0, 0, 0⟩]
private theorem pr23_15_6ok : Graded 23 15 6 :=
  ⟨4, pr23_15_6, pr23_15_6i, by decide +kernel⟩

private def pr24_15_6 : Nat → Ticket 24 15 6
  | 0 => entry 594 c450_144_69 c426_129_63
  | 1 => entry 4139 c450_144_69 c426_129_63
  | 2 => entry 7147 c445_144_69 c421_129_63
  | _ => entry 8721 c400_144_69 c376_129_63
private def pr24_15_6i : List AQInterval := [⟨0, 388, 3, 3103581, 3626166, 334700285415, 315424230034, 0⟩, ⟨1, 387, 3, 3626167, 4380319, 18347643512, 13583244670, 0⟩, ⟨2, 395, 3, 4380320, 5510691, 0, 0, 0⟩, ⟨3, 354, 2, 5510692, 8400000, 288470397987, 284871973250, 0⟩]
private theorem pr24_15_6ok : Graded 24 15 6 :=
  ⟨4, pr24_15_6, pr24_15_6i, by decide +kernel⟩

private def pr25_15_6 : Nat → Ticket 25 15 6
  | 0 => entry 594 c450_144_69 c425_129_63
  | 1 => entry 4139 c450_144_69 c425_129_63
  | 2 => entry 7211 c450_144_69 c425_129_63
  | _ => entry 6607 c400_144_69 c375_129_63
private def pr25_15_6i : List AQInterval := [⟨0, 390, 3, 3234652, 3883290, 230666866156, 221991297174, 0⟩, ⟨1, 392, 3, 3883291, 4694049, 0, 0, 0⟩, ⟨2, 405, 3, 4694050, 5824061, 0, 0, 0⟩, ⟨3, 359, 2, 5824062, 8400000, 197246538719, 194154610781, 0⟩]
private theorem pr25_15_6ok : Graded 25 15 6 :=
  ⟨4, pr25_15_6, pr25_15_6i, by decide +kernel⟩

private def pr26_15_6 : Nat → Ticket 26 15 6
  | 0 => entry 594 c450_144_69 c424_129_63
  | 1 => entry 5463 c450_144_69 c424_129_63
  | 2 => entry 7211 c450_144_69 c424_129_63
  | _ => entry 8721 c400_144_69 c374_129_63
private def pr26_15_6i : List AQInterval := [⟨0, 392, 3, 3365723, 4049811, 166357730921, 158545146340, 0⟩, ⟨1, 393, 3, 4049812, 4925317, 0, 0, 0⟩, ⟨2, 409, 3, 4925318, 5970917, 0, 0, 0⟩, ⟨3, 360, 2, 5970918, 8400000, 125787732251, 122928539427, 0⟩]
private theorem pr26_15_6ok : Graded 26 15 6 :=
  ⟨4, pr26_15_6, pr26_15_6i, by decide +kernel⟩

private def pr27_15_6 : Nat → Ticket 27 15 6
  | 0 => entry 594 c450_144_69 c423_129_63
  | 1 => entry 4103 c445_144_69 c418_129_63
  | 2 => entry 7211 c450_144_69 c423_129_63
  | _ => entry 6607 c400_144_69 c373_129_63
private def pr27_15_6i : List AQInterval := [⟨0, 394, 3, 3496794, 4195640, 111647156108, 105812548383, 0⟩, ⟨1, 394, 3, 4195641, 4944385, 0, 0, 0⟩, ⟨2, 409, 3, 4944386, 5937510, 0, 0, 0⟩, ⟨3, 360, 2, 5937511, 8400000, 185452208070, 181978019325, 0⟩]
private theorem pr27_15_6ok : Graded 27 15 6 :=
  ⟨4, pr27_15_6, pr27_15_6i, by decide +kernel⟩

private def pr28_15_6 : Nat → Ticket 28 15 6
  | 0 => entry 594 c450_144_69 c422_129_63
  | 1 => entry 5415 c445_144_69 c417_129_63
  | 2 => entry 7211 c450_144_69 c422_129_63
  | _ => entry 6607 c400_144_69 c372_129_63
private def pr28_15_6i : List AQInterval := [⟨0, 396, 3, 3627865, 4327856, 64147529944, 58805304362, 0⟩, ⟨1, 394, 3, 4327857, 5093372, 0, 0, 0⟩, ⟨2, 411, 3, 5093373, 5986020, 0, 0, 0⟩, ⟨3, 360, 2, 5986021, 8400000, 162479698069, 159129508493, 0⟩]
private theorem pr28_15_6ok : Graded 28 15 6 :=
  ⟨4, pr28_15_6, pr28_15_6i, by decide +kernel⟩

private def pr29_15_6 : Nat → Ticket 29 15 6
  | 0 => entry 594 c450_144_69 c421_129_63
  | 1 => entry 4509 c450_144_69 c421_129_63
  | 2 => entry 9132 c412_123_60 c383_108_54
  | _ => entry 15216 c450_144_69 c421_129_63
private def pr29_15_6i : List AQInterval := [⟨0, 399, 3, 3758936, 4510168, 24081188959, 19157433110, 0⟩, ⟨1, 403, 3, 4510169, 5251147, 0, 0, 0⟩, ⟨2, 356, 2, 5251148, 7959361, 94771035222, 92271561858, 0⟩, ⟨3, 331, 0, 7959362, 8400000, 0, 0, 0⟩]
private theorem pr29_15_6ok : Graded 29 15 6 :=
  ⟨4, pr29_15_6, pr29_15_6i, by decide +kernel⟩

private def pr30_15_6 : Nat → Ticket 30 15 6
  | 0 => entry 594 c450_144_69 c420_129_63
  | 1 => entry 5415 c445_144_69 c415_129_63
  | 2 => entry 7211 c450_144_69 c420_129_63
  | _ => entry 6607 c400_144_69 c370_129_63
private def pr30_15_6i : List AQInterval := [⟨0, 401, 3, 3890007, 4624560, 0, 0, 0⟩, ⟨1, 399, 3, 4624561, 5284957, 0, 0, 0⟩, ⟨2, 414, 3, 5284958, 6024147, 0, 0, 0⟩, ⟨3, 361, 2, 6024148, 8400000, 218238466110, 214477906228, 0⟩]
private theorem pr30_15_6ok : Graded 30 15 6 :=
  ⟨4, pr30_15_6, pr30_15_6i, by decide +kernel⟩

private def pr31_15_6 : Nat → Ticket 31 15 6
  | 0 => entry 594 c450_144_69 c419_129_63
  | 1 => entry 5541 c345_112_54 c314_97_48
  | _ => entry 8294 c395_123_60 c364_108_54
private def pr31_15_6i : List AQInterval := [⟨0, 403, 3, 4021078, 4729320, 0, 0, 0⟩, ⟨1, 300, 2, 4729321, 5915840, 0, 0, 0⟩, ⟨2, 352, 2, 5915841, 8400000, 0, 0, 0⟩]
private theorem pr31_15_6ok : Graded 31 15 6 :=
  ⟨3, pr31_15_6, pr31_15_6i, by decide +kernel⟩

private def pr32_15_6 : Nat → Ticket 32 15 6
  | 0 => entry 594 c450_144_69 c418_129_63
  | 1 => entry 5541 c345_112_54 c313_97_48
  | _ => entry 8294 c395_123_60 c363_108_54
private def pr32_15_6i : List AQInterval := [⟨0, 405, 3, 4152149, 4828020, 0, 0, 0⟩, ⟨1, 301, 2, 4828021, 5960094, 0, 0, 0⟩, ⟨2, 352, 2, 5960095, 8400000, 0, 0, 0⟩]
private theorem pr32_15_6ok : Graded 32 15 6 :=
  ⟨3, pr32_15_6, pr32_15_6i, by decide +kernel⟩

private def pr33_15_6 : Nat → Ticket 33 15 6
  | 0 => entry 594 c450_144_69 c417_129_63
  | 1 => entry 5541 c345_112_54 c312_97_48
  | _ => entry 8294 c395_123_60 c362_108_54
private def pr33_15_6i : List AQInterval := [⟨0, 407, 3, 4283220, 4920310, 0, 0, 0⟩, ⟨1, 302, 2, 4920311, 6001504, 0, 0, 0⟩, ⟨2, 352, 2, 6001505, 8400000, 0, 0, 0⟩]
private theorem pr33_15_6ok : Graded 33 15 6 :=
  ⟨3, pr33_15_6, pr33_15_6i, by decide +kernel⟩

private def pr34_15_6 : Nat → Ticket 34 15 6
  | 0 => entry 594 c450_144_69 c416_129_63
  | 1 => entry 4509 c450_144_69 c416_129_63
  | 2 => entry 5851 c391_123_60 c357_108_54
  | _ => entry 10144 c450_144_69 c416_129_63
private def pr34_15_6i : List AQInterval := [⟨0, 409, 3, 4414291, 5003168, 0, 0, 0⟩, ⟨1, 410, 3, 5003169, 5406101, 0, 0, 0⟩, ⟨2, 344, 2, 5406102, 7194795, 77828337775, 75274781854, 0⟩, ⟨3, 411, 2, 7194796, 8400000, 67355829442, 64025457521, 0⟩]
private theorem pr34_15_6ok : Graded 34 15 6 :=
  ⟨4, pr34_15_6, pr34_15_6i, by decide +kernel⟩

private def pr35_15_6 : Nat → Ticket 35 15 6
  | 0 => entry 457 c345_112_54 c310_97_48
  | 1 => entry 4761 c395_123_60 c360_108_54
  | _ => entry 8294 c395_123_60 c360_108_54
private def pr35_15_6i : List AQInterval := [⟨0, 308, 2, 4545362, 5182055, 70616678358, 68144868631, 0⟩, ⟨1, 342, 2, 5182056, 6171913, 186020429881, 179859688600, 0⟩, ⟨2, 354, 2, 6171914, 8400000, 0, 0, 0⟩]
private theorem pr35_15_6ok : Graded 35 15 6 :=
  ⟨3, pr35_15_6, pr35_15_6i, by decide +kernel⟩

private def pr36_15_6 : Nat → Ticket 36 15 6
  | 0 => entry 466 c354_112_54 c318_97_48
  | 1 => entry 5967 c380_112_54 c344_97_48
  | _ => entry 8180 c398_112_54 c362_97_48
private def pr36_15_6i : List AQInterval := [⟨0, 317, 2, 4676433, 5434969, 64593665916, 62184822488, 0⟩, ⟨1, 334, 2, 5434970, 6740956, 0, 0, 0⟩, ⟨2, 365, 2, 6740957, 8400000, 0, 0, 0⟩]
private theorem pr36_15_6ok : Graded 36 15 6 :=
  ⟨3, pr36_15_6, pr36_15_6i, by decide +kernel⟩

private def pr37_15_6 : Nat → Ticket 37 15 6
  | 0 => entry 466 c354_112_54 c317_97_48
  | 1 => entry 4695 c398_112_54 c361_97_48
  | _ => entry 6592 c431_112_54 c394_97_48
private def pr37_15_6i : List AQInterval := [⟨0, 318, 2, 4807504, 5580774, 38524028476, 36455773293, 0⟩, ⟨1, 351, 2, 5580775, 6812132, 0, 0, 0⟩, ⟨2, 392, 2, 6812133, 8400000, 0, 0, 0⟩]
private theorem pr37_15_6ok : Graded 37 15 6 :=
  ⟨3, pr37_15_6, pr37_15_6i, by decide +kernel⟩

private def pr38_15_6 : Nat → Ticket 38 15 6
  | 0 => entry 466 c354_112_54 c316_97_48
  | 1 => entry 4695 c398_112_54 c360_97_48
  | _ => entry 8180 c398_112_54 c360_97_48
private def pr38_15_6i : List AQInterval := [⟨0, 320, 2, 4938575, 5753228, 21901942631, 20097411308, 0⟩, ⟨1, 353, 2, 5753229, 6925020, 0, 0, 0⟩, ⟨2, 367, 2, 6925021, 8400000, 0, 0, 0⟩]
private theorem pr38_15_6ok : Graded 38 15 6 :=
  ⟨3, pr38_15_6, pr38_15_6i, by decide +kernel⟩

private def pr39_15_6 : Nat → Ticket 39 15 6
  | 0 => entry 466 c354_112_54 c315_97_48
  | 1 => entry 5967 c380_112_54 c341_97_48
  | _ => entry 6592 c431_112_54 c392_97_48
private def pr39_15_6i : List AQInterval := [⟨0, 321, 2, 5069646, 5864726, 1193927434, 0, 0⟩, ⟨1, 339, 2, 5864727, 6975787, 0, 0, 0⟩, ⟨2, 394, 2, 6975788, 8400000, 0, 0, 0⟩]
private theorem pr39_15_6ok : Graded 39 15 6 :=
  ⟨3, pr39_15_6, pr39_15_6i, by decide +kernel⟩

private def pr40_15_6 : Nat → Ticket 40 15 6
  | 0 => entry 476 c364_112_54 c324_97_48
  | 1 => entry 4695 c398_112_54 c358_97_48
  | _ => entry 8701 c431_112_54 c391_97_48
private def pr40_15_6i : List AQInterval := [⟨0, 330, 2, 5200717, 6011610, 4647136791, 3011062161, 0⟩, ⟨1, 356, 2, 6011611, 7058977, 0, 0, 0⟩, ⟨2, 391, 2, 7058978, 8400000, 0, 0, 0⟩]
private theorem pr40_15_6ok : Graded 40 15 6 :=
  ⟨3, pr40_15_6, pr40_15_6i, by decide +kernel⟩

private def pr41_15_6 : Nat → Ticket 41 15 6
  | 0 => entry 476 c364_112_54 c323_97_48
  | 1 => entry 6197 c398_112_54 c357_97_48
  | _ => entry 8701 c431_112_54 c390_97_48
private def pr41_15_6i : List AQInterval := [⟨0, 331, 2, 5331788, 6078581, 0, 0, 0⟩, ⟨1, 354, 2, 6078582, 7162434, 0, 0, 0⟩, ⟨2, 392, 2, 7162435, 8400000, 0, 0, 0⟩]
private theorem pr41_15_6ok : Graded 41 15 6 :=
  ⟨3, pr41_15_6, pr41_15_6i, by decide +kernel⟩

private def pr42_15_6 : Nat → Ticket 42 15 6
  | 0 => entry 486 c363_123_60 c321_108_54
  | 1 => entry 4623 c380_123_60 c338_108_54
  | _ => entry 7788 c363_123_60 c321_108_54
private def pr42_15_6i : List AQInterval := [⟨0, 330, 2, 5462859, 5950893, 120865856996, 113682247266, 0⟩, ⟨1, 340, 2, 5950894, 7067753, 0, 0, 0⟩, ⟨2, 341, 2, 7067754, 8400000, 0, 0, 0⟩]
private theorem pr42_15_6ok : Graded 42 15 6 :=
  ⟨3, pr42_15_6, pr42_15_6i, by decide +kernel⟩

private def pr43_15_6 : Nat → Ticket 43 15 6
  | 0 => entry 498 c375_123_60 c332_108_54
  | 1 => entry 6088 c412_123_60 c369_108_54
  | _ => entry 6763 c450_144_69 c407_129_63
private def pr43_15_6i : List AQInterval := [⟨0, 341, 2, 5593930, 6249479, 113845676218, 108302111401, 0⟩, ⟨1, 367, 2, 6249480, 7836594, 10328077973, 8178668282, 0⟩, ⟨2, 418, 2, 7836595, 8400000, 0, 0, 0⟩]
private theorem pr43_15_6ok : Graded 43 15 6 :=
  ⟨3, pr43_15_6, pr43_15_6i, by decide +kernel⟩

private def pr44_15_6 : Nat → Ticket 44 15 6
  | 0 => entry 514 c391_123_60 c347_108_54
  | 1 => entry 3901 c391_123_60 c347_108_54
  | _ => entry 4509 c450_144_69 c406_129_63
private def pr44_15_6i : List AQInterval := [⟨0, 352, 2, 5725001, 6196716, 136378927878, 130929973153, 0⟩, ⟨1, 353, 2, 6196717, 7336976, 0, 0, 0⟩, ⟨2, 412, 2, 7336977, 8400000, 183633760731, 179318472531, 0⟩]
private theorem pr44_15_6ok : Graded 44 15 6 :=
  ⟨3, pr44_15_6, pr44_15_6i, by decide +kernel⟩

private def pr45_15_6 : Nat → Ticket 45 15 6
  | 0 => entry 484 c356_128_63 c311_113_57
  | 1 => entry 5006 c416_128_63 c371_113_57
  | _ => entry 5872 c356_128_63 c311_113_57
private def pr45_15_6i : List AQInterval := [⟨0, 332, 2, 5856072, 6590481, 85893978523, 82385295317, 0⟩, ⟨1, 374, 2, 6590482, 8053644, 0, 0, 0⟩, ⟨2, 352, 2, 8053645, 8400000, 0, 0, 0⟩]
private theorem pr45_15_6ok : Graded 45 15 6 :=
  ⟨3, pr45_15_6, pr45_15_6i, by decide +kernel⟩

private def pr46_15_6 : Nat → Ticket 46 15 6
  | 0 => entry 493 c370_123_60 c324_108_54
  | 1 => entry 6548 c417_123_60 c371_108_54
  | _ => entry 9820 c342_123_60 c296_108_54
private def pr46_15_6i : List AQInterval := [⟨0, 343, 2, 5987143, 6876338, 8925836247, 6691322360, 0⟩, ⟨1, 377, 2, 6876339, 8367316, 0, 0, 0⟩, ⟨2, 294, 1, 8367317, 8400000, 329727617443, 327921517381, 0⟩]
private theorem pr46_15_6ok : Graded 46 15 6 :=
  ⟨3, pr46_15_6, pr46_15_6i, by decide +kernel⟩

private def pr47_15_6 : Nat → Ticket 47 15 6
  | 0 => entry 514 c391_123_60 c344_108_54
  | _ => entry 6763 c450_144_69 c403_129_63
private def pr47_15_6i : List AQInterval := [⟨0, 360, 2, 6118214, 6972725, 60332053305, 57261550568, 0⟩, ⟨1, 403, 2, 6972726, 8400000, 341928237228, 330912219585, 0⟩]
private theorem pr47_15_6ok : Graded 47 15 6 :=
  ⟨2, pr47_15_6, pr47_15_6i, by decide +kernel⟩

private def pr48_15_6 : Nat → Ticket 48 15 6
  | 0 => entry 518 c395_123_60 c347_108_54
  | _ => entry 2851 c427_144_69 c379_129_63
private def pr48_15_6i : List AQInterval := [⟨0, 364, 2, 6249285, 7080140, 48640328012, 45816455908, 0⟩, ⟨1, 391, 2, 7080141, 8400000, 157795566044, 153637169084, 0⟩]
private theorem pr48_15_6ok : Graded 48 15 6 :=
  ⟨2, pr48_15_6, pr48_15_6i, by decide +kernel⟩

private def pr49_15_6 : Nat → Ticket 49 15 6
  | 0 => entry 512 c389_123_60 c340_108_54
  | _ => entry 4961 c417_123_60 c368_108_54
private def pr49_15_6i : List AQInterval := [⟨0, 362, 2, 6380356, 7307557, 6217564944, 4111343994, 0⟩, ⟨1, 384, 2, 7307558, 8400000, 0, 0, 0⟩]
private theorem pr49_15_6ok : Graded 49 15 6 :=
  ⟨2, pr49_15_6, pr49_15_6i, by decide +kernel⟩

private def pr50_15_6 : Nat → Ticket 50 15 6
  | 0 => entry 521 c389_132_66 c339_117_60
  | _ => entry 4585 c367_132_66 c317_117_60
private def pr50_15_6i : List AQInterval := [⟨0, 363, 2, 6511427, 7515099, 59145560901, 56166764827, 0⟩, ⟨1, 351, 2, 7515100, 8400000, 0, 0, 0⟩]
private theorem pr50_15_6ok : Graded 50 15 6 :=
  ⟨2, pr50_15_6, pr50_15_6i, by decide +kernel⟩

private def pr51_15_6 : Nat → Ticket 51 15 6
  | 0 => entry 514 c391_123_60 c340_108_54
  | _ => entry 3006 c450_144_69 c399_129_63
private def pr51_15_6i : List AQInterval := [⟨0, 366, 2, 6642498, 7467097, 0, 0, 0⟩, ⟨1, 413, 2, 7467098, 8400000, 253404190682, 245135300555, 0⟩]
private theorem pr51_15_6ok : Graded 51 15 6 :=
  ⟨2, pr51_15_6, pr51_15_6i, by decide +kernel⟩

private def pr52_15_6 : Nat → Ticket 52 15 6
  | 0 => entry 544 c400_144_69 c348_129_63
  | _ => entry 2874 c400_144_69 c348_129_63
private def pr52_15_6i : List AQInterval := [⟨0, 372, 2, 6773569, 7580777, 221155461870, 214429695491, 0⟩, ⟨1, 378, 2, 7580778, 8400000, 0, 0, 0⟩]
private theorem pr52_15_6ok : Graded 52 15 6 :=
  ⟨2, pr52_15_6, pr52_15_6i, by decide +kernel⟩

private def pr53_15_6 : Nat → Ticket 53 15 6
  | 0 => entry 523 c400_123_60 c347_108_54
  | _ => entry 4961 c417_123_60 c364_108_54
private def pr53_15_6i : List AQInterval := [⟨0, 376, 2, 6904640, 7672856, 0, 0, 0⟩, ⟨1, 387, 2, 7672857, 8400000, 0, 0, 0⟩]
private theorem pr53_15_6ok : Graded 53 15 6 :=
  ⟨2, pr53_15_6, pr53_15_6i, by decide +kernel⟩

private def pr54_15_6 : Nat → Ticket 54 15 6
  | 0 => entry 523 c400_123_60 c346_108_54
  | _ => entry 3904 c437_123_60 c383_108_54
private def pr54_15_6i : List AQInterval := [⟨0, 377, 2, 7035711, 7713952, 0, 0, 0⟩, ⟨1, 404, 2, 7713953, 8400000, 0, 0, 0⟩]
private theorem pr54_15_6ok : Graded 54 15 6 :=
  ⟨2, pr54_15_6, pr54_15_6i, by decide +kernel⟩

private def pr55_15_6 : Nat → Ticket 55 15 6
  | _ => entry 544 c400_144_69 c345_129_63
private def pr55_15_6i : List AQInterval := [⟨0, 379, 2, 7166782, 8400000, 64380969200, 60933251119, 0⟩]
private theorem pr55_15_6ok : Graded 55 15 6 :=
  ⟨1, pr55_15_6, pr55_15_6i, by decide +kernel⟩

private def pr56_15_6 : Nat → Ticket 56 15 6
  | _ => entry 544 c400_144_69 c344_129_63
private def pr56_15_6i : List AQInterval := [⟨0, 378, 2, 7297853, 8400000, 0, 0, 0⟩]
private theorem pr56_15_6ok : Graded 56 15 6 :=
  ⟨1, pr56_15_6, pr56_15_6i, by decide +kernel⟩

private def pr57_15_6 : Nat → Ticket 57 15 6
  | _ => entry 571 c427_144_69 c370_129_63
private def pr57_15_6i : List AQInterval := [⟨0, 398, 2, 7428924, 8400000, 116983195199, 113094342286, 0⟩]
private theorem pr57_15_6ok : Graded 57 15 6 :=
  ⟨1, pr57_15_6, pr57_15_6i, by decide +kernel⟩

private def pr58_15_6 : Nat → Ticket 58 15 6
  | _ => entry 571 c427_144_69 c369_129_63
private def pr58_15_6i : List AQInterval := [⟨0, 398, 2, 7559995, 8400000, 58987625532, 55489703641, 0⟩]
private theorem pr58_15_6ok : Graded 58 15 6 :=
  ⟨1, pr58_15_6, pr58_15_6i, by decide +kernel⟩

private def pr59_15_6 : Nat → Ticket 59 15 6
  | _ => entry 571 c427_144_69 c368_129_63
private def pr59_15_6i : List AQInterval := [⟨0, 399, 2, 7691066, 8400000, 15189163952, 11908136749, 0⟩]
private theorem pr59_15_6ok : Graded 59 15 6 :=
  ⟨1, pr59_15_6, pr59_15_6i, by decide +kernel⟩

private def pr60_15_6 : Nat → Ticket 60 15 6
  | _ => entry 594 c450_144_69 c390_129_63
private def pr60_15_6i : List AQInterval := [⟨0, 418, 2, 7822137, 8400000, 168777542899, 163598252913, 0⟩]
private theorem pr60_15_6ok : Graded 60 15 6 :=
  ⟨1, pr60_15_6, pr60_15_6i, by decide +kernel⟩

theorem group_15_6 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 15 6) : Graded d 15 6 := by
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
  | 9 => exact pr9_15_6ok
  | 10 => exact pr10_15_6ok
  | 11 => exact pr11_15_6ok
  | 12 => exact pr12_15_6ok
  | 13 => exact pr13_15_6ok
  | 14 => exact pr14_15_6ok
  | 15 => exact pr15_15_6ok
  | 16 => exact pr16_15_6ok
  | 17 => exact pr17_15_6ok
  | 18 => exact pr18_15_6ok
  | 19 => exact pr19_15_6ok
  | 20 => exact pr20_15_6ok
  | 21 => exact pr21_15_6ok
  | 22 => exact pr22_15_6ok
  | 23 => exact pr23_15_6ok
  | 24 => exact pr24_15_6ok
  | 25 => exact pr25_15_6ok
  | 26 => exact pr26_15_6ok
  | 27 => exact pr27_15_6ok
  | 28 => exact pr28_15_6ok
  | 29 => exact pr29_15_6ok
  | 30 => exact pr30_15_6ok
  | 31 => exact pr31_15_6ok
  | 32 => exact pr32_15_6ok
  | 33 => exact pr33_15_6ok
  | 34 => exact pr34_15_6ok
  | 35 => exact pr35_15_6ok
  | 36 => exact pr36_15_6ok
  | 37 => exact pr37_15_6ok
  | 38 => exact pr38_15_6ok
  | 39 => exact pr39_15_6ok
  | 40 => exact pr40_15_6ok
  | 41 => exact pr41_15_6ok
  | 42 => exact pr42_15_6ok
  | 43 => exact pr43_15_6ok
  | 44 => exact pr44_15_6ok
  | 45 => exact pr45_15_6ok
  | 46 => exact pr46_15_6ok
  | 47 => exact pr47_15_6ok
  | 48 => exact pr48_15_6ok
  | 49 => exact pr49_15_6ok
  | 50 => exact pr50_15_6ok
  | 51 => exact pr51_15_6ok
  | 52 => exact pr52_15_6ok
  | 53 => exact pr53_15_6ok
  | 54 => exact pr54_15_6ok
  | 55 => exact pr55_15_6ok
  | 56 => exact pr56_15_6ok
  | 57 => exact pr57_15_6ok
  | 58 => exact pr58_15_6ok
  | 59 => exact pr59_15_6ok
  | 60 => exact pr60_15_6ok
  | _ + 61 => omega

end
end Koala7049
