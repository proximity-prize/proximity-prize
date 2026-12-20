import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_15_7 : Nat → Ticket 8 15 7
  | 0 => entry 535 c412_123_60 c404_108_53
  | 1 => entry 6088 c412_123_60 c404_108_53
  | 2 => entry 9132 c412_123_60 c404_108_53
  | _ => entry 15216 c450_144_69 c442_129_62
private def pr8_15_7i : List AQInterval := [⟨0, 324, 3, 1006445, 1796778, 140662738018, 136415687629, 0⟩, ⟨1, 328, 3, 1796779, 2946419, 0, 0, 0⟩, ⟨2, 330, 2, 2946420, 5867375, 417436886027, 414585432148, 0⟩, ⟨3, 331, 0, 5867376, 8400000, 0, 0, 0⟩]
private theorem pr8_15_7ok : Graded 8 15 7 :=
  ⟨4, pr8_15_7, pr8_15_7i, by decide +kernel⟩

private def pr9_15_7 : Nat → Ticket 9 15 7
  | 0 => entry 582 c450_132_66 c441_117_59
  | 1 => entry 4055 c450_132_66 c441_117_59
  | 2 => entry 7030 c447_132_66 c438_117_59
  | _ => entry 11606 c417_132_66 c408_117_59
private def pr9_15_7i : List AQInterval := [⟨0, 361, 4, 1137516, 1569000, 0, 0, 0⟩, ⟨1, 352, 3, 1569001, 2258605, 289440661910, 280892946695, 0⟩, ⟨2, 360, 3, 2258606, 3634333, 0, 0, 0⟩, ⟨3, 321, 1, 3634334, 8400000, 1174369720282, 1172162596922, 0⟩]
private theorem pr9_15_7ok : Graded 9 15 7 :=
  ⟨4, pr9_15_7, pr9_15_7i, by decide +kernel⟩

private def pr10_15_7 : Nat → Ticket 10 15 7
  | 0 => entry 578 c450_128_63 c440_113_56
  | 1 => entry 5311 c450_128_63 c440_113_56
  | 2 => entry 9253 c450_128_63 c440_113_56
  | _ => entry 13504 c356_128_63 c346_113_56
private def pr10_15_7i : List AQInterval := [⟨0, 357, 3, 1268587, 2145921, 232483174021, 226441891295, 0⟩, ⟨1, 362, 3, 2145922, 3299590, 0, 0, 0⟩, ⟨2, 362, 2, 3299591, 6283880, 585322961715, 581311573867, 0⟩, ⟨3, 262, 0, 6283881, 8400000, 0, 0, 0⟩]
private theorem pr10_15_7ok : Graded 10 15 7 :=
  ⟨4, pr10_15_7, pr10_15_7i, by decide +kernel⟩

private def pr11_15_7 : Nat → Ticket 11 15 7
  | 0 => entry 573 c450_123_60 c439_108_53
  | 1 => entry 5270 c450_123_60 c439_108_53
  | 2 => entry 9181 c450_123_60 c439_108_53
  | _ => entry 17109 c342_123_60 c331_108_53
private def pr11_15_7i : List AQInterval := [⟨0, 359, 3, 1399658, 2379252, 61809692841, 57040218169, 0⟩, ⟨1, 366, 3, 2379253, 3446317, 0, 0, 0⟩, ⟨2, 364, 2, 3446318, 6485010, 438136985507, 435046682129, 0⟩, ⟨3, 251, 0, 6485011, 8400000, 0, 0, 0⟩]
private theorem pr11_15_7ok : Graded 11 15 7 :=
  ⟨4, pr11_15_7, pr11_15_7i, by decide +kernel⟩

private def pr12_15_7 : Nat → Ticket 12 15 7
  | 0 => entry 582 c450_132_66 c438_117_59
  | 1 => entry 5326 c447_132_66 c435_117_59
  | 2 => entry 7064 c450_132_66 c438_117_59
  | _ => entry 7988 c367_132_66 c355_117_59
private def pr12_15_7i : List AQInterval := [⟨0, 361, 3, 1530729, 2223903, 342360237591, 330144111111, 0⟩, ⟨1, 360, 3, 2223904, 3230623, 47749783177, 43567309005, 0⟩, ⟨2, 382, 3, 3230624, 4709339, 0, 0, 0⟩, ⟨3, 270, 0, 4709340, 8400000, 4630807945, 4532662338, 0⟩]
private theorem pr12_15_7ok : Graded 12 15 7 :=
  ⟨4, pr12_15_7, pr12_15_7i, by decide +kernel⟩

private def pr13_15_7 : Nat → Ticket 13 15 7
  | 0 => entry 573 c450_123_60 c437_108_53
  | 1 => entry 5270 c450_123_60 c437_108_53
  | 2 => entry 8643 c417_123_60 c404_108_53
  | _ => entry 12962 c342_123_60 c329_108_53
private def pr13_15_7i : List AQInterval := [⟨0, 363, 3, 1661800, 2608096, 34285728347, 28693703497, 0⟩, ⟨1, 370, 3, 2608097, 3603986, 0, 0, 0⟩, ⟨2, 341, 2, 3603987, 6313084, 346974771769, 343994651826, 0⟩, ⟨3, 251, 0, 6313085, 8400000, 0, 0, 0⟩]
private theorem pr13_15_7ok : Graded 13 15 7 :=
  ⟨4, pr13_15_7, pr13_15_7i, by decide +kernel⟩

private def pr14_15_7 : Nat → Ticket 14 15 7
  | 0 => entry 582 c450_132_66 c436_117_59
  | 1 => entry 5352 c450_132_66 c436_117_59
  | 2 => entry 9324 c450_132_66 c436_117_59
  | _ => entry 10544 c367_132_66 c353_117_59
private def pr14_15_7i : List AQInterval := [⟨0, 366, 3, 1792871, 2628241, 230898973309, 224075793918, 0⟩, ⟨1, 370, 3, 2628242, 3731916, 0, 0, 0⟩, ⟨2, 388, 3, 3731917, 5264644, 0, 0, 0⟩, ⟨3, 270, 0, 5264645, 8400000, 0, 0, 0⟩]
private theorem pr14_15_7ok : Graded 14 15 7 :=
  ⟨4, pr14_15_7, pr14_15_7i, by decide +kernel⟩

private def pr15_15_7 : Nat → Ticket 15 15 7
  | 0 => entry 582 c450_132_66 c435_117_59
  | 1 => entry 5352 c450_132_66 c435_117_59
  | 2 => entry 9279 c447_132_66 c432_117_59
  | _ => entry 10544 c367_132_66 c352_117_59
private def pr15_15_7i : List AQInterval := [⟨0, 368, 3, 1923942, 2772653, 185677202750, 180261138315, 0⟩, ⟨1, 372, 3, 2772654, 3830852, 0, 0, 0⟩, ⟨2, 387, 3, 3830853, 5270560, 0, 0, 0⟩, ⟨3, 270, 0, 5270561, 8400000, 0, 0, 0⟩]
private theorem pr15_15_7ok : Graded 15 15 7 :=
  ⟨4, pr15_15_7, pr15_15_7i, by decide +kernel⟩

private def pr16_15_7 : Nat → Ticket 16 15 7
  | 0 => entry 582 c450_132_66 c434_117_59
  | 1 => entry 5352 c450_132_66 c434_117_59
  | 2 => entry 9324 c450_132_66 c434_117_59
  | _ => entry 10544 c367_132_66 c351_117_59
private def pr16_15_7i : List AQInterval := [⟨0, 370, 3, 2055013, 2905993, 145423454914, 140241822283, 0⟩, ⟨1, 374, 3, 2905994, 3925483, 0, 0, 0⟩, ⟨2, 391, 3, 3925484, 5335993, 0, 0, 0⟩, ⟨3, 270, 0, 5335994, 8400000, 748328961098, 748020934321, 0⟩]
private theorem pr16_15_7ok : Graded 16 15 7 :=
  ⟨4, pr16_15_7, pr16_15_7i, by decide +kernel⟩

private def pr17_15_7 : Nat → Ticket 17 15 7
  | 0 => entry 573 c450_123_60 c433_108_53
  | 1 => entry 5270 c450_123_60 c433_108_53
  | 2 => entry 8054 c380_123_60 c363_108_53
  | _ => entry 9820 c342_123_60 c325_108_53
private def pr17_15_7i : List AQInterval := [⟨0, 372, 3, 2186084, 3080000, 0, 0, 0⟩, ⟨1, 378, 3, 3080001, 3869631, 0, 0, 0⟩, ⟨2, 317, 2, 3869632, 5977705, 307529933361, 301608251940, 0⟩, ⟨3, 251, 0, 5977706, 8400000, 0, 0, 0⟩]
private theorem pr17_15_7ok : Graded 17 15 7 :=
  ⟨4, pr17_15_7, pr17_15_7i, by decide +kernel⟩

private def pr18_15_7 : Nat → Ticket 18 15 7
  | 0 => entry 582 c450_132_66 c432_117_59
  | 1 => entry 5352 c450_132_66 c432_117_59
  | 2 => entry 9279 c447_132_66 c429_117_59
  | _ => entry 10544 c367_132_66 c349_117_59
private def pr18_15_7i : List AQInterval := [⟨0, 374, 3, 2317155, 3156771, 84188672196, 73033056283, 0⟩, ⟨1, 379, 3, 3156772, 4158447, 0, 0, 0⟩, ⟨2, 392, 3, 4158448, 5385695, 0, 0, 0⟩, ⟨3, 267, 0, 5385696, 8400000, 1465704127700, 1465204145038, 0⟩]
private theorem pr18_15_7ok : Graded 18 15 7 :=
  ⟨4, pr18_15_7, pr18_15_7i, by decide +kernel⟩

private def pr19_15_7 : Nat → Ticket 19 15 7
  | 0 => entry 582 c450_132_66 c431_117_59
  | 1 => entry 5352 c450_132_66 c431_117_59
  | 2 => entry 8181 c379_132_66 c360_117_59
  | _ => entry 10544 c367_132_66 c348_117_59
private def pr19_15_7i : List AQInterval := [⟨0, 377, 3, 2448226, 3335606, 50911322408, 43239762301, 0⟩, ⟨1, 382, 3, 3335607, 4292104, 0, 0, 0⟩, ⟨2, 320, 2, 4292105, 6484841, 334924472988, 330098850209, 0⟩, ⟨3, 270, 0, 6484842, 8400000, 0, 0, 0⟩]
private theorem pr19_15_7ok : Graded 19 15 7 :=
  ⟨4, pr19_15_7, pr19_15_7i, by decide +kernel⟩

private def pr20_15_7 : Nat → Ticket 20 15 7
  | 0 => entry 578 c450_128_63 c430_113_56
  | 1 => entry 5311 c450_128_63 c430_113_56
  | 2 => entry 7010 c450_128_63 c430_113_56
  | _ => entry 10457 c367_128_63 c347_113_56
private def pr20_15_7i : List AQInterval := [⟨0, 379, 3, 2579297, 3459588, 0, 0, 0⟩, ⟨1, 384, 3, 3459589, 4249898, 0, 0, 0⟩, ⟨2, 399, 3, 4249899, 4975537, 0, 0, 0⟩, ⟨3, 321, 2, 4975538, 8400000, 0, 0, 0⟩]
private theorem pr20_15_7ok : Graded 20 15 7 :=
  ⟨4, pr20_15_7, pr20_15_7i, by decide +kernel⟩

private def pr21_15_7 : Nat → Ticket 21 15 7
  | 0 => entry 582 c450_132_66 c429_117_59
  | 1 => entry 5352 c450_132_66 c429_117_59
  | 2 => entry 8181 c379_132_66 c358_117_59
  | _ => entry 10544 c367_132_66 c346_117_59
private def pr21_15_7i : List AQInterval := [⟨0, 381, 3, 2710368, 3564163, 19303645440, 14618622853, 0⟩, ⟨1, 386, 3, 3564164, 4439955, 0, 0, 0⟩, ⟨2, 322, 2, 4439956, 6459082, 366396981442, 343194902934, 0⟩, ⟨3, 270, 0, 6459083, 8400000, 0, 0, 0⟩]
private theorem pr21_15_7ok : Graded 21 15 7 :=
  ⟨4, pr21_15_7, pr21_15_7i, by decide +kernel⟩

private def pr22_15_7 : Nat → Ticket 22 15 7
  | 0 => entry 582 c450_132_66 c428_117_59
  | 1 => entry 5352 c450_132_66 c428_117_59
  | 2 => entry 7064 c450_132_66 c428_117_59
  | _ => entry 10544 c367_132_66 c345_117_59
private def pr22_15_7i : List AQInterval := [⟨0, 383, 3, 2841439, 3672619, 0, 0, 0⟩, ⟨1, 387, 3, 3672620, 4460672, 0, 0, 0⟩, ⟨2, 402, 3, 4460673, 5255752, 0, 0, 0⟩, ⟨3, 324, 2, 5255753, 8400000, 0, 0, 0⟩]
private theorem pr22_15_7ok : Graded 22 15 7 :=
  ⟨4, pr22_15_7, pr22_15_7i, by decide +kernel⟩

private def pr23_15_7 : Nat → Ticket 23 15 7
  | 0 => entry 582 c450_132_66 c427_117_59
  | 1 => entry 5352 c450_132_66 c427_117_59
  | 2 => entry 7064 c450_132_66 c427_117_59
  | _ => entry 10544 c367_132_66 c344_117_59
private def pr23_15_7i : List AQInterval := [⟨0, 385, 3, 2972510, 3775738, 0, 0, 0⟩, ⟨1, 389, 3, 3775739, 4524860, 0, 0, 0⟩, ⟨2, 403, 3, 4524861, 5242710, 0, 0, 0⟩, ⟨3, 323, 2, 5242711, 8400000, 0, 0, 0⟩]
private theorem pr23_15_7ok : Graded 23 15 7 :=
  ⟨4, pr23_15_7, pr23_15_7i, by decide +kernel⟩

private def pr24_15_7 : Nat → Ticket 24 15 7
  | 0 => entry 594 c450_144_69 c426_129_62
  | 1 => entry 4139 c450_144_69 c426_129_62
  | 2 => entry 7211 c450_144_69 c426_129_62
  | _ => entry 8721 c400_144_69 c376_129_62
private def pr24_15_7i : List AQInterval := [⟨0, 388, 3, 3103581, 3711141, 283337951072, 273631314647, 0⟩, ⟨1, 389, 3, 3711142, 4519524, 0, 0, 0⟩, ⟨2, 402, 3, 4519525, 5693015, 0, 0, 0⟩, ⟨3, 357, 2, 5693016, 8400000, 206457454150, 203351147767, 0⟩]
private theorem pr24_15_7ok : Graded 24 15 7 :=
  ⟨4, pr24_15_7, pr24_15_7i, by decide +kernel⟩

private def pr25_15_7 : Nat → Ticket 25 15 7
  | 0 => entry 594 c450_144_69 c425_129_62
  | 1 => entry 4103 c445_144_69 c420_129_62
  | 2 => entry 7211 c450_144_69 c425_129_62
  | _ => entry 8721 c400_144_69 c375_129_62
private def pr25_15_7i : List AQInterval := [⟨0, 390, 3, 3234652, 3901990, 207977660809, 199729612145, 0⟩, ⟨1, 389, 3, 3901991, 4696450, 0, 0, 0⟩, ⟨2, 405, 3, 4696451, 5803439, 0, 0, 0⟩, ⟨3, 358, 2, 5803440, 8400000, 170323888154, 167263182603, 0⟩]
private theorem pr25_15_7ok : Graded 25 15 7 :=
  ⟨4, pr25_15_7, pr25_15_7i, by decide +kernel⟩

private def pr26_15_7 : Nat → Ticket 26 15 7
  | 0 => entry 594 c450_144_69 c424_129_62
  | 1 => entry 4139 c450_144_69 c424_129_62
  | 2 => entry 7211 c450_144_69 c424_129_62
  | _ => entry 6607 c400_144_69 c374_129_62
private def pr26_15_7i : List AQInterval := [⟨0, 392, 3, 3365723, 4062836, 146071524129, 140131349381, 0⟩, ⟨1, 395, 3, 4062837, 4839475, 0, 0, 0⟩, ⟨2, 407, 3, 4839476, 5862044, 0, 0, 0⟩, ⟨3, 359, 2, 5862045, 8400000, 182498670004, 179247074186, 0⟩]
private theorem pr26_15_7ok : Graded 26 15 7 :=
  ⟨4, pr26_15_7, pr26_15_7i, by decide +kernel⟩

private def pr27_15_7 : Nat → Ticket 27 15 7
  | 0 => entry 594 c450_144_69 c423_129_62
  | 1 => entry 5415 c445_144_69 c418_129_62
  | 2 => entry 7211 c450_144_69 c423_129_62
  | _ => entry 6607 c400_144_69 c373_129_62
private def pr27_15_7i : List AQInterval := [⟨0, 394, 3, 3496794, 4200398, 95850754602, 90021518014, 0⟩, ⟨1, 392, 3, 4200399, 5002801, 0, 0, 0⟩, ⟨2, 410, 3, 5002802, 5957408, 0, 0, 0⟩, ⟨3, 360, 2, 5957409, 8400000, 156473988262, 153280487445, 0⟩]
private theorem pr27_15_7ok : Graded 27 15 7 :=
  ⟨4, pr27_15_7, pr27_15_7i, by decide +kernel⟩

private def pr28_15_7 : Nat → Ticket 28 15 7
  | 0 => entry 594 c450_144_69 c422_129_62
  | 1 => entry 4509 c450_144_69 c422_129_62
  | 2 => entry 8776 c391_123_60 c363_108_53
  | _ => entry 15216 c450_144_69 c422_129_62
private def pr28_15_7i : List AQInterval := [⟨0, 396, 3, 3627865, 4330034, 49686827363, 44349518753, 0⟩, ⟨1, 400, 3, 4330035, 5110493, 0, 0, 0⟩, ⟨2, 339, 2, 5110494, 7746813, 50345578987, 48115330049, 0⟩, ⟨3, 331, 0, 7746814, 8400000, 0, 0, 0⟩]
private theorem pr28_15_7ok : Graded 28 15 7 :=
  ⟨4, pr28_15_7, pr28_15_7i, by decide +kernel⟩

private def pr29_15_7 : Nat → Ticket 29 15 7
  | 0 => entry 594 c450_144_69 c421_129_62
  | 1 => entry 4509 c450_144_69 c421_129_62
  | 2 => entry 8776 c391_123_60 c362_108_53
  | _ => entry 15216 c450_144_69 c421_129_62
private def pr29_15_7i : List AQInterval := [⟨0, 399, 3, 3758936, 4510250, 10755471097, 5836246300, 0⟩, ⟨1, 403, 3, 4510251, 5233751, 0, 0, 0⟩, ⟨2, 340, 2, 5233752, 7860754, 22715456099, 20620407924, 0⟩, ⟨3, 331, 0, 7860755, 8400000, 0, 0, 0⟩]
private theorem pr29_15_7ok : Graded 29 15 7 :=
  ⟨4, pr29_15_7, pr29_15_7i, by decide +kernel⟩

private def pr30_15_7 : Nat → Ticket 30 15 7
  | 0 => entry 594 c450_144_69 c420_129_62
  | 1 => entry 4509 c450_144_69 c420_129_62
  | 2 => entry 8776 c391_123_60 c361_108_53
  | _ => entry 10144 c450_144_69 c420_129_62
private def pr30_15_7i : List AQInterval := [⟨0, 401, 3, 3890007, 4620037, 0, 0, 0⟩, ⟨1, 405, 3, 4620038, 5300910, 0, 0, 0⟩, ⟨2, 341, 2, 5300911, 7908677, 21381437467, 19396159389, 0⟩, ⟨3, 331, 0, 7908678, 8400000, 0, 0, 0⟩]
private theorem pr30_15_7ok : Graded 30 15 7 :=
  ⟨4, pr30_15_7, pr30_15_7i, by decide +kernel⟩

private def pr31_15_7 : Nat → Ticket 31 15 7
  | 0 => entry 594 c450_144_69 c419_129_62
  | 1 => entry 4509 c450_144_69 c419_129_62
  | 2 => entry 5851 c391_123_60 c360_108_53
  | _ => entry 10144 c450_144_69 c419_129_62
private def pr31_15_7i : List AQInterval := [⟨0, 403, 3, 4021078, 4721592, 0, 0, 0⟩, ⟨1, 406, 3, 4721593, 5317219, 0, 0, 0⟩, ⟨2, 345, 2, 5317220, 7322675, 95255684764, 92392851775, 0⟩, ⟨3, 370, 1, 7322676, 8400000, 1269712763712, 1265424548915, 0⟩]
private theorem pr31_15_7ok : Graded 31 15 7 :=
  ⟨4, pr31_15_7, pr31_15_7i, by decide +kernel⟩

private def pr32_15_7 : Nat → Ticket 32 15 7
  | 0 => entry 594 c450_144_69 c418_129_62
  | 1 => entry 5541 c345_112_54 c313_97_47
  | _ => entry 8294 c395_123_60 c363_108_53
private def pr32_15_7i : List AQInterval := [⟨0, 405, 3, 4152149, 4817247, 0, 0, 0⟩, ⟨1, 301, 2, 4817248, 5947968, 0, 0, 0⟩, ⟨2, 352, 2, 5947969, 8400000, 0, 0, 0⟩]
private theorem pr32_15_7ok : Graded 32 15 7 :=
  ⟨3, pr32_15_7, pr32_15_7i, by decide +kernel⟩

private def pr33_15_7 : Nat → Ticket 33 15 7
  | 0 => entry 594 c450_144_69 c417_129_62
  | 1 => entry 5541 c345_112_54 c312_97_47
  | _ => entry 8294 c395_123_60 c362_108_53
private def pr33_15_7i : List AQInterval := [⟨0, 407, 3, 4283220, 4906887, 0, 0, 0⟩, ⟨1, 302, 2, 4906888, 5988821, 0, 0, 0⟩, ⟨2, 352, 2, 5988822, 8400000, 0, 0, 0⟩]
private theorem pr33_15_7ok : Graded 33 15 7 :=
  ⟨3, pr33_15_7, pr33_15_7i, by decide +kernel⟩

private def pr34_15_7 : Nat → Ticket 34 15 7
  | 0 => entry 594 c450_144_69 c416_129_62
  | 1 => entry 4509 c450_144_69 c416_129_62
  | 2 => entry 5851 c391_123_60 c357_108_53
  | _ => entry 10144 c450_144_69 c416_129_62
private def pr34_15_7i : List AQInterval := [⟨0, 409, 3, 4414291, 4990368, 0, 0, 0⟩, ⟨1, 410, 3, 4990369, 5380395, 0, 0, 0⟩, ⟨2, 344, 2, 5380396, 7164191, 87995362072, 85355318726, 0⟩, ⟨3, 411, 2, 7164192, 8400000, 84893858101, 81383253021, 0⟩]
private theorem pr34_15_7ok : Graded 34 15 7 :=
  ⟨4, pr34_15_7, pr34_15_7i, by decide +kernel⟩

private def pr35_15_7 : Nat → Ticket 35 15 7
  | 0 => entry 466 c354_112_54 c319_97_47
  | 1 => entry 4695 c398_112_54 c363_97_47
  | _ => entry 8701 c431_112_54 c396_97_47
private def pr35_15_7i : List AQInterval := [⟨0, 315, 2, 4545362, 5242045, 80815740851, 77962989863, 0⟩, ⟨1, 346, 2, 5242046, 6466769, 680017971, 0, 0⟩, ⟨2, 385, 2, 6466770, 8400000, 0, 0, 0⟩]
private theorem pr35_15_7ok : Graded 35 15 7 :=
  ⟨3, pr35_15_7, pr35_15_7i, by decide +kernel⟩

private def pr36_15_7 : Nat → Ticket 36 15 7
  | 0 => entry 466 c354_112_54 c318_97_47
  | 1 => entry 6197 c398_112_54 c362_97_47
  | _ => entry 10396 c380_112_54 c344_97_47
private def pr36_15_7i : List AQInterval := [⟨0, 317, 2, 4676433, 5446086, 59009756724, 56602811967, 0⟩, ⟨1, 347, 2, 5446087, 6851424, 0, 0, 0⟩, ⟨2, 350, 2, 6851425, 8400000, 0, 0, 0⟩]
private theorem pr36_15_7ok : Graded 36 15 7 :=
  ⟨3, pr36_15_7, pr36_15_7i, by decide +kernel⟩

private def pr37_15_7 : Nat → Ticket 37 15 7
  | 0 => entry 466 c354_112_54 c317_97_47
  | 1 => entry 4695 c398_112_54 c361_97_47
  | _ => entry 6592 c431_112_54 c394_97_47
private def pr37_15_7i : List AQInterval := [⟨0, 318, 2, 4807504, 5586821, 33732754565, 31666128539, 0⟩, ⟨1, 351, 2, 5586822, 6799430, 0, 0, 0⟩, ⟨2, 392, 2, 6799431, 8400000, 0, 0, 0⟩]
private theorem pr37_15_7ok : Graded 37 15 7 :=
  ⟨3, pr37_15_7, pr37_15_7i, by decide +kernel⟩

private def pr38_15_7 : Nat → Ticket 38 15 7
  | 0 => entry 466 c354_112_54 c316_97_47
  | 1 => entry 4695 c398_112_54 c360_97_47
  | _ => entry 6592 c431_112_54 c393_97_47
private def pr38_15_7i : List AQInterval := [⟨0, 320, 2, 4938575, 5755887, 17724464076, 15921353205, 0⟩, ⟨1, 353, 2, 5755888, 6910492, 0, 0, 0⟩, ⟨2, 393, 2, 6910493, 8400000, 0, 0, 0⟩]
private theorem pr38_15_7ok : Graded 38 15 7 :=
  ⟨3, pr38_15_7, pr38_15_7i, by decide +kernel⟩

private def pr39_15_7 : Nat → Ticket 39 15 7
  | 0 => entry 476 c364_112_54 c325_97_47
  | 1 => entry 4695 c398_112_54 c359_97_47
  | _ => entry 8701 c431_112_54 c392_97_47
private def pr39_15_7i : List AQInterval := [⟨0, 328, 2, 5069646, 5857512, 14202001625, 12370535837, 0⟩, ⟨1, 354, 2, 5857513, 6943343, 0, 0, 0⟩, ⟨2, 390, 2, 6943344, 8400000, 0, 0, 0⟩]
private theorem pr39_15_7ok : Graded 39 15 7 :=
  ⟨3, pr39_15_7, pr39_15_7i, by decide +kernel⟩

private def pr40_15_7 : Nat → Ticket 40 15 7
  | 0 => entry 476 c364_112_54 c324_97_47
  | 1 => entry 4695 c398_112_54 c358_97_47
  | _ => entry 8701 c431_112_54 c391_97_47
private def pr40_15_7i : List AQInterval := [⟨0, 330, 2, 5200717, 6009804, 845708703, 0, 0⟩, ⟨1, 356, 2, 6009805, 7041375, 0, 0, 0⟩, ⟨2, 390, 2, 7041376, 8400000, 0, 0, 0⟩]
private theorem pr40_15_7ok : Graded 40 15 7 :=
  ⟨3, pr40_15_7, pr40_15_7i, by decide +kernel⟩

private def pr41_15_7 : Nat → Ticket 41 15 7
  | 0 => entry 492 c380_112_54 c339_97_47
  | 1 => entry 6197 c398_112_54 c357_97_47
  | _ => entry 8701 c431_112_54 c390_97_47
private def pr41_15_7i : List AQInterval := [⟨0, 343, 2, 5331788, 6078885, 23577649975, 21617898764, 0⟩, ⟨1, 354, 2, 6078886, 7143458, 0, 0, 0⟩, ⟨2, 391, 2, 7143459, 8400000, 0, 0, 0⟩]
private theorem pr41_15_7ok : Graded 41 15 7 :=
  ⟨3, pr41_15_7, pr41_15_7i, by decide +kernel⟩

private def pr42_15_7 : Nat → Ticket 42 15 7
  | 0 => entry 480 c357_123_60 c315_108_53
  | 1 => entry 3901 c391_123_60 c349_108_53
  | _ => entry 4509 c450_144_69 c408_129_62
private def pr42_15_7i : List AQInterval := [⟨0, 327, 2, 5462859, 5995410, 114639254029, 107626112139, 0⟩, ⟨1, 351, 2, 5995411, 7212433, 9564013598, 7507963087, 0⟩, ⟨2, 411, 2, 7212434, 8400000, 209624859161, 204939509022, 0⟩]
private theorem pr42_15_7ok : Graded 42 15 7 :=
  ⟨3, pr42_15_7, pr42_15_7i, by decide +kernel⟩

private def pr43_15_7 : Nat → Ticket 43 15 7
  | 0 => entry 486 c363_123_60 c320_108_53
  | 1 => entry 4961 c417_123_60 c374_108_53
  | _ => entry 7440 c342_123_60 c299_108_53
private def pr43_15_7i : List AQInterval := [⟨0, 334, 2, 5593930, 6371217, 82383795003, 79368817911, 0⟩, ⟨1, 373, 2, 6371218, 7804365, 4049117472, 1864297377, 0⟩, ⟨2, 338, 2, 7804366, 8400000, 0, 0, 0⟩]
private theorem pr43_15_7ok : Graded 43 15 7 :=
  ⟨3, pr43_15_7, pr43_15_7i, by decide +kernel⟩

private def pr44_15_7 : Nat → Ticket 44 15 7
  | 0 => entry 514 c391_123_60 c347_108_53
  | 1 => entry 4059 c412_123_60 c368_108_53
  | _ => entry 4509 c450_144_69 c406_129_62
private def pr44_15_7i : List AQInterval := [⟨0, 352, 2, 5725001, 6209196, 131419283851, 125972015576, 0⟩, ⟨1, 368, 2, 6209197, 7333327, 46457814756, 44061051981, 0⟩, ⟨2, 412, 2, 7333328, 8400000, 175513720661, 171206421442, 0⟩]
private theorem pr44_15_7ok : Graded 44 15 7 :=
  ⟨3, pr44_15_7, pr44_15_7i, by decide +kernel⟩

private def pr45_15_7 : Nat → Ticket 45 15 7
  | 0 => entry 493 c370_123_60 c325_108_53
  | 1 => entry 5153 c437_123_60 c392_108_53
  | _ => entry 9820 c342_123_60 c297_108_53
private def pr45_15_7i : List AQInterval := [⟨0, 342, 2, 5856072, 6744609, 37150500030, 34655227725, 0⟩, ⟨1, 392, 2, 6744610, 8141586, 27885881942, 25355566473, 0⟩, ⟨2, 291, 1, 8141587, 8400000, 344730768536, 342604861633, 0⟩]
private theorem pr45_15_7ok : Graded 45 15 7 :=
  ⟨3, pr45_15_7, pr45_15_7i, by decide +kernel⟩

private def pr46_15_7 : Nat → Ticket 46 15 7
  | 0 => entry 493 c370_123_60 c324_108_53
  | 1 => entry 6548 c417_123_60 c371_108_53
  | _ => entry 9820 c342_123_60 c296_108_53
private def pr46_15_7i : List AQInterval := [⟨0, 343, 2, 5987143, 6877092, 6888153800, 4654332781, 0⟩, ⟨1, 377, 2, 6877093, 8360677, 0, 0, 0⟩, ⟨2, 294, 1, 8360678, 8400000, 336059849775, 333773117076, 0⟩]
private theorem pr46_15_7ok : Graded 46 15 7 :=
  ⟨3, pr46_15_7, pr46_15_7i, by decide +kernel⟩

private def pr47_15_7 : Nat → Ticket 47 15 7
  | 0 => entry 499 c367_132_66 c320_117_59
  | _ => entry 4961 c408_132_66 c361_117_59
private def pr47_15_7i : List AQInterval := [⟨0, 343, 2, 6118214, 6967668, 97827560034, 93528346038, 0⟩, ⟨1, 373, 2, 6967669, 8400000, 0, 0, 0⟩]
private theorem pr47_15_7ok : Graded 47 15 7 :=
  ⟨2, pr47_15_7, pr47_15_7i, by decide +kernel⟩

private def pr48_15_7 : Nat → Ticket 48 15 7
  | 0 => entry 518 c395_123_60 c347_108_53
  | _ => entry 4196 c450_144_69 c402_129_62
private def pr48_15_7i : List AQInterval := [⟨0, 364, 2, 6249285, 7082735, 46058981761, 43235987397, 0⟩, ⟨1, 405, 2, 7082736, 8400000, 276142777334, 270372204195, 0⟩]
private theorem pr48_15_7ok : Graded 48 15 7 :=
  ⟨2, pr48_15_7, pr48_15_7i, by decide +kernel⟩

private def pr49_15_7 : Nat → Ticket 49 15 7
  | 0 => entry 512 c389_123_60 c340_108_53
  | _ => entry 4961 c417_123_60 c368_108_53
private def pr49_15_7i : List AQInterval := [⟨0, 362, 2, 6380356, 7307319, 4271791778, 2166232439, 0⟩, ⟨1, 384, 2, 7307320, 8400000, 0, 0, 0⟩]
private theorem pr49_15_7ok : Graded 49 15 7 :=
  ⟨2, pr49_15_7, pr49_15_7i, by decide +kernel⟩

private def pr50_15_7 : Nat → Ticket 50 15 7
  | 0 => entry 521 c389_132_66 c339_117_59
  | _ => entry 4585 c367_132_66 c317_117_59
private def pr50_15_7i : List AQInterval := [⟨0, 363, 2, 6511427, 7515099, 59145560901, 56166764827, 0⟩, ⟨1, 351, 2, 7515100, 8400000, 0, 0, 0⟩]
private theorem pr50_15_7ok : Graded 50 15 7 :=
  ⟨2, pr50_15_7, pr50_15_7i, by decide +kernel⟩

private def pr51_15_7 : Nat → Ticket 51 15 7
  | 0 => entry 514 c391_123_60 c340_108_53
  | _ => entry 3006 c450_144_69 c399_129_62
private def pr51_15_7i : List AQInterval := [⟨0, 366, 2, 6642498, 7461571, 0, 0, 0⟩, ⟨1, 413, 2, 7461572, 8400000, 241355765677, 233954680672, 0⟩]
private theorem pr51_15_7ok : Graded 51 15 7 :=
  ⟨2, pr51_15_7, pr51_15_7i, by decide +kernel⟩

private def pr52_15_7 : Nat → Ticket 52 15 7
  | 0 => entry 544 c400_144_69 c348_129_62
  | _ => entry 2874 c400_144_69 c348_129_62
private def pr52_15_7i : List AQInterval := [⟨0, 373, 2, 6773569, 7647747, 221452742184, 214698082789, 0⟩, ⟨1, 379, 2, 7647748, 8400000, 0, 0, 0⟩]
private theorem pr52_15_7ok : Graded 52 15 7 :=
  ⟨2, pr52_15_7, pr52_15_7i, by decide +kernel⟩

private def pr53_15_7 : Nat → Ticket 53 15 7
  | 0 => entry 523 c400_123_60 c347_108_53
  | _ => entry 4961 c417_123_60 c364_108_53
private def pr53_15_7i : List AQInterval := [⟨0, 376, 2, 6904640, 7665823, 0, 0, 0⟩, ⟨1, 387, 2, 7665824, 8400000, 0, 0, 0⟩]
private theorem pr53_15_7ok : Graded 53 15 7 :=
  ⟨2, pr53_15_7, pr53_15_7i, by decide +kernel⟩

private def pr54_15_7 : Nat → Ticket 54 15 7
  | 0 => entry 544 c400_144_69 c346_129_62
  | _ => entry 3793 c400_144_69 c346_129_62
private def pr54_15_7i : List AQInterval := [⟨0, 377, 2, 7035711, 8209411, 97824580292, 93984947797, 0⟩, ⟨1, 385, 2, 8209412, 8400000, 0, 0, 0⟩]
private theorem pr54_15_7ok : Graded 54 15 7 :=
  ⟨2, pr54_15_7, pr54_15_7i, by decide +kernel⟩

private def pr55_15_7 : Nat → Ticket 55 15 7
  | _ => entry 544 c400_144_69 c345_129_62
private def pr55_15_7i : List AQInterval := [⟨0, 379, 2, 7166782, 8400000, 55719925822, 52668682602, 0⟩]
private theorem pr55_15_7ok : Graded 55 15 7 :=
  ⟨1, pr55_15_7, pr55_15_7i, by decide +kernel⟩

private def pr56_15_7 : Nat → Ticket 56 15 7
  | _ => entry 544 c400_144_69 c344_129_62
private def pr56_15_7i : List AQInterval := [⟨0, 378, 2, 7297853, 8400000, 0, 0, 0⟩]
private theorem pr56_15_7ok : Graded 56 15 7 :=
  ⟨1, pr56_15_7, pr56_15_7i, by decide +kernel⟩

private def pr57_15_7 : Nat → Ticket 57 15 7
  | _ => entry 552 c420_132_66 c363_117_59
private def pr57_15_7i : List AQInterval := [⟨0, 396, 2, 7428924, 8400000, 5850516522, 3223911166, 0⟩]
private theorem pr57_15_7ok : Graded 57 15 7 :=
  ⟨1, pr57_15_7, pr57_15_7i, by decide +kernel⟩

private def pr58_15_7 : Nat → Ticket 58 15 7
  | _ => entry 529 c397_132_66 c339_117_59
private def pr58_15_7i : List AQInterval := [⟨0, 381, 2, 7559995, 8400000, 0, 0, 0⟩]
private theorem pr58_15_7ok : Graded 58 15 7 :=
  ⟨1, pr58_15_7, pr58_15_7i, by decide +kernel⟩

private def pr59_15_7 : Nat → Ticket 59 15 7
  | _ => entry 594 c450_144_69 c391_129_62
private def pr59_15_7i : List AQInterval := [⟨0, 417, 2, 7691066, 8400000, 227047543641, 217489799074, 0⟩]
private theorem pr59_15_7ok : Graded 59 15 7 :=
  ⟨1, pr59_15_7, pr59_15_7i, by decide +kernel⟩

private def pr60_15_7 : Nat → Ticket 60 15 7
  | _ => entry 521 c389_132_66 c329_117_59
private def pr60_15_7i : List AQInterval := [⟨0, 378, 2, 7822137, 8400000, 0, 0, 0⟩]
private theorem pr60_15_7ok : Graded 60 15 7 :=
  ⟨1, pr60_15_7, pr60_15_7i, by decide +kernel⟩

theorem group_15_7 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 15 7) : Graded d 15 7 := by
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
  | 8 => exact pr8_15_7ok
  | 9 => exact pr9_15_7ok
  | 10 => exact pr10_15_7ok
  | 11 => exact pr11_15_7ok
  | 12 => exact pr12_15_7ok
  | 13 => exact pr13_15_7ok
  | 14 => exact pr14_15_7ok
  | 15 => exact pr15_15_7ok
  | 16 => exact pr16_15_7ok
  | 17 => exact pr17_15_7ok
  | 18 => exact pr18_15_7ok
  | 19 => exact pr19_15_7ok
  | 20 => exact pr20_15_7ok
  | 21 => exact pr21_15_7ok
  | 22 => exact pr22_15_7ok
  | 23 => exact pr23_15_7ok
  | 24 => exact pr24_15_7ok
  | 25 => exact pr25_15_7ok
  | 26 => exact pr26_15_7ok
  | 27 => exact pr27_15_7ok
  | 28 => exact pr28_15_7ok
  | 29 => exact pr29_15_7ok
  | 30 => exact pr30_15_7ok
  | 31 => exact pr31_15_7ok
  | 32 => exact pr32_15_7ok
  | 33 => exact pr33_15_7ok
  | 34 => exact pr34_15_7ok
  | 35 => exact pr35_15_7ok
  | 36 => exact pr36_15_7ok
  | 37 => exact pr37_15_7ok
  | 38 => exact pr38_15_7ok
  | 39 => exact pr39_15_7ok
  | 40 => exact pr40_15_7ok
  | 41 => exact pr41_15_7ok
  | 42 => exact pr42_15_7ok
  | 43 => exact pr43_15_7ok
  | 44 => exact pr44_15_7ok
  | 45 => exact pr45_15_7ok
  | 46 => exact pr46_15_7ok
  | 47 => exact pr47_15_7ok
  | 48 => exact pr48_15_7ok
  | 49 => exact pr49_15_7ok
  | 50 => exact pr50_15_7ok
  | 51 => exact pr51_15_7ok
  | 52 => exact pr52_15_7ok
  | 53 => exact pr53_15_7ok
  | 54 => exact pr54_15_7ok
  | 55 => exact pr55_15_7ok
  | 56 => exact pr56_15_7ok
  | 57 => exact pr57_15_7ok
  | 58 => exact pr58_15_7ok
  | 59 => exact pr59_15_7ok
  | 60 => exact pr60_15_7ok
  | _ + 61 => omega

end
end Koala7049
