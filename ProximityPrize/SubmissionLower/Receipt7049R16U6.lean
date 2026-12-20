import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr10_16_6 : Nat → Ticket 10 16 6
  | 0 => entry 573 c450_123_60 c440_107_54
  | 1 => entry 5270 c450_123_60 c440_107_54
  | 2 => entry 9181 c450_123_60 c440_107_54
  | _ => entry 12962 c342_123_60 c332_107_54
private def pr10_16_6i : List AQInterval := [⟨0, 357, 3, 1265077, 2302843, 0, 0, 0⟩, ⟨1, 366, 3, 2302844, 3237819, 0, 0, 0⟩, ⟨2, 362, 2, 3237820, 6222072, 367115207641, 363885239856, 0⟩, ⟨3, 251, 0, 6222073, 8400000, 0, 0, 0⟩]
private theorem pr10_16_6ok : Graded 10 16 6 :=
  ⟨4, pr10_16_6, pr10_16_6i, by decide +kernel⟩

private def pr11_16_6 : Nat → Ticket 11 16 6
  | 0 => entry 573 c450_123_60 c439_107_54
  | 1 => entry 5270 c450_123_60 c439_107_54
  | 2 => entry 8977 c437_123_60 c426_107_54
  | _ => entry 12962 c342_123_60 c331_107_54
private def pr11_16_6i : List AQInterval := [⟨0, 359, 3, 1396148, 2399937, 0, 0, 0⟩, ⟨1, 367, 3, 2399938, 3256172, 0, 0, 0⟩, ⟨2, 352, 2, 3256173, 5997598, 357795476868, 354464420703, 0⟩, ⟨3, 251, 0, 5997599, 8400000, 0, 0, 0⟩]
private theorem pr11_16_6ok : Graded 11 16 6 :=
  ⟨4, pr11_16_6, pr11_16_6i, by decide +kernel⟩

private def pr12_16_6 : Nat → Ticket 12 16 6
  | 0 => entry 573 c450_123_60 c438_107_54
  | 1 => entry 5270 c450_123_60 c438_107_54
  | 2 => entry 8643 c417_123_60 c405_107_54
  | _ => entry 12962 c342_123_60 c330_107_54
private def pr12_16_6i : List AQInterval := [⟨0, 361, 3, 1527219, 2492828, 0, 0, 0⟩, ⟨1, 368, 3, 2492829, 3272461, 0, 0, 0⟩, ⟨2, 337, 2, 3272462, 5719102, 339842120157, 335836587794, 0⟩, ⟨3, 251, 0, 5719103, 8400000, 0, 0, 0⟩]
private theorem pr12_16_6ok : Graded 12 16 6 :=
  ⟨4, pr12_16_6, pr12_16_6i, by decide +kernel⟩

private def pr13_16_6 : Nat → Ticket 13 16 6
  | 0 => entry 573 c450_123_60 c437_107_54
  | 1 => entry 5270 c450_123_60 c437_107_54
  | 2 => entry 6956 c450_123_60 c437_107_54
  | 3 => entry 10280 c363_123_60 c350_107_54
  | _ => entry 17109 c342_123_60 c329_107_54
private def pr13_16_6i : List AQInterval := [⟨0, 363, 3, 1658290, 2581518, 0, 0, 0⟩, ⟨1, 370, 3, 2581519, 3322723, 0, 0, 0⟩, ⟨2, 383, 3, 3322724, 3814266, 0, 0, 0⟩, ⟨3, 304, 2, 3814267, 6970253, 60141089261, 58264227934, 0⟩, ⟨4, 251, 0, 6970254, 8400000, 0, 0, 0⟩]
private theorem pr13_16_6ok : Graded 13 16 6 :=
  ⟨5, pr13_16_6, pr13_16_6i, by decide +kernel⟩

private def pr14_16_6 : Nat → Ticket 14 16 6
  | 0 => entry 573 c450_123_60 c436_107_54
  | 1 => entry 5270 c450_123_60 c436_107_54
  | 2 => entry 6956 c450_123_60 c436_107_54
  | 3 => entry 9181 c450_123_60 c436_107_54
  | _ => entry 12962 c342_123_60 c328_107_54
private def pr14_16_6i : List AQInterval := [⟨0, 365, 3, 1789361, 2666006, 0, 0, 0⟩, ⟨1, 371, 3, 2666007, 3332249, 0, 0, 0⟩, ⟨2, 383, 3, 3332250, 3752127, 0, 0, 0⟩, ⟨3, 368, 2, 3752128, 6636767, 314968240921, 311599006742, 0⟩, ⟨4, 251, 0, 6636768, 8400000, 0, 0, 0⟩]
private theorem pr14_16_6ok : Graded 14 16 6 :=
  ⟨5, pr14_16_6, pr14_16_6i, by decide +kernel⟩

private def pr15_16_6 : Nat → Ticket 15 16 6
  | 0 => entry 573 c450_123_60 c435_107_54
  | 1 => entry 5270 c450_123_60 c435_107_54
  | 2 => entry 6956 c450_123_60 c435_107_54
  | 3 => entry 8643 c417_123_60 c402_107_54
  | _ => entry 12962 c342_123_60 c327_107_54
private def pr15_16_6i : List AQInterval := [⟨0, 368, 3, 1920432, 2785126, 0, 0, 0⟩, ⟨1, 373, 3, 2785127, 3369941, 0, 0, 0⟩, ⟨2, 382, 3, 3369942, 3682566, 0, 0, 0⟩, ⟨3, 342, 2, 3682567, 6250273, 256730012189, 253268810113, 0⟩, ⟨4, 251, 0, 6250274, 8400000, 0, 0, 0⟩]
private theorem pr15_16_6ok : Graded 15 16 6 :=
  ⟨5, pr15_16_6, pr15_16_6i, by decide +kernel⟩

private def pr16_16_6 : Nat → Ticket 16 16 6
  | 0 => entry 573 c450_123_60 c434_107_54
  | 1 => entry 5270 c450_123_60 c434_107_54
  | 2 => entry 6956 c450_123_60 c434_107_54
  | 3 => entry 8054 c380_123_60 c364_107_54
  | _ => entry 9820 c342_123_60 c326_107_54
private def pr16_16_6i : List AQInterval := [⟨0, 370, 3, 2051503, 2858618, 0, 0, 0⟩, ⟨1, 374, 3, 2858619, 3369335, 0, 0, 0⟩, ⟨2, 382, 3, 3369336, 3594678, 0, 0, 0⟩, ⟨3, 314, 2, 3594679, 5681719, 256444827837, 251646575125, 0⟩, ⟨4, 251, 0, 5681720, 8400000, 0, 0, 0⟩]
private theorem pr16_16_6ok : Graded 16 16 6 :=
  ⟨5, pr16_16_6, pr16_16_6i, by decide +kernel⟩

private def pr17_16_6 : Nat → Ticket 17 16 6
  | 0 => entry 573 c450_123_60 c433_107_54
  | 1 => entry 5153 c437_123_60 c420_107_54
  | 2 => entry 5270 c450_123_60 c433_107_54
  | 3 => entry 11061 c400_123_60 c383_107_54
  | _ => entry 9820 c342_123_60 c325_107_54
private def pr17_16_6i : List AQInterval := [⟨0, 372, 3, 2182574, 2927453, 0, 0, 0⟩, ⟨1, 365, 3, 2927454, 3298752, 0, 0, 0⟩, ⟨2, 381, 3, 3298753, 3443999, 0, 0, 0⟩, ⟨3, 319, 2, 3444000, 5525120, 292235244940, 286523889725, 0⟩, ⟨4, 251, 0, 5525121, 8400000, 955422812434, 955090245617, 0⟩]
private theorem pr17_16_6ok : Graded 17 16 6 :=
  ⟨5, pr17_16_6, pr17_16_6i, by decide +kernel⟩

private def pr18_16_6 : Nat → Ticket 18 16 6
  | 0 => entry 573 c450_123_60 c432_107_54
  | 1 => entry 3993 c450_123_60 c432_107_54
  | 2 => entry 5270 c450_123_60 c432_107_54
  | 3 => entry 9181 c450_123_60 c432_107_54
  | 4 => entry 11061 c400_123_60 c382_107_54
  | _ => entry 12962 c342_123_60 c324_107_54
private def pr18_16_6i : List AQInterval := [⟨0, 374, 3, 2313645, 2990633, 0, 0, 0⟩, ⟨1, 377, 3, 2990634, 3293264, 0, 0, 0⟩, ⟨2, 381, 3, 3293265, 3372764, 0, 0, 0⟩, ⟨3, 375, 3, 3372765, 3504857, 0, 0, 0⟩, ⟨4, 319, 2, 3504858, 5448435, 296413279164, 289861358817, 0⟩, ⟨5, 247, 0, 5448436, 8400000, 1111355628429, 1110997614475, 0⟩]
private theorem pr18_16_6ok : Graded 18 16 6 :=
  ⟨6, pr18_16_6, pr18_16_6i, by decide +kernel⟩

private def pr19_16_6 : Nat → Ticket 19 16 6
  | 0 => entry 594 c450_144_69 c431_128_63
  | 1 => entry 4139 c450_144_69 c431_128_63
  | 2 => entry 7211 c450_144_69 c431_128_63
  | _ => entry 11511 c400_144_69 c381_128_63
private def pr19_16_6i : List AQInterval := [⟨0, 376, 3, 2444716, 3053111, 270065196442, 261799627291, 0⟩, ⟨1, 378, 3, 3053112, 3858880, 0, 0, 0⟩, ⟨2, 390, 3, 3858881, 5024814, 0, 0, 0⟩, ⟨3, 345, 2, 5024815, 8400000, 161032045001, 158364663442, 0⟩]
private theorem pr19_16_6ok : Graded 19 16 6 :=
  ⟨4, pr19_16_6, pr19_16_6i, by decide +kernel⟩

private def pr20_16_6 : Nat → Ticket 20 16 6
  | 0 => entry 594 c450_144_69 c430_128_63
  | 1 => entry 5463 c450_144_69 c430_128_63
  | 2 => entry 7211 c450_144_69 c430_128_63
  | _ => entry 8721 c400_144_69 c380_128_63
private def pr20_16_6i : List AQInterval := [⟨0, 379, 3, 2575787, 3280337, 207703940643, 200354893083, 0⟩, ⟨1, 380, 3, 3280338, 4180082, 0, 0, 0⟩, ⟨2, 397, 3, 4180083, 5331370, 0, 0, 0⟩, ⟨3, 353, 2, 5331371, 8400000, 182942235303, 180178283715, 0⟩]
private theorem pr20_16_6ok : Graded 20 16 6 :=
  ⟨4, pr20_16_6, pr20_16_6i, by decide +kernel⟩

private def pr21_16_6 : Nat → Ticket 21 16 6
  | 0 => entry 594 c450_144_69 c429_128_63
  | 1 => entry 5415 c445_144_69 c424_128_63
  | 2 => entry 7211 c450_144_69 c429_128_63
  | _ => entry 8721 c400_144_69 c379_128_63
private def pr21_16_6i : List AQInterval := [⟨0, 381, 3, 2706858, 3430126, 152130075649, 145041942545, 0⟩, ⟨1, 379, 3, 3430127, 4280538, 0, 0, 0⟩, ⟨2, 398, 3, 4280539, 5345956, 0, 0, 0⟩, ⟨3, 353, 2, 5345957, 8400000, 207436925969, 204327426539, 0⟩]
private theorem pr21_16_6ok : Graded 21 16 6 :=
  ⟨4, pr21_16_6, pr21_16_6i, by decide +kernel⟩

private def pr22_16_6 : Nat → Ticket 22 16 6
  | 0 => entry 594 c450_144_69 c428_128_63
  | 1 => entry 5463 c450_144_69 c428_128_63
  | 2 => entry 7211 c450_144_69 c428_128_63
  | _ => entry 8721 c400_144_69 c378_128_63
private def pr22_16_6i : List AQInterval := [⟨0, 383, 3, 2837929, 3566956, 102831145305, 96968367735, 0⟩, ⟨1, 385, 3, 3566957, 4422488, 0, 0, 0⟩, ⟨2, 401, 3, 4422489, 5443238, 0, 0, 0⟩, ⟨3, 354, 2, 5443239, 8400000, 185263445429, 182198103039, 0⟩]
private theorem pr22_16_6ok : Graded 22 16 6 :=
  ⟨4, pr22_16_6, pr22_16_6i, by decide +kernel⟩

private def pr23_16_6 : Nat → Ticket 23 16 6
  | 0 => entry 594 c450_144_69 c427_128_63
  | 1 => entry 5463 c450_144_69 c427_128_63
  | 2 => entry 7211 c450_144_69 c427_128_63
  | _ => entry 8721 c400_144_69 c377_128_63
private def pr23_16_6i : List AQInterval := [⟨0, 385, 3, 2969000, 3694748, 60559900112, 52845454631, 0⟩, ⟨1, 387, 3, 3694749, 4505673, 0, 0, 0⟩, ⟨2, 402, 3, 4505674, 5450356, 0, 0, 0⟩, ⟨3, 353, 2, 5450357, 8400000, 172832187559, 169641996339, 0⟩]
private theorem pr23_16_6ok : Graded 23 16 6 :=
  ⟨4, pr23_16_6, pr23_16_6i, by decide +kernel⟩

private def pr24_16_6 : Nat → Ticket 24 16 6
  | 0 => entry 594 c450_144_69 c426_128_63
  | 1 => entry 5463 c450_144_69 c426_128_63
  | 2 => entry 7211 c450_144_69 c426_128_63
  | _ => entry 8721 c400_144_69 c376_128_63
private def pr24_16_6i : List AQInterval := [⟨0, 387, 3, 3100071, 3817200, 18297228654, 13183290146, 0⟩, ⟨1, 389, 3, 3817201, 4584411, 0, 0, 0⟩, ⟨2, 403, 3, 4584412, 5454239, 0, 0, 0⟩, ⟨3, 353, 2, 5454240, 8400000, 199167752745, 195493119018, 0⟩]
private theorem pr24_16_6ok : Graded 24 16 6 :=
  ⟨4, pr24_16_6, pr24_16_6i, by decide +kernel⟩

private def pr25_16_6 : Nat → Ticket 25 16 6
  | 0 => entry 594 c450_144_69 c425_128_63
  | 1 => entry 4509 c450_144_69 c425_128_63
  | 2 => entry 8776 c391_123_60 c366_107_54
  | _ => entry 10144 c450_144_69 c425_128_63
private def pr25_16_6i : List AQInterval := [⟨0, 390, 3, 3231142, 3992823, 0, 0, 0⟩, ⟨1, 394, 3, 3992824, 4694678, 0, 0, 0⟩, ⟨2, 334, 2, 4694679, 7265822, 23972823975, 21994065498, 0⟩, ⟨3, 331, 0, 7265823, 8400000, 0, 0, 0⟩]
private theorem pr25_16_6ok : Graded 25 16 6 :=
  ⟨4, pr25_16_6, pr25_16_6i, by decide +kernel⟩

private def pr26_16_6 : Nat → Ticket 26 16 6
  | 0 => entry 594 c450_144_69 c424_128_63
  | 1 => entry 4509 c450_144_69 c424_128_63
  | 2 => entry 8776 c391_123_60 c365_107_54
  | _ => entry 10144 c450_144_69 c424_128_63
private def pr26_16_6i : List AQInterval := [⟨0, 392, 3, 3362213, 4101703, 0, 0, 0⟩, ⟨1, 396, 3, 4101704, 4763398, 0, 0, 0⟩, ⟨2, 335, 2, 4763399, 7316091, 21916908242, 19837348480, 0⟩, ⟨3, 331, 0, 7316092, 8400000, 306059648343, 305564107943, 0⟩]
private theorem pr26_16_6ok : Graded 26 16 6 :=
  ⟨4, pr26_16_6, pr26_16_6i, by decide +kernel⟩

private def pr27_16_6 : Nat → Ticket 27 16 6
  | 0 => entry 594 c450_144_69 c423_128_63
  | 1 => entry 4509 c450_144_69 c423_128_63
  | 2 => entry 8776 c391_123_60 c364_107_54
  | _ => entry 10144 c450_144_69 c423_128_63
private def pr27_16_6i : List AQInterval := [⟨0, 394, 3, 3493284, 4204491, 0, 0, 0⟩, ⟨1, 398, 3, 4204492, 4826478, 0, 0, 0⟩, ⟨2, 335, 2, 4826479, 7304231, 10501729258, 8425470568, 0⟩, ⟨3, 331, 0, 7304232, 8400000, 1854558964127, 1853728005380, 0⟩]
private theorem pr27_16_6ok : Graded 27 16 6 :=
  ⟨4, pr27_16_6, pr27_16_6i, by decide +kernel⟩

private def pr28_16_6 : Nat → Ticket 28 16 6
  | 0 => entry 594 c450_144_69 c422_128_63
  | 1 => entry 4509 c450_144_69 c422_128_63
  | 2 => entry 6088 c412_123_60 c384_107_54
  | _ => entry 15216 c450_144_69 c422_128_63
private def pr28_16_6i : List AQInterval := [⟨0, 396, 3, 3624355, 4300930, 0, 0, 0⟩, ⟨1, 399, 3, 4300931, 4839684, 0, 0, 0⟩, ⟨2, 354, 2, 4839685, 6809598, 118694571194, 115807898150, 0⟩, ⟨3, 364, 1, 6809599, 8400000, 1214211011240, 1211016228257, 0⟩]
private theorem pr28_16_6ok : Graded 28 16 6 :=
  ⟨4, pr28_16_6, pr28_16_6i, by decide +kernel⟩

private def pr29_16_6 : Nat → Ticket 29 16 6
  | 0 => entry 594 c450_144_69 c421_128_63
  | 1 => entry 4509 c450_144_69 c421_128_63
  | 2 => entry 6088 c412_123_60 c383_107_54
  | _ => entry 10144 c450_144_69 c421_128_63
private def pr29_16_6i : List AQInterval := [⟨0, 398, 3, 3755426, 4391655, 0, 0, 0⟩, ⟨1, 400, 3, 4391656, 4848360, 0, 0, 0⟩, ⟨2, 353, 2, 4848361, 6708685, 113123668641, 110244839325, 0⟩, ⟨3, 405, 2, 6708686, 8400000, 19586584590, 16396683947, 0⟩]
private theorem pr29_16_6ok : Graded 29 16 6 :=
  ⟨4, pr29_16_6, pr29_16_6i, by decide +kernel⟩

private def pr30_16_6 : Nat → Ticket 30 16 6
  | 0 => entry 594 c450_144_69 c420_128_63
  | 1 => entry 4509 c450_144_69 c420_128_63
  | 2 => entry 6088 c412_123_60 c382_107_54
  | _ => entry 10144 c450_144_69 c420_128_63
private def pr30_16_6i : List AQInterval := [⟨0, 401, 3, 3886497, 4516535, 0, 0, 0⟩, ⟨1, 403, 3, 4516536, 4923089, 0, 0, 0⟩, ⟨2, 354, 2, 4923090, 6774673, 106411497081, 103441813354, 0⟩, ⟨3, 406, 2, 6774674, 8400000, 25769383052, 22586441517, 0⟩]
private theorem pr30_16_6ok : Graded 30 16 6 :=
  ⟨4, pr30_16_6, pr30_16_6i, by decide +kernel⟩

private def pr31_16_6 : Nat → Ticket 31 16 6
  | 0 => entry 594 c450_144_69 c419_128_63
  | 1 => entry 4509 c450_144_69 c419_128_63
  | 2 => entry 6088 c412_123_60 c381_107_54
  | _ => entry 6763 c450_144_69 c419_128_63
private def pr31_16_6i : List AQInterval := [⟨0, 403, 3, 4017568, 4589480, 0, 0, 0⟩, ⟨1, 403, 3, 4589481, 4877243, 0, 0, 0⟩, ⟨2, 352, 2, 4877244, 6535290, 118569677635, 115677009864, 0⟩, ⟨3, 404, 2, 6535291, 8400000, 172365835713, 168359994599, 0⟩]
private theorem pr31_16_6ok : Graded 31 16 6 :=
  ⟨4, pr31_16_6, pr31_16_6i, by decide +kernel⟩

private def pr32_16_6 : Nat → Ticket 32 16 6
  | 0 => entry 492 c380_112_54 c348_96_48
  | 1 => entry 6197 c398_112_54 c366_96_48
  | _ => entry 8931 c311_112_54 c279_96_48
private def pr32_16_6i : List AQInterval := [⟨0, 330, 2, 4148639, 5092058, 59675084060, 57386510462, 0⟩, ⟨1, 344, 2, 5092059, 6516076, 0, 0, 0⟩, ⟨2, 259, 1, 6516077, 8400000, 257481612168, 256145399520, 0⟩]
private theorem pr32_16_6ok : Graded 32 16 6 :=
  ⟨3, pr32_16_6, pr32_16_6i, by decide +kernel⟩

private def pr33_16_6 : Nat → Ticket 33 16 6
  | 0 => entry 594 c450_144_69 c417_128_63
  | 1 => entry 3006 c450_144_69 c417_128_63
  | 2 => entry 5851 c391_123_60 c358_107_54
  | _ => entry 6763 c450_144_69 c417_128_63
private def pr33_16_6i : List AQInterval := [⟨0, 407, 3, 4279710, 4711504, 0, 0, 0⟩, ⟨1, 407, 3, 4711505, 4801482, 0, 0, 0⟩, ⟨2, 335, 2, 4801483, 6078730, 126976414975, 123477546358, 0⟩, ⟨3, 395, 2, 6078731, 8400000, 316995058067, 311092032169, 0⟩]
private theorem pr33_16_6ok : Graded 33 16 6 :=
  ⟨4, pr33_16_6, pr33_16_6i, by decide +kernel⟩

private def pr34_16_6 : Nat → Ticket 34 16 6
  | 0 => entry 492 c380_112_54 c346_96_48
  | 1 => entry 6197 c398_112_54 c364_96_48
  | 2 => entry 10797 c398_112_54 c364_96_48
  | _ => entry 11788 c311_112_54 c277_96_48
private def pr34_16_6i : List AQInterval := [⟨0, 333, 2, 4410781, 5361446, 25661317608, 23634973682, 0⟩, ⟨1, 347, 2, 5361447, 6645630, 0, 0, 0⟩, ⟨2, 361, 2, 6645631, 8261343, 0, 0, 0⟩, ⟨3, 228, 0, 8261344, 8400000, 573681445473, 573491918058, 0⟩]
private theorem pr34_16_6ok : Graded 34 16 6 :=
  ⟨4, pr34_16_6, pr34_16_6i, by decide +kernel⟩

private def pr35_16_6 : Nat → Ticket 35 16 6
  | 0 => entry 492 c380_112_54 c345_96_48
  | 1 => entry 4994 c431_112_54 c396_96_48
  | 2 => entry 8701 c431_112_54 c396_96_48
  | _ => entry 11788 c311_112_54 c276_96_48
private def pr35_16_6i : List AQInterval := [⟨0, 334, 2, 4541852, 5455415, 7966692461, 6117942633, 0⟩, ⟨1, 374, 2, 5455416, 6670037, 0, 0, 0⟩, ⟨2, 388, 2, 6670038, 8205418, 0, 0, 0⟩, ⟨3, 228, 0, 8205419, 8400000, 738507420191, 738261458698, 0⟩]
private theorem pr35_16_6ok : Graded 35 16 6 :=
  ⟨4, pr35_16_6, pr35_16_6i, by decide +kernel⟩

private def pr36_16_6 : Nat → Ticket 36 16 6
  | 0 => entry 492 c380_112_54 c344_96_48
  | 1 => entry 4994 c431_112_54 c395_96_48
  | 2 => entry 8701 c431_112_54 c395_96_48
  | _ => entry 11788 c311_112_54 c275_96_48
private def pr36_16_6i : List AQInterval := [⟨0, 336, 2, 4672923, 5596403, 0, 0, 0⟩, ⟨1, 375, 2, 5596404, 6698380, 0, 0, 0⟩, ⟨2, 388, 2, 6698381, 8149074, 0, 0, 0⟩, ⟨3, 224, 0, 8149075, 8400000, 719827634566, 719609519293, 0⟩]
private theorem pr36_16_6ok : Graded 36 16 6 :=
  ⟨4, pr36_16_6, pr36_16_6i, by decide +kernel⟩

private def pr37_16_6 : Nat → Ticket 37 16 6
  | 0 => entry 510 c398_112_54 c361_96_48
  | 1 => entry 4994 c431_112_54 c394_96_48
  | 2 => entry 8701 c431_112_54 c394_96_48
  | _ => entry 8931 c311_112_54 c274_96_48
private def pr37_16_6i : List AQInterval := [⟨0, 350, 2, 4803994, 5659188, 12565457695, 10612262743, 0⟩, ⟨1, 376, 2, 5659189, 6722910, 0, 0, 0⟩, ⟨2, 387, 2, 6722911, 8045080, 0, 0, 0⟩, ⟨3, 272, 1, 8045081, 8400000, 26924485517, 26284061346, 0⟩]
private theorem pr37_16_6ok : Graded 37 16 6 :=
  ⟨4, pr37_16_6, pr37_16_6i, by decide +kernel⟩

private def pr38_16_6 : Nat → Ticket 38 16 6
  | 0 => entry 510 c398_112_54 c360_96_48
  | 1 => entry 4994 c431_112_54 c393_96_48
  | 2 => entry 8701 c431_112_54 c393_96_48
  | _ => entry 8931 c311_112_54 c273_96_48
private def pr38_16_6i : List AQInterval := [⟨0, 352, 2, 4935065, 5794013, 2881382729, 1109148093, 0⟩, ⟨1, 377, 2, 5794014, 6742667, 0, 0, 0⟩, ⟨2, 387, 2, 6742668, 7980195, 0, 0, 0⟩, ⟨3, 272, 1, 7980196, 8400000, 70307231671, 69652175707, 0⟩]
private theorem pr38_16_6ok : Graded 38 16 6 :=
  ⟨4, pr38_16_6, pr38_16_6i, by decide +kernel⟩

private def pr39_16_6 : Nat → Ticket 39 16 6
  | 0 => entry 514 c391_123_60 c352_107_54
  | 1 => entry 5851 c391_123_60 c352_107_54
  | _ => entry 6763 c450_144_69 c411_128_63
private def pr39_16_6i : List AQInterval := [⟨0, 347, 2, 5066136, 5703812, 149608283987, 141659823260, 0⟩, ⟨1, 345, 2, 5703813, 7035711, 0, 0, 0⟩, ⟨2, 409, 2, 7035712, 8400000, 89030464941, 85429343495, 0⟩]
private theorem pr39_16_6ok : Graded 39 16 6 :=
  ⟨3, pr39_16_6, pr39_16_6i, by decide +kernel⟩

private def pr40_16_6 : Nat → Ticket 40 16 6
  | 0 => entry 512 c389_123_60 c349_107_54
  | 1 => entry 5153 c437_123_60 c397_107_54
  | _ => entry 10057 c353_123_60 c313_107_54
private def pr40_16_6i : List AQInterval := [⟨0, 349, 2, 5197207, 6029677, 118376835642, 114791004714, 0⟩, ⟨1, 384, 2, 6029678, 7490834, 12292164823, 9992941443, 0⟩, ⟨2, 338, 2, 7490835, 8400000, 0, 0, 0⟩]
private theorem pr40_16_6ok : Graded 40 16 6 :=
  ⟨3, pr40_16_6, pr40_16_6i, by decide +kernel⟩

private def pr41_16_6 : Nat → Ticket 41 16 6
  | 0 => entry 512 c389_123_60 c348_107_54
  | 1 => entry 5153 c437_123_60 c396_107_54
  | _ => entry 10057 c353_123_60 c312_107_54
private def pr41_16_6i : List AQInterval := [⟨0, 350, 2, 5328278, 6202006, 81446525674, 78418744250, 0⟩, ⟨1, 386, 2, 6202007, 7639478, 0, 0, 0⟩, ⟨2, 340, 2, 7639479, 8400000, 0, 0, 0⟩]
private theorem pr41_16_6ok : Graded 41 16 6 :=
  ⟨3, pr41_16_6, pr41_16_6i, by decide +kernel⟩

private def pr42_16_6 : Nat → Ticket 42 16 6
  | 0 => entry 512 c389_123_60 c347_107_54
  | 1 => entry 5270 c450_123_60 c408_107_54
  | _ => entry 9820 c342_123_60 c300_107_54
private def pr42_16_6i : List AQInterval := [⟨0, 352, 2, 5459349, 6390527, 58160571385, 55498354487, 0⟩, ⟨1, 398, 2, 6390528, 7838068, 10467372171, 7873869480, 0⟩, ⟨2, 289, 1, 7838069, 8400000, 336916664245, 334637335993, 0⟩]
private theorem pr42_16_6ok : Graded 42 16 6 :=
  ⟨3, pr42_16_6, pr42_16_6i, by decide +kernel⟩

private def pr43_16_6 : Nat → Ticket 43 16 6
  | 0 => entry 512 c389_123_60 c346_107_54
  | 1 => entry 5270 c450_123_60 c407_107_54
  | _ => entry 10280 c363_123_60 c320_107_54
private def pr43_16_6i : List AQInterval := [⟨0, 353, 2, 5590420, 6520326, 29368185367, 27007033862, 0⟩, ⟨1, 399, 2, 6520327, 7894472, 0, 0, 0⟩, ⟨2, 350, 2, 7894473, 8400000, 0, 0, 0⟩]
private theorem pr43_16_6ok : Graded 43 16 6 :=
  ⟨3, pr43_16_6, pr43_16_6i, by decide +kernel⟩

private def pr44_16_6 : Nat → Ticket 44 16 6
  | 0 => entry 514 c391_123_60 c347_107_54
  | _ => entry 6763 c450_144_69 c406_128_63
private def pr44_16_6i : List AQInterval := [⟨0, 355, 2, 5721491, 6606012, 5836039949, 3499415779, 0⟩, ⟨1, 399, 2, 6606013, 8400000, 273111652597, 266501574988, 0⟩]
private theorem pr44_16_6ok : Graded 44 16 6 :=
  ⟨2, pr44_16_6, pr44_16_6i, by decide +kernel⟩

private def pr45_16_6 : Nat → Ticket 45 16 6
  | 0 => entry 523 c400_123_60 c355_107_54
  | 1 => entry 5270 c450_123_60 c405_107_54
  | _ => entry 8054 c380_123_60 c335_107_54
private def pr45_16_6i : List AQInterval := [⟨0, 364, 2, 5852562, 6781685, 16379507667, 14202893973, 0⟩, ⟨1, 402, 2, 6781686, 8040391, 0, 0, 0⟩, ⟨2, 365, 2, 8040392, 8400000, 0, 0, 0⟩]
private theorem pr45_16_6ok : Graded 45 16 6 :=
  ⟨3, pr45_16_6, pr45_16_6i, by decide +kernel⟩

private def pr46_16_6 : Nat → Ticket 46 16 6
  | 0 => entry 523 c400_123_60 c354_107_54
  | 1 => entry 5270 c450_123_60 c404_107_54
  | _ => entry 8202 c389_123_60 c343_107_54
private def pr46_16_6i : List AQInterval := [⟨0, 365, 2, 5983633, 6872073, 0, 0, 0⟩, ⟨1, 403, 2, 6872074, 8070879, 0, 0, 0⟩, ⟨2, 372, 2, 8070880, 8400000, 0, 0, 0⟩]
private theorem pr46_16_6ok : Graded 46 16 6 :=
  ⟨3, pr46_16_6, pr46_16_6i, by decide +kernel⟩

private def pr47_16_6 : Nat → Ticket 47 16 6
  | 0 => entry 535 c412_123_60 c365_107_54
  | _ => entry 4509 c450_144_69 c403_128_63
private def pr47_16_6i : List AQInterval := [⟨0, 376, 2, 6114704, 6997693, 19782295272, 17287075217, 0⟩, ⟨1, 406, 2, 6997694, 8400000, 178614596926, 173579316610, 0⟩]
private theorem pr47_16_6ok : Graded 47 16 6 :=
  ⟨2, pr47_16_6, pr47_16_6i, by decide +kernel⟩

private def pr48_16_6 : Nat → Ticket 48 16 6
  | 0 => entry 518 c395_123_60 c347_107_54
  | _ => entry 4074 c427_144_69 c379_128_63
private def pr48_16_6i : List AQInterval := [⟨0, 364, 2, 6245775, 7000744, 0, 0, 0⟩, ⟨1, 387, 2, 7000745, 8400000, 16786029584, 13834437970, 0⟩]
private theorem pr48_16_6ok : Graded 48 16 6 :=
  ⟨2, pr48_16_6, pr48_16_6i, by decide +kernel⟩

private def pr49_16_6 : Nat → Ticket 49 16 6
  | 0 => entry 535 c412_123_60 c363_107_54
  | _ => entry 3006 c450_144_69 c401_128_63
private def pr49_16_6i : List AQInterval := [⟨0, 379, 2, 6376846, 7194602, 0, 0, 0⟩, ⟨1, 410, 2, 7194603, 8400000, 164916337628, 160119047572, 0⟩]
private theorem pr49_16_6ok : Graded 49 16 6 :=
  ⟨2, pr49_16_6, pr49_16_6i, by decide +kernel⟩

private def pr50_16_6 : Nat → Ticket 50 16 6
  | 0 => entry 518 c395_123_60 c345_107_54
  | _ => entry 3515 c427_144_69 c377_128_63
private def pr50_16_6i : List AQInterval := [⟨0, 367, 2, 6507917, 7134640, 0, 0, 0⟩, ⟨1, 389, 2, 7134641, 8400000, 285349723, 0, 0⟩]
private theorem pr50_16_6ok : Graded 50 16 6 :=
  ⟨2, pr50_16_6, pr50_16_6i, by decide +kernel⟩

private def pr51_16_6 : Nat → Ticket 51 16 6
  | 0 => entry 518 c395_123_60 c344_107_54
  | _ => entry 3667 c427_144_69 c376_128_63
private def pr51_16_6i : List AQInterval := [⟨0, 369, 2, 6638988, 7198086, 0, 0, 0⟩, ⟨1, 389, 2, 7198087, 8400000, 0, 0, 0⟩]
private theorem pr51_16_6ok : Graded 51 16 6 :=
  ⟨2, pr51_16_6, pr51_16_6i, by decide +kernel⟩

private def pr52_16_6 : Nat → Ticket 52 16 6
  | 0 => entry 518 c395_123_60 c343_107_54
  | _ => entry 4139 c450_144_69 c398_128_63
private def pr52_16_6i : List AQInterval := [⟨0, 370, 2, 6770059, 7215346, 0, 0, 0⟩, ⟨1, 406, 2, 7215347, 8400000, 120729442536, 116689486249, 0⟩]
private theorem pr52_16_6ok : Graded 52 16 6 :=
  ⟨2, pr52_16_6, pr52_16_6i, by decide +kernel⟩

private def pr53_16_6 : Nat → Ticket 53 16 6
  | 0 => entry 544 c400_144_69 c347_128_63
  | _ => entry 3793 c400_144_69 c347_128_63
private def pr53_16_6i : List AQInterval := [⟨0, 376, 2, 6901130, 8025098, 56049129707, 52952083189, 0⟩, ⟨1, 383, 2, 8025099, 8400000, 0, 0, 0⟩]
private theorem pr53_16_6ok : Graded 53 16 6 :=
  ⟨2, pr53_16_6, pr53_16_6i, by decide +kernel⟩

private def pr54_16_6 : Nat → Ticket 54 16 6
  | 0 => entry 544 c400_144_69 c346_128_63
  | _ => entry 2874 c400_144_69 c346_128_63
private def pr54_16_6i : List AQInterval := [⟨0, 377, 2, 7032201, 8165472, 10349413567, 7530328544, 0⟩, ⟨1, 385, 2, 8165473, 8400000, 0, 0, 0⟩]
private theorem pr54_16_6ok : Graded 54 16 6 :=
  ⟨2, pr54_16_6, pr54_16_6i, by decide +kernel⟩

private def pr55_16_6 : Nat → Ticket 55 16 6
  | 0 => entry 557 c413_144_69 c358_128_63
  | _ => entry 3793 c400_144_69 c345_128_63
private def pr55_16_6i : List AQInterval := [⟨0, 388, 2, 7163272, 8340126, 29490979667, 26443676636, 0⟩, ⟨1, 387, 2, 8340127, 8400000, 0, 0, 0⟩]
private theorem pr55_16_6ok : Graded 55 16 6 :=
  ⟨2, pr55_16_6, pr55_16_6i, by decide +kernel⟩

private def pr56_16_6 : Nat → Ticket 56 16 6
  | _ => entry 571 c427_144_69 c371_128_63
private def pr56_16_6i : List AQInterval := [⟨0, 399, 2, 7294343, 8400000, 58702621979, 54973659561, 0⟩]
private theorem pr56_16_6ok : Graded 56 16 6 :=
  ⟨1, pr56_16_6, pr56_16_6i, by decide +kernel⟩

private def pr57_16_6 : Nat → Ticket 57 16 6
  | _ => entry 544 c400_144_69 c343_128_63
private def pr57_16_6i : List AQInterval := [⟨0, 381, 2, 7425414, 8400000, 0, 0, 0⟩]
private theorem pr57_16_6ok : Graded 57 16 6 :=
  ⟨1, pr57_16_6, pr57_16_6i, by decide +kernel⟩

private def pr58_16_6 : Nat → Ticket 58 16 6
  | _ => entry 544 c400_144_69 c342_128_63
private def pr58_16_6i : List AQInterval := [⟨0, 381, 2, 7556485, 8400000, 0, 0, 0⟩]
private theorem pr58_16_6ok : Graded 58 16 6 :=
  ⟨1, pr58_16_6, pr58_16_6i, by decide +kernel⟩

private def pr59_16_6 : Nat → Ticket 59 16 6
  | _ => entry 594 c450_144_69 c391_128_63
private def pr59_16_6i : List AQInterval := [⟨0, 416, 2, 7687556, 8400000, 48500901762, 44959642792, 0⟩]
private theorem pr59_16_6ok : Graded 59 16 6 :=
  ⟨1, pr59_16_6, pr59_16_6i, by decide +kernel⟩

private def pr60_16_6 : Nat → Ticket 60 16 6
  | _ => entry 594 c450_144_69 c390_128_63
private def pr60_16_6i : List AQInterval := [⟨0, 418, 2, 7818627, 8400000, 16850751229, 13567665207, 0⟩]
private theorem pr60_16_6ok : Graded 60 16 6 :=
  ⟨1, pr60_16_6, pr60_16_6i, by decide +kernel⟩

theorem group_16_6 (d : Nat) (h1 : 10 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 16 6) : Graded d 16 6 := by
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
  | 10 => exact pr10_16_6ok
  | 11 => exact pr11_16_6ok
  | 12 => exact pr12_16_6ok
  | 13 => exact pr13_16_6ok
  | 14 => exact pr14_16_6ok
  | 15 => exact pr15_16_6ok
  | 16 => exact pr16_16_6ok
  | 17 => exact pr17_16_6ok
  | 18 => exact pr18_16_6ok
  | 19 => exact pr19_16_6ok
  | 20 => exact pr20_16_6ok
  | 21 => exact pr21_16_6ok
  | 22 => exact pr22_16_6ok
  | 23 => exact pr23_16_6ok
  | 24 => exact pr24_16_6ok
  | 25 => exact pr25_16_6ok
  | 26 => exact pr26_16_6ok
  | 27 => exact pr27_16_6ok
  | 28 => exact pr28_16_6ok
  | 29 => exact pr29_16_6ok
  | 30 => exact pr30_16_6ok
  | 31 => exact pr31_16_6ok
  | 32 => exact pr32_16_6ok
  | 33 => exact pr33_16_6ok
  | 34 => exact pr34_16_6ok
  | 35 => exact pr35_16_6ok
  | 36 => exact pr36_16_6ok
  | 37 => exact pr37_16_6ok
  | 38 => exact pr38_16_6ok
  | 39 => exact pr39_16_6ok
  | 40 => exact pr40_16_6ok
  | 41 => exact pr41_16_6ok
  | 42 => exact pr42_16_6ok
  | 43 => exact pr43_16_6ok
  | 44 => exact pr44_16_6ok
  | 45 => exact pr45_16_6ok
  | 46 => exact pr46_16_6ok
  | 47 => exact pr47_16_6ok
  | 48 => exact pr48_16_6ok
  | 49 => exact pr49_16_6ok
  | 50 => exact pr50_16_6ok
  | 51 => exact pr51_16_6ok
  | 52 => exact pr52_16_6ok
  | 53 => exact pr53_16_6ok
  | 54 => exact pr54_16_6ok
  | 55 => exact pr55_16_6ok
  | 56 => exact pr56_16_6ok
  | 57 => exact pr57_16_6ok
  | 58 => exact pr58_16_6ok
  | 59 => exact pr59_16_6ok
  | 60 => exact pr60_16_6ok
  | _ + 61 => omega

end
end Koala7049
