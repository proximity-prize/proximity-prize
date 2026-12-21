import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R36
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr11_13_2 : Nat → Ticket 11 13 2
  | 0 => entry 586 c450_136_64 c439_123_62
  | 1 => entry 4084 c450_136_64 c439_123_62
  | 2 => entry 6284 c395_123_60 c384_110_58
  | _ => entry 9390 c450_136_64 c439_123_62
private def pr11_13_2i : List AQInterval := [⟨0, 368, 4, 1406608, 2016470, 151812144219, 147840807403, 0⟩, ⟨1, 373, 4, 2016471, 2640853, 0, 0, 0⟩, ⟨2, 331, 3, 2640854, 3950194, 65694087796, 63664499956, 0⟩, ⟨3, 327, 0, 3950195, 8400000, 2235110850000, 2234350912311, 0⟩]
private theorem pr11_13_2ok : Graded 11 13 2 :=
  ⟨4, pr11_13_2, pr11_13_2i, by decide +kernel⟩

private def pr12_13_2 : Nat → Ticket 12 13 2
  | 0 => entry 586 c450_136_64 c438_123_62
  | 1 => entry 4084 c450_136_64 c438_123_62
  | 2 => entry 6284 c395_123_60 c383_110_58
  | _ => entry 9390 c450_136_64 c438_123_62
private def pr12_13_2i : List AQInterval := [⟨0, 371, 4, 1537679, 2153838, 104360963086, 100420834411, 0⟩, ⟨1, 376, 4, 2153839, 2753155, 0, 0, 0⟩, ⟨2, 333, 3, 2753156, 4061513, 34236999498, 32227456970, 0⟩, ⟨3, 351, 1, 4061514, 8400000, 1587940761780, 1586411523720, 0⟩]
private theorem pr12_13_2ok : Graded 12 13 2 :=
  ⟨4, pr12_13_2, pr12_13_2i, by decide +kernel⟩

private def pr13_13_2 : Nat → Ticket 13 13 2
  | 0 => entry 586 c450_136_64 c437_123_62
  | 1 => entry 4761 c395_123_60 c382_110_58
  | 2 => entry 6284 c395_123_60 c382_110_58
  | _ => entry 9390 c450_136_64 c437_123_62
private def pr13_13_2i : List AQInterval := [⟨0, 374, 4, 1668750, 2289605, 56947381970, 53038462235, 0⟩, ⟨2, 322, 3, 2289606, 2923982, 261181082823, 259001155942, 0⟩, ⟨2, 336, 3, 2923983, 4219753, 4758599499, 2759079627, 0⟩, ⟨3, 352, 1, 4219754, 8400000, 1569582561780, 1568059565508, 0⟩]
private theorem pr13_13_2ok : Graded 13 13 2 :=
  ⟨4, pr13_13_2, pr13_13_2i, by decide +kernel⟩

private def pr14_13_2 : Nat → Ticket 14 13 2
  | 0 => entry 586 c450_136_64 c436_123_62
  | 1 => entry 4761 c395_123_60 c381_110_58
  | 2 => entry 7114 c450_136_64 c436_123_62
  | _ => entry 7314 c450_136_64 c436_123_62
private def pr14_13_2i : List AQInterval := [⟨0, 377, 4, 1799821, 2421590, 9569050869, 5691340074, 0⟩, ⟨1, 327, 3, 2421591, 3181200, 200057594445, 197907734732, 0⟩, ⟨3, 379, 3, 3181201, 4636315, 302051341271, 299105217335, 0⟩, ⟨2, 332, 0, 4636316, 8400000, 2253469050000, 2252702870523, 0⟩]
private theorem pr14_13_2ok : Graded 14 13 2 :=
  ⟨4, pr14_13_2, pr14_13_2i, by decide +kernel⟩

private def pr15_13_2 : Nat → Ticket 15 13 2
  | 0 => entry 586 c450_136_64 c435_123_62
  | 1 => entry 4234 c435_123_60 c420_110_58
  | _ => entry 9702 c432_136_64 c417_123_62
private def pr15_13_2i : List AQInterval := [⟨0, 380, 4, 1930892, 2545923, 0, 0, 0⟩, ⟨1, 360, 3, 2545924, 3434064, 193035477857, 190635051745, 0⟩, ⟨2, 370, 3, 3434065, 5395771, 133147697501, 130463728660, 0⟩, ⟨2, 317, 0, 5395772, 8400000, 0, 0, 0⟩]
private theorem pr15_13_2ok : Graded 15 13 2 :=
  ⟨3, pr15_13_2, pr15_13_2i, by decide +kernel⟩

private def pr16_13_2 : Nat → Ticket 16 13 2
  | 0 => entry 586 c450_136_64 c434_123_62
  | 1 => entry 4234 c435_123_60 c419_110_58
  | _ => entry 9702 c432_136_64 c416_123_62
private def pr16_13_2i : List AQInterval := [⟨0, 383, 4, 2061963, 2661975, 0, 0, 0⟩, ⟨1, 362, 3, 2661976, 3566109, 161601889569, 159221508769, 0⟩, ⟨2, 372, 3, 3566110, 5530421, 93143661725, 90484660037, 0⟩, ⟨2, 317, 0, 5530422, 8400000, 0, 0, 0⟩]
private theorem pr16_13_2ok : Graded 16 13 2 :=
  ⟨3, pr16_13_2, pr16_13_2i, by decide +kernel⟩

private def pr17_13_2 : Nat → Ticket 17 13 2
  | 0 => entry 586 c450_136_64 c433_123_62
  | 1 => entry 5851 c391_123_60 c374_110_58
  | _ => entry 9702 c432_136_64 c415_123_62
private def pr17_13_2i : List AQInterval := [⟨0, 386, 4, 2193034, 2770389, 0, 0, 0⟩, ⟨1, 329, 3, 2770390, 3690321, 97468426229, 95418793077, 0⟩, ⟨2, 374, 3, 3690322, 5653693, 53149025954, 50514991418, 0⟩, ⟨2, 317, 0, 5653694, 8400000, 0, 0, 0⟩]
private theorem pr17_13_2ok : Graded 17 13 2 :=
  ⟨3, pr17_13_2, pr17_13_2i, by decide +kernel⟩

private def pr18_13_2 : Nat → Ticket 18 13 2
  | 0 => entry 586 c450_136_64 c432_123_62
  | 1 => entry 4761 c395_123_60 c377_110_58
  | 2 => entry 7114 c450_136_64 c432_123_62
  | _ => entry 9390 c450_136_64 c432_123_62
private def pr18_13_2i : List AQInterval := [⟨0, 388, 4, 2324105, 2838208, 0, 0, 0⟩, ⟨1, 333, 3, 2838209, 3564764, 69689064409, 67639431257, 0⟩, ⟨2, 387, 3, 3564765, 5024087, 235231412837, 232285288901, 0⟩, ⟨3, 355, 1, 5024088, 8400000, 1463200421195, 1461721117439, 0⟩]
private theorem pr18_13_2ok : Graded 18 13 2 :=
  ⟨4, pr18_13_2, pr18_13_2i, by decide +kernel⟩

private def pr19_13_2 : Nat → Ticket 19 13 2
  | 0 => entry 594 c450_144_69 c431_131_67
  | 1 => entry 4761 c395_123_60 c376_110_58
  | 2 => entry 7114 c450_136_64 c431_123_62
  | _ => entry 9390 c450_136_64 c431_123_62
private def pr19_13_2i : List AQInterval := [⟨0, 391, 4, 2455176, 2949284, 0, 0, 0⟩, ⟨1, 335, 3, 2949285, 3685608, 73749841048, 71680162584, 0⟩, ⟨2, 388, 3, 3685609, 5154165, 145348683957, 142489945053, 0⟩, ⟨3, 355, 1, 5154166, 8400000, 1463200421195, 1461721117439, 0⟩]
private theorem pr19_13_2ok : Graded 19 13 2 :=
  ⟨4, pr19_13_2, pr19_13_2i, by decide +kernel⟩

private def pr20_13_2 : Nat → Ticket 20 13 2
  | 0 => entry 535 c412_123_60 c392_110_58
  | 1 => entry 5851 c391_123_60 c371_110_58
  | 2 => entry 9702 c432_136_64 c412_123_62
  | _ => entry 2035 c412_123_60 c392_110_58
private def pr20_13_2i : List AQInterval := [⟨3, 351, 3, 2586247, 3180080, 248227614322, 245837559230, 0⟩, ⟨1, 336, 3, 3180081, 4092353, 4932499573, 2932979701, 0⟩, ⟨2, 381, 3, 4092354, 5972473, 0, 0, 0⟩, ⟨2, 317, 0, 5972474, 8400000, 0, 0, 0⟩]
private theorem pr20_13_2ok : Graded 20 13 2 :=
  ⟨4, pr20_13_2, pr20_13_2i, by decide +kernel⟩

private def pr21_13_2 : Nat → Ticket 21 13 2
  | 0 => entry 558 c435_123_60 c414_110_58
  | 1 => entry 4234 c435_123_60 c414_110_58
  | _ => entry 9702 c432_136_64 c411_123_62
private def pr21_13_2i : List AQInterval := [⟨1, 370, 3, 2717318, 3367064, 248697425964, 246156713030, 0⟩, ⟨1, 374, 3, 3367065, 4289726, 8344324705, 6044125153, 0⟩, ⟨2, 384, 3, 4289727, 6109627, 0, 0, 0⟩, ⟨2, 317, 0, 6109628, 8400000, 0, 0, 0⟩]
private theorem pr21_13_2ok : Graded 21 13 2 :=
  ⟨3, pr21_13_2, pr21_13_2i, by decide +kernel⟩

private def pr22_13_2 : Nat → Ticket 22 13 2
  | 0 => entry 558 c435_123_60 c413_110_58
  | 1 => entry 4234 c435_123_60 c413_110_58
  | _ => entry 9702 c432_136_64 c410_123_62
private def pr22_13_2i : List AQInterval := [⟨0, 373, 3, 2848389, 3525290, 183494360901, 181003731684, 0⟩, ⟨1, 377, 3, 3525291, 4440298, 0, 0, 0⟩, ⟨2, 387, 3, 4440299, 6242480, 0, 0, 0⟩, ⟨2, 317, 0, 6242481, 8400000, 0, 0, 0⟩]
private theorem pr22_13_2ok : Graded 22 13 2 :=
  ⟨3, pr22_13_2, pr22_13_2i, by decide +kernel⟩

private def pr23_13_2 : Nat → Ticket 23 13 2
  | 0 => entry 558 c435_123_60 c412_110_58
  | 1 => entry 6468 c432_136_64 c409_123_62
  | 2 => entry 8505 c375_123_60 c352_110_58
  | 3 => entry 14553 c432_136_64 c409_123_62
  | _ => entry 9005 c375_123_60 c352_110_58
private def pr23_13_2i : List AQInterval := [⟨0, 375, 3, 2979460, 3666005, 151957372568, 149486787864, 0⟩, ⟨1, 375, 3, 3666006, 4741221, 243987641576, 241141403027, 0⟩, ⟨4, 323, 2, 4741222, 7280813, 285368299771, 283992690235, 0⟩, ⟨3, 317, 0, 7280814, 8400000, 0, 0, 0⟩]
private theorem pr23_13_2ok : Graded 23 13 2 :=
  ⟨5, pr23_13_2, pr23_13_2i, by decide +kernel⟩

private def pr24_13_2 : Nat → Ticket 24 13 2
  | 0 => entry 560 c437_123_60 c413_110_58
  | 1 => entry 5153 c437_123_60 c413_110_58
  | 2 => entry 7440 c342_123_60 c318_110_58
  | _ => entry 9820 c342_123_60 c318_110_58
private def pr24_13_2i : List AQInterval := [⟨0, 379, 3, 3110531, 3818304, 124349560820, 121878976116, 0⟩, ⟨1, 381, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨3, 298, 2, 4667050, 6861350, 254404865632, 253172307458, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_2ok : Graded 24 13 2 :=
  ⟨4, pr24_13_2, pr24_13_2i, by decide +kernel⟩

private def pr25_13_2 : Nat → Ticket 25 13 2
  | 0 => entry 573 c450_123_60 c425_110_58
  | 1 => entry 5153 c437_123_60 c412_110_58
  | 2 => entry 7440 c342_123_60 c317_110_58
  | _ => entry 9820 c342_123_60 c317_110_58
private def pr25_13_2i : List AQInterval := [⟨0, 392, 3, 3241602, 3942134, 149767008564, 147166129332, 0⟩, ⟨1, 383, 3, 3942135, 4743395, 0, 0, 0⟩, ⟨3, 299, 2, 4743396, 6936963, 258381058085, 257141117950, 0⟩, ⟨3, 251, 0, 6936964, 8400000, 0, 0, 0⟩]
private theorem pr25_13_2ok : Graded 25 13 2 :=
  ⟨4, pr25_13_2, pr25_13_2i, by decide +kernel⟩

private def pr26_13_2 : Nat → Ticket 26 13 2
  | 0 => entry 518 c395_123_60 c369_110_58
  | 1 => entry 4084 c450_136_64 c424_123_62
  | 2 => entry 7211 c450_144_69 c424_131_67
  | _ => entry 9390 c450_136_64 c424_123_62
private def pr26_13_2i : List AQInterval := [⟨0, 352, 3, 3372673, 3976304, 2267448048, 0, 0⟩, ⟨1, 395, 3, 3976305, 4762047, 215373841892, 212377784451, 0⟩, ⟨2, 407, 3, 4762048, 6294842, 0, 0, 0⟩, ⟨3, 362, 1, 6294843, 8400000, 1334693021195, 1333257409955, 0⟩]
private theorem pr26_13_2ok : Graded 26 13 2 :=
  ⟨4, pr26_13_2, pr26_13_2i, by decide +kernel⟩

private def pr27_13_2 : Nat → Ticket 27 13 2
  | 0 => entry 558 c435_123_60 c408_110_58
  | 1 => entry 4447 c450_136_64 c423_123_62
  | 2 => entry 8505 c375_123_60 c348_110_58
  | 3 => entry 14553 c432_136_64 c405_123_62
  | _ => entry 10005 c375_123_60 c348_110_58
private def pr27_13_2i : List AQInterval := [⟨0, 384, 3, 3503744, 4190585, 27978457620, 25578031508, 0⟩, ⟨1, 398, 3, 4190586, 5116724, 131760884430, 128827244070, 0⟩, ⟨4, 328, 2, 5116725, 7701695, 275209226636, 273818586312, 0⟩, ⟨3, 317, 0, 7701696, 8400000, 0, 0, 0⟩]
private theorem pr27_13_2ok : Graded 27 13 2 :=
  ⟨5, pr27_13_2, pr27_13_2i, by decide +kernel⟩

private def pr28_13_2 : Nat → Ticket 28 13 2
  | 0 => entry 558 c435_123_60 c407_110_58
  | 1 => entry 6468 c432_136_64 c404_123_62
  | 2 => entry 8505 c375_123_60 c347_110_58
  | 3 => entry 14553 c432_136_64 c404_123_62
  | _ => entry 9005 c375_123_60 c347_110_58
private def pr28_13_2i : List AQInterval := [⟨0, 386, 3, 3634815, 4291832, 0, 0, 0⟩, ⟨1, 384, 3, 4291833, 5370905, 39659926470, 0, 0⟩, ⟨4, 332, 2, 5370906, 8169784, 170888057504, 169557549920, 0⟩, ⟨3, 317, 0, 8169785, 8400000, 0, 0, 0⟩]
private theorem pr28_13_2ok : Graded 28 13 2 :=
  ⟨5, pr28_13_2, pr28_13_2i, by decide +kernel⟩

private def pr29_13_2 : Nat → Ticket 29 13 2
  | 0 => entry 518 c395_123_60 c366_110_58
  | 1 => entry 4084 c450_136_64 c421_123_62
  | 2 => entry 7211 c450_144_69 c421_131_67
  | _ => entry 7114 c450_136_64 c421_123_62
private def pr29_13_2i : List AQInterval := [⟨0, 359, 3, 3765886, 4280528, 0, 0, 0⟩, ⟨1, 399, 3, 4280529, 5065995, 88365812837, 85469623205, 0⟩, ⟨2, 411, 3, 5065996, 6436209, 0, 0, 0⟩, ⟨3, 402, 2, 6436210, 8400000, 582691750084, 580496201155, 0⟩]
private theorem pr29_13_2ok : Graded 29 13 2 :=
  ⟨4, pr29_13_2, pr29_13_2i, by decide +kernel⟩

private def pr30_13_2 : Nat → Ticket 30 13 2
  | 0 => entry 573 c450_123_60 c420_110_58
  | 1 => entry 5153 c437_123_60 c407_110_58
  | 2 => entry 5637 c342_123_60 c312_110_58
  | _ => entry 9820 c342_123_60 c312_110_58
private def pr30_13_2i : List AQInterval := [⟨0, 402, 3, 3896957, 4512582, 0, 0, 0⟩, ⟨1, 392, 3, 4512583, 4992256, 0, 0, 0⟩, ⟨3, 301, 2, 4992257, 6471340, 235064358085, 233832345628, 0⟩, ⟨3, 283, 1, 6471341, 8400000, 593047627158, 592268439961, 0⟩]
private theorem pr30_13_2ok : Graded 30 13 2 :=
  ⟨4, pr30_13_2, pr30_13_2i, by decide +kernel⟩

private def pr31_13_2 : Nat → Ticket 31 13 2
  | 0 => entry 518 c395_123_60 c364_110_58
  | 1 => entry 4084 c450_136_64 c419_123_62
  | 2 => entry 5463 c450_144_69 c419_131_67
  | _ => entry 6284 c395_123_60 c364_110_58
private def pr31_13_2i : List AQInterval := [⟨0, 363, 3, 4028028, 4405289, 0, 0, 0⟩, ⟨1, 400, 3, 4405290, 5083814, 91695748629, 88787075421, 0⟩, ⟨2, 413, 3, 5083815, 6214946, 0, 0, 0⟩, ⟨3, 360, 2, 6214947, 8400000, 187657485888, 186184155456, 0⟩]
private theorem pr31_13_2ok : Graded 31 13 2 :=
  ⟨4, pr31_13_2, pr31_13_2i, by decide +kernel⟩

private def pr32_13_2 : Nat → Ticket 32 13 2
  | 0 => entry 586 c450_136_64 c418_123_62
  | 1 => entry 4084 c450_136_64 c418_123_62
  | 2 => entry 7114 c450_136_64 c418_123_62
  | _ => entry 9390 c450_136_64 c418_123_62
private def pr32_13_2i : List AQInterval := [⟨1, 401, 3, 4159099, 4646630, 235275907164, 232205386119, 0⟩, ⟨1, 405, 3, 4646631, 5397883, 14933012836, 12061790356, 0⟩, ⟨2, 417, 3, 5397884, 6477391, 0, 0, 0⟩, ⟨3, 399, 2, 6477392, 8400000, 527967347105, 525827974268, 0⟩]
private theorem pr32_13_2ok : Graded 32 13 2 :=
  ⟨4, pr32_13_2, pr32_13_2i, by decide +kernel⟩

private def pr33_13_2 : Nat → Ticket 33 13 2
  | 0 => entry 586 c450_136_64 c417_123_62
  | 1 => entry 4509 c450_144_69 c417_131_67
  | 2 => entry 8776 c391_123_60 c358_110_58
  | _ => entry 2086 c450_136_64 c417_123_62
private def pr33_13_2i : List AQInterval := [⟨3, 407, 3, 4290170, 4884899, 208631565031, 205536437982, 0⟩, ⟨1, 410, 3, 4884900, 5833922, 60853960816, 57645911097, 0⟩, ⟨2, 349, 2, 5833923, 8400000, 205026390318, 203590644846, 0⟩]
private theorem pr33_13_2ok : Graded 33 13 2 :=
  ⟨4, pr33_13_2, pr33_13_2i, by decide +kernel⟩

private def pr34_13_2 : Nat → Ticket 34 13 2
  | 0 => entry 586 c450_136_64 c416_123_62
  | 1 => entry 4509 c450_144_69 c416_131_67
  | 2 => entry 8776 c391_123_60 c357_110_58
  | _ => entry 2086 c450_136_64 c416_123_62
private def pr34_13_2i : List AQInterval := [⟨3, 410, 3, 4421241, 5078482, 171915165031, 168832521558, 0⟩, ⟨1, 413, 3, 5078483, 5986078, 0, 0, 0⟩, ⟨2, 350, 2, 5986079, 8400000, 179025998071, 177605286583, 0⟩]
private theorem pr34_13_2ok : Graded 34 13 2 :=
  ⟨4, pr34_13_2, pr34_13_2i, by decide +kernel⟩

private def pr35_13_2 : Nat → Ticket 35 13 2
  | 0 => entry 586 c450_136_64 c415_123_62
  | 1 => entry 5541 c345_112_54 c310_99_52
  | _ => entry 9390 c450_136_64 c415_123_62
private def pr35_13_2i : List AQInterval := [⟨0, 415, 3, 4552312, 5217652, 141903287045, 138808486787, 0⟩, ⟨1, 307, 2, 5217653, 6616356, 64905776850, 63906410821, 0⟩, ⟨2, 399, 2, 6616357, 8400000, 527967347105, 525827974268, 0⟩]
private theorem pr35_13_2ok : Graded 35 13 2 :=
  ⟨3, pr35_13_2, pr35_13_2i, by decide +kernel⟩

private def pr36_13_2 : Nat → Ticket 36 13 2
  | 0 => entry 586 c450_136_64 c414_123_62
  | 1 => entry 5541 c345_112_54 c309_99_52
  | _ => entry 9390 c450_136_64 c414_123_62
private def pr36_13_2i : List AQInterval := [⟨0, 416, 3, 4683383, 5346460, 98482365030, 95424688709, 0⟩, ⟨1, 308, 2, 5346461, 6744757, 44096533291, 43109389565, 0⟩, ⟨2, 401, 2, 6744758, 8400000, 500430047105, 498300036950, 0⟩]
private theorem pr36_13_2ok : Graded 36 13 2 :=
  ⟨3, pr36_13_2, pr36_13_2i, by decide +kernel⟩

private def pr37_13_2 : Nat → Ticket 37 13 2
  | 0 => entry 594 c450_144_69 c413_131_67
  | 1 => entry 4139 c450_144_69 c413_131_67
  | _ => entry 6284 c395_123_60 c358_110_58
private def pr37_13_2i : List AQInterval := [⟨0, 417, 3, 4814454, 5478708, 143075603677, 139714043686, 0⟩, ⟨1, 420, 3, 5478709, 6239538, 0, 0, 0⟩, ⟨2, 357, 2, 6239539, 8400000, 116175240141, 114769562637, 0⟩]
private theorem pr37_13_2ok : Graded 37 13 2 :=
  ⟨3, pr37_13_2, pr37_13_2i, by decide +kernel⟩

private def pr38_13_2 : Nat → Ticket 38 13 2
  | 0 => entry 594 c450_144_69 c412_131_67
  | 1 => entry 4139 c450_144_69 c412_131_67
  | _ => entry 6284 c395_123_60 c357_110_58
private def pr38_13_2i : List AQInterval := [⟨0, 419, 3, 4945525, 5624031, 97382219285, 94048666641, 0⟩, ⟨1, 422, 3, 5624032, 6316981, 0, 0, 0⟩, ⟨2, 358, 2, 6316982, 8400000, 120012782367, 118599587871, 0⟩]
private theorem pr38_13_2ok : Graded 38 13 2 :=
  ⟨3, pr38_13_2, pr38_13_2i, by decide +kernel⟩

private def pr39_13_2 : Nat → Ticket 39 13 2
  | 0 => entry 594 c450_144_69 c411_131_67
  | 1 => entry 4139 c450_144_69 c411_131_67
  | _ => entry 6284 c395_123_60 c356_110_58
private def pr39_13_2i : List AQInterval := [⟨0, 422, 3, 5076596, 5804790, 55815419285, 52495999353, 0⟩, ⟨1, 425, 3, 5804791, 6434593, 0, 0, 0⟩, ⟨2, 360, 2, 6434594, 8400000, 157643301343, 126311338359, 0⟩]
private theorem pr39_13_2ok : Graded 39 13 2 :=
  ⟨3, pr39_13_2, pr39_13_2i, by decide +kernel⟩

private def pr40_13_2 : Nat → Ticket 40 13 2
  | 0 => entry 594 c450_144_69 c410_131_67
  | 1 => entry 4139 c450_144_69 c410_131_67
  | _ => entry 6284 c395_123_60 c355_110_58
private def pr40_13_2i : List AQInterval := [⟨0, 424, 3, 5207667, 5915102, 10114984921, 6823595507, 0⟩, ⟨1, 427, 3, 5915103, 6496700, 0, 0, 0⟩, ⟨2, 360, 2, 6496701, 8400000, 127739566839, 126311338359, 0⟩]
private theorem pr40_13_2ok : Graded 40 13 2 :=
  ⟨3, pr40_13_2, pr40_13_2i, by decide +kernel⟩

private def pr41_13_2 : Nat → Ticket 41 13 2
  | 0 => entry 594 c450_144_69 c409_131_67
  | 1 => entry 3780 c375_123_60 c334_110_58
  | 2 => entry 6468 c432_136_64 c391_123_62
  | _ => entry 4280 c375_123_60 c334_110_58
private def pr41_13_2i : List AQInterval := [⟨0, 426, 3, 5338738, 6005944, 0, 0, 0⟩, ⟨3, 339, 2, 6005945, 7171129, 167861218948, 166500934232, 0⟩, ⟨2, 396, 2, 7171130, 8400000, 361629752177, 359630886686, 0⟩]
private theorem pr41_13_2ok : Graded 41 13 2 :=
  ⟨4, pr41_13_2, pr41_13_2i, by decide +kernel⟩

private def pr42_13_2 : Nat → Ticket 42 13 2
  | 0 => entry 594 c450_144_69 c408_131_67
  | 1 => entry 4139 c450_144_69 c408_131_67
  | _ => entry 6284 c395_123_60 c353_110_58
private def pr42_13_2i : List AQInterval := [⟨0, 428, 3, 5469809, 6090878, 0, 0, 0⟩, ⟨1, 430, 3, 6090879, 6559385, 0, 0, 0⟩, ⟨2, 359, 2, 6559386, 8400000, 94066440141, 92668279629, 0⟩]
private theorem pr42_13_2ok : Graded 42 13 2 :=
  ⟨3, pr42_13_2, pr42_13_2i, by decide +kernel⟩

private def pr43_13_2 : Nat → Ticket 43 13 2
  | 0 => entry 594 c450_144_69 c407_131_67
  | 1 => entry 4139 c450_144_69 c407_131_67
  | _ => entry 6284 c395_123_60 c352_110_58
private def pr43_13_2i : List AQInterval := [⟨0, 430, 3, 5600880, 6169703, 0, 0, 0⟩, ⟨1, 431, 3, 6169704, 6560480, 0, 0, 0⟩, ⟨2, 359, 2, 6560481, 8400000, 94066440141, 92668279629, 0⟩]
private theorem pr43_13_2ok : Graded 43 13 2 :=
  ⟨3, pr43_13_2, pr43_13_2i, by decide +kernel⟩

private def pr44_13_2 : Nat → Ticket 44 13 2
  | 0 => entry 594 c450_144_69 c406_131_67
  | 1 => entry 3901 c391_123_60 c347_110_58
  | 2 => entry 6468 c432_136_64 c388_123_62
  | _ => entry 4401 c391_123_60 c347_110_58
private def pr44_13_2i : List AQInterval := [⟨0, 433, 3, 5731951, 6275194, 0, 0, 0⟩, ⟨3, 351, 2, 6275195, 7181966, 182635590318, 181207457718, 0⟩, ⟨2, 395, 2, 7181967, 8400000, 355891061534, 353901623444, 0⟩]
private theorem pr44_13_2ok : Graded 44 13 2 :=
  ⟨4, pr44_13_2, pr44_13_2i, by decide +kernel⟩

private def pr45_13_2 : Nat → Ticket 45 13 2
  | 0 => entry 465 c342_123_60 c297_110_58
  | 1 => entry 4623 c380_123_60 c335_110_58
  | 2 => entry 5637 c342_123_60 c297_110_58
  | 3 => entry 580 c442_138_66 c397_125_64
  | 4 => entry 594 c450_144_69 c405_131_67
  | _ => entry 5123 c380_123_60 c335_110_58
private def pr45_13_2i : List AQInterval := [⟨3, 426, 3, 5863022, 5876725, 0, 0, 0⟩, ⟨4, 434, 3, 5876726, 6298301, 0, 0, 0⟩, ⟨5, 344, 2, 6298302, 7527612, 126780860730, 125427977950, 0⟩, ⟨2, 335, 2, 7527613, 8400000, 0, 0, 0⟩]
private theorem pr45_13_2ok : Graded 45 13 2 :=
  ⟨6, pr45_13_2, pr45_13_2i, by decide +kernel⟩

private def pr46_13_2 : Nat → Ticket 46 13 2
  | 0 => entry 465 c342_123_60 c296_110_58
  | 1 => entry 4623 c380_123_60 c334_110_58
  | _ => entry 1965 c342_123_60 c296_110_58
private def pr46_13_2i : List AQInterval := [⟨2, 322, 2, 5994093, 6832763, 126423791098, 125175193798, 0⟩, ⟨1, 353, 2, 6832764, 8400000, 12735368463, 11427439820, 0⟩]
private theorem pr46_13_2ok : Graded 46 13 2 :=
  ⟨3, pr46_13_2, pr46_13_2i, by decide +kernel⟩

private def pr47_13_2 : Nat → Ticket 47 13 2
  | 0 => entry 457 c345_112_54 c298_99_52
  | 1 => entry 4761 c395_123_60 c348_110_58
  | _ => entry 1957 c345_112_54 c298_99_52
private def pr47_13_2i : List AQInterval := [⟨2, 326, 2, 6125164, 6917035, 21700956682, 20660216036, 0⟩, ⟨1, 364, 2, 6917036, 8400000, 53676982367, 52286342042, 0⟩]
private theorem pr47_13_2ok : Graded 47 13 2 :=
  ⟨3, pr47_13_2, pr47_13_2i, by decide +kernel⟩

private def pr48_13_2 : Nat → Ticket 48 13 2
  | 0 => entry 457 c345_112_54 c297_99_52
  | _ => entry 4761 c395_123_60 c347_110_58
private def pr48_13_2i : List AQInterval := [⟨0, 328, 2, 6256235, 6975290, 0, 0, 0⟩, ⟨1, 365, 2, 6975291, 8400000, 57493374599, 56095230067, 0⟩]
private theorem pr48_13_2ok : Graded 48 13 2 :=
  ⟨2, pr48_13_2, pr48_13_2i, by decide +kernel⟩

private def pr49_13_2 : Nat → Ticket 49 13 2
  | 0 => entry 2520 c375_123_60 c326_110_58
  | 1 => entry 3901 c391_123_60 c342_110_58
  | _ => entry 11204 c375_123_60 c326_110_58
private def pr49_13_2i : List AQInterval := [⟨0, 343, 2, 6387306, 6911114, 150623953611, 149257276096, 0⟩, ⟨2, 331, 2, 6911115, 7056982, 18206293060, 16996057348, 0⟩, ⟨1, 363, 2, 7056983, 8400000, 0, 0, 0⟩]
private theorem pr49_13_2ok : Graded 49 13 2 :=
  ⟨3, pr49_13_2, pr49_13_2i, by decide +kernel⟩

private def pr50_13_2 : Nat → Ticket 50 13 2
  | 0 => entry 498 c375_123_60 c325_110_58
  | 1 => entry 2601 c391_123_60 c341_110_58
  | _ => entry 1998 c375_123_60 c325_110_58
private def pr50_13_2i : List AQInterval := [⟨2, 350, 2, 6518377, 7261596, 146039065533, 144643522545, 0⟩, ⟨1, 368, 2, 7261597, 8400000, 0, 0, 0⟩]
private theorem pr50_13_2ok : Graded 50 13 2 :=
  ⟨3, pr50_13_2, pr50_13_2i, by decide +kernel⟩

private def pr51_13_2 : Nat → Ticket 51 13 2
  | 0 => entry 2712 c378_136_64 c327_123_62
  | 1 => entry 1754 c378_136_64 c327_123_62
  | _ => entry 11921 c378_136_64 c327_123_62
private def pr51_13_2i : List AQInterval := [⟨1, 348, 2, 6649448, 7198978, 217180353611, 215551346818, 0⟩, ⟨2, 335, 2, 7198979, 7412071, 40324230385, 38896597160, 0⟩, ⟨0, 360, 2, 7412072, 8400000, 0, 0, 0⟩]
private theorem pr51_13_2ok : Graded 51 13 2 :=
  ⟨3, pr51_13_2, pr51_13_2i, by decide +kernel⟩

private def pr52_13_2 : Nat → Ticket 52 13 2
  | 0 => entry 2601 c391_123_60 c339_110_58
  | _ => entry 4227 c382_138_66 c330_125_64
private def pr52_13_2i : List AQInterval := [⟨1, 347, 2, 6780519, 7397222, 182943181232, 181307933450, 0⟩, ⟨0, 369, 2, 7397223, 8400000, 0, 0, 0⟩]
private theorem pr52_13_2ok : Graded 52 13 2 :=
  ⟨2, pr52_13_2, pr52_13_2i, by decide +kernel⟩

private def pr53_13_2 : Nat → Ticket 53 13 2
  | 0 => entry 2733 c395_123_60 c342_110_58
  | _ => entry 4141 c392_138_66 c339_125_64
private def pr53_13_2i : List AQInterval := [⟨1, 356, 2, 6911590, 7377853, 231313142950, 229590912832, 0⟩, ⟨0, 371, 2, 7377854, 8400000, 20699409086, 19301380409, 0⟩]
private theorem pr53_13_2ok : Graded 53 13 2 :=
  ⟨2, pr53_13_2, pr53_13_2i, by decide +kernel⟩

private def pr54_13_2 : Nat → Ticket 54 13 2
  | _ => entry 2733 c395_123_60 c341_110_58
private def pr54_13_2i : List AQInterval := [⟨0, 365, 2, 7042661, 7695049, 86344309087, 84923961144, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_2ok : Graded 54 13 2 :=
  ⟨1, pr54_13_2, pr54_13_2i, by decide +kernel⟩

private def pr55_13_2 : Nat → Ticket 55 13 2
  | _ => entry 514 c378_136_64 c323_123_62
private def pr55_13_2i : List AQInterval := [⟨0, 362, 2, 7173732, 8400000, 64185935380, 62594379315, 0⟩]
private theorem pr55_13_2ok : Graded 55 13 2 :=
  ⟨1, pr55_13_2, pr55_13_2i, by decide +kernel⟩

private def pr56_13_2 : Nat → Ticket 56 13 2
  | _ => entry 530 c394_136_64 c338_123_62
private def pr56_13_2i : List AQInterval := [⟨0, 375, 2, 7304803, 8400000, 168036992644, 166296081906, 0⟩]
private theorem pr56_13_2ok : Graded 56 13 2 :=
  ⟨1, pr56_13_2, pr56_13_2i, by decide +kernel⟩

private def pr57_13_2 : Nat → Ticket 57 13 2
  | _ => entry 498 c375_123_60 c318_110_58
private def pr57_13_2i : List AQInterval := [⟨0, 365, 2, 7435874, 8400000, 0, 0, 0⟩]
private theorem pr57_13_2ok : Graded 57 13 2 :=
  ⟨1, pr57_13_2, pr57_13_2i, by decide +kernel⟩

private def pr58_13_2 : Nat → Ticket 58 13 2
  | _ => entry 514 c378_136_64 c320_123_62
private def pr58_13_2i : List AQInterval := [⟨0, 362, 2, 7566945, 8400000, 0, 0, 0⟩]
private theorem pr58_13_2ok : Graded 58 13 2 :=
  ⟨1, pr58_13_2, pr58_13_2i, by decide +kernel⟩

private def pr59_13_2 : Nat → Ticket 59 13 2
  | _ => entry 518 c395_123_60 c336_110_58
private def pr59_13_2i : List AQInterval := [⟨0, 378, 2, 7698016, 8400000, 0, 0, 0⟩]
private theorem pr59_13_2ok : Graded 59 13 2 :=
  ⟨1, pr59_13_2, pr59_13_2i, by decide +kernel⟩

private def pr60_13_2 : Nat → Ticket 60 13 2
  | _ => entry 518 c395_123_60 c335_110_58
private def pr60_13_2i : List AQInterval := [⟨0, 379, 2, 7829087, 8400000, 0, 0, 0⟩]
private theorem pr60_13_2ok : Graded 60 13 2 :=
  ⟨1, pr60_13_2, pr60_13_2i, by decide +kernel⟩

theorem group_13_2 (d : Nat) (h1 : 11 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 2) : Graded d 13 2 := by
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
  | 11 => exact pr11_13_2ok
  | 12 => exact pr12_13_2ok
  | 13 => exact pr13_13_2ok
  | 14 => exact pr14_13_2ok
  | 15 => exact pr15_13_2ok
  | 16 => exact pr16_13_2ok
  | 17 => exact pr17_13_2ok
  | 18 => exact pr18_13_2ok
  | 19 => exact pr19_13_2ok
  | 20 => exact pr20_13_2ok
  | 21 => exact pr21_13_2ok
  | 22 => exact pr22_13_2ok
  | 23 => exact pr23_13_2ok
  | 24 => exact pr24_13_2ok
  | 25 => exact pr25_13_2ok
  | 26 => exact pr26_13_2ok
  | 27 => exact pr27_13_2ok
  | 28 => exact pr28_13_2ok
  | 29 => exact pr29_13_2ok
  | 30 => exact pr30_13_2ok
  | 31 => exact pr31_13_2ok
  | 32 => exact pr32_13_2ok
  | 33 => exact pr33_13_2ok
  | 34 => exact pr34_13_2ok
  | 35 => exact pr35_13_2ok
  | 36 => exact pr36_13_2ok
  | 37 => exact pr37_13_2ok
  | 38 => exact pr38_13_2ok
  | 39 => exact pr39_13_2ok
  | 40 => exact pr40_13_2ok
  | 41 => exact pr41_13_2ok
  | 42 => exact pr42_13_2ok
  | 43 => exact pr43_13_2ok
  | 44 => exact pr44_13_2ok
  | 45 => exact pr45_13_2ok
  | 46 => exact pr46_13_2ok
  | 47 => exact pr47_13_2ok
  | 48 => exact pr48_13_2ok
  | 49 => exact pr49_13_2ok
  | 50 => exact pr50_13_2ok
  | 51 => exact pr51_13_2ok
  | 52 => exact pr52_13_2ok
  | 53 => exact pr53_13_2ok
  | 54 => exact pr54_13_2ok
  | 55 => exact pr55_13_2ok
  | 56 => exact pr56_13_2ok
  | 57 => exact pr57_13_2ok
  | 58 => exact pr58_13_2ok
  | 59 => exact pr59_13_2ok
  | 60 => exact pr60_13_2ok
  | _ + 61 => omega

end
end Koala7049
