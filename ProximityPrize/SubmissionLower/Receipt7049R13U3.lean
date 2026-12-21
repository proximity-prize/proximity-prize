import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R36
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R35

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr10_13_3 : Nat → Ticket 10 13 3
  | 0 => entry 582 c450_132_66 c440_119_63
  | 1 => entry 5326 c447_132_66 c437_119_63
  | 2 => entry 7064 c450_132_66 c440_119_63
  | 3 => entry 7988 c367_132_66 c357_119_63
  | _ => entry 7564 c450_132_66 c440_119_63
private def pr10_13_3i : List AQInterval := [⟨0, 365, 4, 1275537, 1937251, 36284076392, 32577475442, 0⟩, ⟨1, 367, 4, 1937252, 2556921, 0, 0, 0⟩, ⟨4, 368, 3, 2556922, 3894839, 396084352469, 393195104549, 0⟩, ⟨3, 270, 0, 3894840, 8400000, 1629668600000, 1629114512676, 0⟩]
private theorem pr10_13_3ok : Graded 10 13 3 :=
  ⟨5, pr10_13_3, pr10_13_3i, by decide +kernel⟩

private def pr11_13_3 : Nat → Ticket 11 13 3
  | 0 => entry 586 c450_136_64 c439_123_61
  | 1 => entry 4084 c450_136_64 c439_123_61
  | 2 => entry 6284 c395_123_60 c384_110_57
  | _ => entry 9390 c450_136_64 c439_123_61
private def pr11_13_3i : List AQInterval := [⟨0, 368, 4, 1406608, 2016470, 151812144219, 147840807403, 0⟩, ⟨1, 373, 4, 2016471, 2640853, 0, 0, 0⟩, ⟨2, 331, 3, 2640854, 3950194, 65694087796, 63664499956, 0⟩, ⟨3, 327, 0, 3950195, 8400000, 2235110850000, 2234350912311, 0⟩]
private theorem pr11_13_3ok : Graded 11 13 3 :=
  ⟨4, pr11_13_3, pr11_13_3i, by decide +kernel⟩

private def pr12_13_3 : Nat → Ticket 12 13 3
  | 0 => entry 586 c450_136_64 c438_123_61
  | 1 => entry 4084 c450_136_64 c438_123_61
  | 2 => entry 6284 c395_123_60 c383_110_57
  | _ => entry 9390 c450_136_64 c438_123_61
private def pr12_13_3i : List AQInterval := [⟨0, 371, 4, 1537679, 2153838, 104360963086, 100420834411, 0⟩, ⟨1, 376, 4, 2153839, 2753155, 0, 0, 0⟩, ⟨2, 333, 3, 2753156, 4061513, 34236999498, 32227456970, 0⟩, ⟨3, 351, 1, 4061514, 8400000, 1587940761780, 1586411523720, 0⟩]
private theorem pr12_13_3ok : Graded 12 13 3 :=
  ⟨4, pr12_13_3, pr12_13_3i, by decide +kernel⟩

private def pr13_13_3 : Nat → Ticket 13 13 3
  | 0 => entry 582 c450_132_66 c437_119_63
  | 1 => entry 5326 c447_132_66 c434_119_63
  | 2 => entry 7030 c447_132_66 c434_119_63
  | 3 => entry 10544 c367_132_66 c354_119_63
  | _ => entry 7530 c447_132_66 c434_119_63
private def pr13_13_3i : List AQInterval := [⟨0, 374, 4, 1668750, 2297445, 0, 0, 0⟩, ⟨1, 375, 4, 2297446, 2782847, 0, 0, 0⟩, ⟨4, 369, 3, 2782848, 4068771, 313456069788, 310648703388, 0⟩, ⟨3, 287, 1, 4068772, 8400000, 1052406658339, 1051336402633, 0⟩]
private theorem pr13_13_3ok : Graded 13 13 3 :=
  ⟨5, pr13_13_3, pr13_13_3i, by decide +kernel⟩

private def pr14_13_3 : Nat → Ticket 14 13 3
  | 0 => entry 586 c450_136_64 c436_123_61
  | 1 => entry 4761 c395_123_60 c381_110_57
  | 2 => entry 7114 c450_136_64 c436_123_61
  | _ => entry 7314 c450_136_64 c436_123_61
private def pr14_13_3i : List AQInterval := [⟨0, 377, 4, 1799821, 2421590, 9569050869, 5691340074, 0⟩, ⟨1, 327, 3, 2421591, 3181200, 200057594445, 197907734732, 0⟩, ⟨3, 379, 3, 3181201, 4636315, 302051341271, 299105217335, 0⟩, ⟨2, 332, 0, 4636316, 8400000, 2253469050000, 2252702870523, 0⟩]
private theorem pr14_13_3ok : Graded 14 13 3 :=
  ⟨4, pr14_13_3, pr14_13_3i, by decide +kernel⟩

private def pr15_13_3 : Nat → Ticket 15 13 3
  | 0 => entry 586 c450_136_64 c435_123_61
  | 1 => entry 4234 c435_123_60 c420_110_57
  | _ => entry 9702 c432_136_64 c417_123_61
private def pr15_13_3i : List AQInterval := [⟨0, 380, 4, 1930892, 2545923, 0, 0, 0⟩, ⟨1, 360, 3, 2545924, 3434064, 193035477857, 190635051745, 0⟩, ⟨2, 370, 3, 3434065, 5395771, 133147697501, 130463728660, 0⟩, ⟨2, 317, 0, 5395772, 8400000, 0, 0, 0⟩]
private theorem pr15_13_3ok : Graded 15 13 3 :=
  ⟨3, pr15_13_3, pr15_13_3i, by decide +kernel⟩

private def pr16_13_3 : Nat → Ticket 16 13 3
  | 0 => entry 586 c450_136_64 c434_123_61
  | 1 => entry 4234 c435_123_60 c419_110_57
  | _ => entry 9702 c432_136_64 c416_123_61
private def pr16_13_3i : List AQInterval := [⟨0, 383, 4, 2061963, 2661975, 0, 0, 0⟩, ⟨1, 362, 3, 2661976, 3566109, 161601889569, 159221508769, 0⟩, ⟨2, 372, 3, 3566110, 5530421, 93143661725, 90484660037, 0⟩, ⟨2, 317, 0, 5530422, 8400000, 0, 0, 0⟩]
private theorem pr16_13_3ok : Graded 16 13 3 :=
  ⟨3, pr16_13_3, pr16_13_3i, by decide +kernel⟩

private def pr17_13_3 : Nat → Ticket 17 13 3
  | 0 => entry 586 c450_136_64 c433_123_61
  | 1 => entry 5851 c391_123_60 c374_110_57
  | _ => entry 9702 c432_136_64 c415_123_61
private def pr17_13_3i : List AQInterval := [⟨0, 386, 4, 2193034, 2770389, 0, 0, 0⟩, ⟨1, 329, 3, 2770390, 3690321, 97468426229, 95418793077, 0⟩, ⟨2, 374, 3, 3690322, 5653693, 53149025954, 50514991418, 0⟩, ⟨2, 317, 0, 5653694, 8400000, 0, 0, 0⟩]
private theorem pr17_13_3ok : Graded 17 13 3 :=
  ⟨3, pr17_13_3, pr17_13_3i, by decide +kernel⟩

private def pr18_13_3 : Nat → Ticket 18 13 3
  | 0 => entry 586 c450_136_64 c432_123_61
  | 1 => entry 4761 c395_123_60 c377_110_57
  | 2 => entry 7114 c450_136_64 c432_123_61
  | _ => entry 9390 c450_136_64 c432_123_61
private def pr18_13_3i : List AQInterval := [⟨0, 388, 4, 2324105, 2838208, 0, 0, 0⟩, ⟨1, 333, 3, 2838209, 3564764, 69689064409, 67639431257, 0⟩, ⟨2, 387, 3, 3564765, 5024087, 235231412837, 232285288901, 0⟩, ⟨3, 355, 1, 5024088, 8400000, 1463200421195, 1461721117439, 0⟩]
private theorem pr18_13_3ok : Graded 18 13 3 :=
  ⟨4, pr18_13_3, pr18_13_3i, by decide +kernel⟩

private def pr19_13_3 : Nat → Ticket 19 13 3
  | 0 => entry 543 c431_112_54 c412_99_51
  | 1 => entry 4994 c431_112_54 c412_99_51
  | 2 => entry 7076 c330_112_54 c311_99_51
  | 3 => entry 11788 c311_112_54 c292_99_51
  | _ => entry 7576 c330_112_54 c311_99_51
private def pr19_13_3i : List AQInterval := [⟨0, 364, 3, 2455176, 3244296, 16071507840, 14074806840, 0⟩, ⟨1, 367, 3, 3244297, 3962872, 0, 0, 0⟩, ⟨4, 281, 2, 3962873, 5960603, 158506354926, 157537547451, 0⟩, ⟨3, 228, 0, 5960604, 8400000, 0, 0, 0⟩]
private theorem pr19_13_3ok : Graded 19 13 3 :=
  ⟨5, pr19_13_3, pr19_13_3i, by decide +kernel⟩

private def pr20_13_3 : Nat → Ticket 20 13 3
  | 0 => entry 535 c412_123_60 c392_110_57
  | 1 => entry 5851 c391_123_60 c371_110_57
  | 2 => entry 9702 c432_136_64 c412_123_61
  | _ => entry 2035 c412_123_60 c392_110_57
private def pr20_13_3i : List AQInterval := [⟨3, 351, 3, 2586247, 3180080, 248227614322, 245837559230, 0⟩, ⟨1, 336, 3, 3180081, 4092353, 4932499573, 2932979701, 0⟩, ⟨2, 381, 3, 4092354, 5972473, 0, 0, 0⟩, ⟨2, 317, 0, 5972474, 8400000, 0, 0, 0⟩]
private theorem pr20_13_3ok : Graded 20 13 3 :=
  ⟨4, pr20_13_3, pr20_13_3i, by decide +kernel⟩

private def pr21_13_3 : Nat → Ticket 21 13 3
  | 0 => entry 558 c435_123_60 c414_110_57
  | 1 => entry 4234 c435_123_60 c414_110_57
  | _ => entry 9702 c432_136_64 c411_123_61
private def pr21_13_3i : List AQInterval := [⟨1, 370, 3, 2717318, 3367064, 248697425964, 246156713030, 0⟩, ⟨1, 374, 3, 3367065, 4289726, 8344324705, 6044125153, 0⟩, ⟨2, 384, 3, 4289727, 6109627, 0, 0, 0⟩, ⟨2, 317, 0, 6109628, 8400000, 0, 0, 0⟩]
private theorem pr21_13_3ok : Graded 21 13 3 :=
  ⟨3, pr21_13_3, pr21_13_3i, by decide +kernel⟩

private def pr22_13_3 : Nat → Ticket 22 13 3
  | 0 => entry 558 c435_123_60 c413_110_57
  | 1 => entry 4234 c435_123_60 c413_110_57
  | _ => entry 9702 c432_136_64 c410_123_61
private def pr22_13_3i : List AQInterval := [⟨0, 373, 3, 2848389, 3525290, 183494360901, 181003731684, 0⟩, ⟨1, 377, 3, 3525291, 4440298, 0, 0, 0⟩, ⟨2, 387, 3, 4440299, 6242480, 0, 0, 0⟩, ⟨2, 317, 0, 6242481, 8400000, 0, 0, 0⟩]
private theorem pr22_13_3ok : Graded 22 13 3 :=
  ⟨3, pr22_13_3, pr22_13_3i, by decide +kernel⟩

private def pr23_13_3 : Nat → Ticket 23 13 3
  | 0 => entry 560 c437_123_60 c414_110_57
  | 1 => entry 5153 c437_123_60 c414_110_57
  | 2 => entry 7440 c342_123_60 c319_110_57
  | _ => entry 9820 c342_123_60 c319_110_57
private def pr23_13_3i : List AQInterval := [⟨0, 376, 3, 2979460, 3641156, 153827960820, 151347353460, 0⟩, ⟨1, 378, 3, 3641157, 4530112, 0, 0, 0⟩, ⟨3, 296, 2, 4530113, 6616736, 276513665632, 275273590466, 0⟩, ⟨3, 251, 0, 6616737, 8400000, 0, 0, 0⟩]
private theorem pr23_13_3ok : Graded 23 13 3 :=
  ⟨4, pr23_13_3, pr23_13_3i, by decide +kernel⟩

private def pr24_13_3 : Nat → Ticket 24 13 3
  | 0 => entry 560 c437_123_60 c413_110_57
  | 1 => entry 5153 c437_123_60 c413_110_57
  | 2 => entry 7440 c342_123_60 c318_110_57
  | _ => entry 9820 c342_123_60 c318_110_57
private def pr24_13_3i : List AQInterval := [⟨0, 379, 3, 3110531, 3818304, 124349560820, 121878976116, 0⟩, ⟨1, 381, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨3, 298, 2, 4667050, 6861350, 254404865632, 253172307458, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_3ok : Graded 24 13 3 :=
  ⟨4, pr24_13_3, pr24_13_3i, by decide +kernel⟩

private def pr25_13_3 : Nat → Ticket 25 13 3
  | 0 => entry 558 c435_123_60 c410_110_57
  | 1 => entry 6468 c432_136_64 c407_123_61
  | 2 => entry 8505 c375_123_60 c350_110_57
  | 3 => entry 14553 c432_136_64 c407_123_61
  | _ => entry 9005 c375_123_60 c350_110_57
private def pr25_13_3i : List AQInterval := [⟨0, 380, 3, 3241602, 3963981, 90960784244, 88520267508, 0⟩, ⟨1, 380, 3, 3963982, 5110947, 119905348122, 117146477826, 0⟩, ⟨4, 328, 2, 5110948, 7915255, 185192522999, 183869532407, 0⟩, ⟨3, 317, 0, 7915256, 8400000, 0, 0, 0⟩]
private theorem pr25_13_3ok : Graded 25 13 3 :=
  ⟨5, pr25_13_3, pr25_13_3i, by decide +kernel⟩

private def pr26_13_3 : Nat → Ticket 26 13 3
  | 0 => entry 518 c395_123_60 c369_110_57
  | 1 => entry 4084 c450_136_64 c424_123_61
  | 2 => entry 7211 c450_144_69 c424_131_66
  | _ => entry 9390 c450_136_64 c424_123_61
private def pr26_13_3i : List AQInterval := [⟨0, 352, 3, 3372673, 3976304, 2267448048, 0, 0⟩, ⟨1, 395, 3, 3976305, 4762047, 215373841892, 212377784451, 0⟩, ⟨2, 407, 3, 4762048, 6294842, 0, 0, 0⟩, ⟨3, 362, 1, 6294843, 8400000, 1334693021195, 1333257409955, 0⟩]
private theorem pr26_13_3ok : Graded 26 13 3 :=
  ⟨4, pr26_13_3, pr26_13_3i, by decide +kernel⟩

private def pr27_13_3 : Nat → Ticket 27 13 3
  | 0 => entry 558 c435_123_60 c408_110_57
  | 1 => entry 4447 c450_136_64 c423_123_61
  | 2 => entry 8505 c375_123_60 c348_110_57
  | 3 => entry 14553 c432_136_64 c405_123_61
  | _ => entry 10005 c375_123_60 c348_110_57
private def pr27_13_3i : List AQInterval := [⟨0, 384, 3, 3503744, 4190585, 27978457620, 25578031508, 0⟩, ⟨1, 398, 3, 4190586, 5116724, 131760884430, 128827244070, 0⟩, ⟨4, 328, 2, 5116725, 7701695, 275209226636, 273818586312, 0⟩, ⟨3, 317, 0, 7701696, 8400000, 0, 0, 0⟩]
private theorem pr27_13_3ok : Graded 27 13 3 :=
  ⟨5, pr27_13_3, pr27_13_3i, by decide +kernel⟩

private def pr28_13_3 : Nat → Ticket 28 13 3
  | 0 => entry 558 c435_123_60 c407_110_57
  | 1 => entry 6468 c432_136_64 c404_123_61
  | 2 => entry 8505 c375_123_60 c347_110_57
  | 3 => entry 14553 c432_136_64 c404_123_61
  | _ => entry 9005 c375_123_60 c347_110_57
private def pr28_13_3i : List AQInterval := [⟨0, 386, 3, 3634815, 4291832, 0, 0, 0⟩, ⟨1, 384, 3, 4291833, 5370905, 39659926470, 0, 0⟩, ⟨4, 332, 2, 5370906, 8169784, 170888057504, 169557549920, 0⟩, ⟨3, 317, 0, 8169785, 8400000, 0, 0, 0⟩]
private theorem pr28_13_3ok : Graded 28 13 3 :=
  ⟨5, pr28_13_3, pr28_13_3i, by decide +kernel⟩

private def pr29_13_3 : Nat → Ticket 29 13 3
  | 0 => entry 561 c429_132_66 c400_119_63
  | 1 => entry 5326 c447_132_66 c418_119_63
  | 2 => entry 6052 c367_132_66 c338_119_63
  | _ => entry 7988 c367_132_66 c338_119_63
private def pr29_13_3i : List AQInterval := [⟨0, 384, 3, 3765886, 4404165, 143447671323, 140699335043, 0⟩, ⟨1, 397, 3, 4404166, 5232041, 0, 0, 0⟩, ⟨3, 322, 2, 5232042, 6961023, 340795229690, 339264881020, 0⟩, ⟨3, 269, 0, 6961024, 8400000, 1474789500000, 1474288071570, 0⟩]
private theorem pr29_13_3ok : Graded 29 13 3 :=
  ⟨4, pr29_13_3, pr29_13_3i, by decide +kernel⟩

private def pr30_13_3 : Nat → Ticket 30 13 3
  | 0 => entry 573 c450_123_60 c420_110_57
  | 1 => entry 5153 c437_123_60 c407_110_57
  | 2 => entry 5637 c342_123_60 c312_110_57
  | _ => entry 9820 c342_123_60 c312_110_57
private def pr30_13_3i : List AQInterval := [⟨0, 402, 3, 3896957, 4512582, 0, 0, 0⟩, ⟨1, 392, 3, 4512583, 4992256, 0, 0, 0⟩, ⟨3, 301, 2, 4992257, 6471340, 235064358085, 233832345628, 0⟩, ⟨3, 283, 1, 6471341, 8400000, 593047627158, 592268439961, 0⟩]
private theorem pr30_13_3ok : Graded 30 13 3 :=
  ⟨4, pr30_13_3, pr30_13_3i, by decide +kernel⟩

private def pr31_13_3 : Nat → Ticket 31 13 3
  | 0 => entry 552 c420_132_66 c389_119_63
  | 1 => entry 6468 c432_136_64 c401_123_61
  | _ => entry 8776 c391_123_60 c360_110_57
private def pr31_13_3i : List AQInterval := [⟨0, 382, 3, 4028028, 4687654, 52777729290, 50146486460, 0⟩, ⟨1, 391, 3, 4687655, 5683493, 0, 0, 0⟩, ⟨2, 345, 2, 5683494, 8400000, 130134302529, 128773726977, 0⟩]
private theorem pr31_13_3ok : Graded 31 13 3 :=
  ⟨3, pr31_13_3, pr31_13_3i, by decide +kernel⟩

private def pr32_13_3 : Nat → Ticket 32 13 3
  | 0 => entry 552 c420_132_66 c388_119_63
  | 1 => entry 4509 c450_144_69 c418_131_66
  | _ => entry 8776 c391_123_60 c359_110_57
private def pr32_13_3i : List AQInterval := [⟨0, 384, 3, 4159099, 4793685, 15426842526, 12818874566, 0⟩, ⟨1, 408, 3, 4793686, 5733724, 52304692480, 49124849059, 0⟩, ⟨2, 347, 2, 5733725, 8400000, 167461671374, 166063510862, 0⟩]
private theorem pr32_13_3ok : Graded 32 13 3 :=
  ⟨3, pr32_13_3, pr32_13_3i, by decide +kernel⟩

private def pr33_13_3 : Nat → Ticket 33 13 3
  | 0 => entry 586 c450_136_64 c417_123_61
  | 1 => entry 4509 c450_144_69 c417_131_66
  | 2 => entry 8776 c391_123_60 c358_110_57
  | _ => entry 2086 c450_136_64 c417_123_61
private def pr33_13_3i : List AQInterval := [⟨3, 407, 3, 4290170, 4884899, 208631565031, 205536437982, 0⟩, ⟨1, 410, 3, 4884900, 5833922, 60853960816, 57645911097, 0⟩, ⟨2, 349, 2, 5833923, 8400000, 205026390318, 203590644846, 0⟩]
private theorem pr33_13_3ok : Graded 33 13 3 :=
  ⟨4, pr33_13_3, pr33_13_3i, by decide +kernel⟩

private def pr34_13_3 : Nat → Ticket 34 13 3
  | 0 => entry 586 c450_136_64 c416_123_61
  | 1 => entry 4435 c345_112_54 c311_99_51
  | 2 => entry 6393 c395_123_60 c361_110_57
  | _ => entry 2086 c450_136_64 c416_123_61
private def pr34_13_3i : List AQInterval := [⟨3, 410, 3, 4421241, 5078482, 171915165031, 168832521558, 0⟩, ⟨1, 306, 2, 5078483, 6125373, 109377157576, 108347271345, 0⟩, ⟨2, 356, 2, 6125374, 8400000, 112351797923, 110953637411, 0⟩]
private theorem pr34_13_3ok : Graded 34 13 3 :=
  ⟨4, pr34_13_3, pr34_13_3i, by decide +kernel⟩

private def pr35_13_3 : Nat → Ticket 35 13 3
  | 0 => entry 586 c450_136_64 c415_123_61
  | 1 => entry 4252 c345_112_54 c310_99_51
  | 2 => entry 5110 c395_123_60 c360_110_57
  | _ => entry 5310 c395_123_60 c360_110_57
private def pr35_13_3i : List AQInterval := [⟨0, 415, 3, 4552312, 5217652, 141903287045, 138808486787, 0⟩, ⟨1, 307, 2, 5217653, 6300134, 64905776850, 63906410821, 0⟩, ⟨3, 359, 2, 6300135, 8400000, 94066440142, 92668279630, 0⟩]
private theorem pr35_13_3ok : Graded 35 13 3 :=
  ⟨4, pr35_13_3, pr35_13_3i, by decide +kernel⟩

private def pr36_13_3 : Nat → Ticket 36 13 3
  | 0 => entry 586 c450_136_64 c414_123_61
  | 1 => entry 4447 c345_112_54 c309_99_51
  | _ => entry 4733 c395_123_60 c359_110_57
private def pr36_13_3i : List AQInterval := [⟨0, 416, 3, 4683383, 5346460, 98482365030, 95424688709, 0⟩, ⟨1, 308, 2, 5346461, 6473630, 44096533291, 43109389565, 0⟩, ⟨2, 363, 2, 6473631, 8400000, 139480143610, 138029364154, 0⟩]
private theorem pr36_13_3ok : Graded 36 13 3 :=
  ⟨3, pr36_13_3, pr36_13_3i, by decide +kernel⟩

private def pr37_13_3 : Nat → Ticket 37 13 3
  | 0 => entry 594 c450_144_69 c413_131_66
  | 1 => entry 4139 c450_144_69 c413_131_66
  | _ => entry 6284 c395_123_60 c358_110_57
private def pr37_13_3i : List AQInterval := [⟨0, 417, 3, 4814454, 5478708, 143075603677, 139714043686, 0⟩, ⟨1, 420, 3, 5478709, 6239538, 0, 0, 0⟩, ⟨2, 357, 2, 6239539, 8400000, 116175240141, 114769562637, 0⟩]
private theorem pr37_13_3ok : Graded 37 13 3 :=
  ⟨3, pr37_13_3, pr37_13_3i, by decide +kernel⟩

private def pr38_13_3 : Nat → Ticket 38 13 3
  | 0 => entry 594 c450_144_69 c412_131_66
  | 1 => entry 4139 c450_144_69 c412_131_66
  | _ => entry 6284 c395_123_60 c357_110_57
private def pr38_13_3i : List AQInterval := [⟨0, 419, 3, 4945525, 5624031, 97382219285, 94048666641, 0⟩, ⟨1, 422, 3, 5624032, 6316981, 0, 0, 0⟩, ⟨2, 358, 2, 6316982, 8400000, 120012782367, 118599587871, 0⟩]
private theorem pr38_13_3ok : Graded 38 13 3 :=
  ⟨3, pr38_13_3, pr38_13_3i, by decide +kernel⟩

private def pr39_13_3 : Nat → Ticket 39 13 3
  | 0 => entry 594 c450_144_69 c411_131_66
  | 1 => entry 4509 c450_144_69 c411_131_66
  | _ => entry 5851 c391_123_60 c352_110_57
private def pr39_13_3i : List AQInterval := [⟨0, 422, 3, 5076596, 5804790, 55815419285, 52495999353, 0⟩, ⟨1, 426, 3, 5804791, 6527329, 0, 0, 0⟩, ⟨2, 360, 2, 6527330, 8400000, 158376501708, 156925766996, 0⟩]
private theorem pr39_13_3ok : Graded 39 13 3 :=
  ⟨3, pr39_13_3, pr39_13_3i, by decide +kernel⟩

private def pr40_13_3 : Nat → Ticket 40 13 3
  | 0 => entry 594 c450_144_69 c410_131_66
  | 1 => entry 4509 c450_144_69 c410_131_66
  | _ => entry 5851 c391_123_60 c351_110_57
private def pr40_13_3i : List AQInterval := [⟨0, 424, 3, 5207667, 5915102, 10114984921, 6823595507, 0⟩, ⟨1, 427, 3, 5915103, 6541963, 0, 0, 0⟩, ⟨2, 360, 2, 6541964, 8400000, 158310701708, 156859989368, 0⟩]
private theorem pr40_13_3ok : Graded 40 13 3 :=
  ⟨3, pr40_13_3, pr40_13_3i, by decide +kernel⟩

private def pr41_13_3 : Nat → Ticket 41 13 3
  | 0 => entry 594 c450_144_69 c409_131_66
  | 1 => entry 4509 c450_144_69 c409_131_66
  | _ => entry 5851 c391_123_60 c350_110_57
private def pr41_13_3i : List AQInterval := [⟨0, 426, 3, 5338738, 6005944, 0, 0, 0⟩, ⟨1, 429, 3, 6005945, 6595007, 0, 0, 0⟩, ⟨2, 360, 2, 6595008, 8400000, 128317667120, 126889466605, 0⟩]
private theorem pr41_13_3ok : Graded 41 13 3 :=
  ⟨3, pr41_13_3, pr41_13_3i, by decide +kernel⟩

private def pr42_13_3 : Nat → Ticket 42 13 3
  | 0 => entry 594 c450_144_69 c408_131_66
  | 1 => entry 4139 c450_144_69 c408_131_66
  | _ => entry 6284 c395_123_60 c353_110_57
private def pr42_13_3i : List AQInterval := [⟨0, 428, 3, 5469809, 6090878, 0, 0, 0⟩, ⟨1, 430, 3, 6090879, 6559385, 0, 0, 0⟩, ⟨2, 359, 2, 6559386, 8400000, 94066440141, 92668279629, 0⟩]
private theorem pr42_13_3ok : Graded 42 13 3 :=
  ⟨3, pr42_13_3, pr42_13_3i, by decide +kernel⟩

private def pr43_13_3 : Nat → Ticket 43 13 3
  | 0 => entry 594 c450_144_69 c407_131_66
  | 1 => entry 4139 c450_144_69 c407_131_66
  | _ => entry 6284 c395_123_60 c352_110_57
private def pr43_13_3i : List AQInterval := [⟨0, 430, 3, 5600880, 6169703, 0, 0, 0⟩, ⟨1, 431, 3, 6169704, 6560480, 0, 0, 0⟩, ⟨2, 359, 2, 6560481, 8400000, 94066440141, 92668279629, 0⟩]
private theorem pr43_13_3ok : Graded 43 13 3 :=
  ⟨3, pr43_13_3, pr43_13_3i, by decide +kernel⟩

private def pr44_13_3 : Nat → Ticket 44 13 3
  | 0 => entry 457 c345_112_54 c301_99_51
  | 1 => entry 4129 c395_123_60 c351_110_57
  | 2 => entry 4868 c275_90_42 c231_77_39
  | 3 => entry 1957 c345_112_54 c301_99_51
  | _ => entry 4629 c395_123_60 c351_110_57
private def pr44_13_3i : List AQInterval := [⟨3, 320, 2, 5731951, 6386588, 75633456681, 74574378985, 0⟩, ⟨4, 356, 2, 6386589, 7500555, 171825566838, 170382349118, 0⟩, ⟨2, 243, 1, 7500556, 8400000, 117774619522, 117470524117, 0⟩]
private theorem pr44_13_3ok : Graded 44 13 3 :=
  ⟨5, pr44_13_3, pr44_13_3i, by decide +kernel⟩

private def pr45_13_3 : Nat → Ticket 45 13 3
  | 0 => entry 457 c345_112_54 c300_99_51
  | 1 => entry 4761 c395_123_60 c350_110_57
  | 2 => entry 7114 c450_136_64 c405_123_61
  | 3 => entry 1957 c345_112_54 c300_99_51
  | _ => entry 4961 c395_123_60 c350_110_57
private def pr45_13_3i : List AQInterval := [⟨3, 323, 2, 5863022, 6612758, 60238600384, 59179724835, 0⟩, ⟨4, 360, 2, 6612759, 8099803, 97894582367, 96488908059, 0⟩, ⟨2, 422, 2, 8099804, 8400000, 307271750084, 305169843955, 0⟩]
private theorem pr45_13_3ok : Graded 45 13 3 :=
  ⟨5, pr45_13_3, pr45_13_3i, by decide +kernel⟩

private def pr46_13_3 : Nat → Ticket 46 13 3
  | 0 => entry 465 c342_123_60 c296_110_57
  | 1 => entry 4623 c380_123_60 c334_110_57
  | _ => entry 1965 c342_123_60 c296_110_57
private def pr46_13_3i : List AQInterval := [⟨2, 322, 2, 5994093, 6832763, 126423791098, 125175193798, 0⟩, ⟨1, 353, 2, 6832764, 8400000, 12735368463, 11427439820, 0⟩]
private theorem pr46_13_3ok : Graded 46 13 3 :=
  ⟨3, pr46_13_3, pr46_13_3i, by decide +kernel⟩

private def pr47_13_3 : Nat → Ticket 47 13 3
  | 0 => entry 457 c345_112_54 c298_99_51
  | 1 => entry 4761 c395_123_60 c348_110_57
  | _ => entry 1957 c345_112_54 c298_99_51
private def pr47_13_3i : List AQInterval := [⟨2, 326, 2, 6125164, 6917035, 21700956682, 20660216036, 0⟩, ⟨1, 364, 2, 6917036, 8400000, 53676982367, 52286342042, 0⟩]
private theorem pr47_13_3ok : Graded 47 13 3 :=
  ⟨3, pr47_13_3, pr47_13_3i, by decide +kernel⟩

private def pr48_13_3 : Nat → Ticket 48 13 3
  | 0 => entry 457 c345_112_54 c297_99_51
  | _ => entry 4761 c395_123_60 c347_110_57
private def pr48_13_3i : List AQInterval := [⟨0, 328, 2, 6256235, 6975290, 0, 0, 0⟩, ⟨1, 365, 2, 6975291, 8400000, 57493374599, 56095230067, 0⟩]
private theorem pr48_13_3ok : Graded 48 13 3 :=
  ⟨2, pr48_13_3, pr48_13_3i, by decide +kernel⟩

private def pr49_13_3 : Nat → Ticket 49 13 3
  | 0 => entry 2520 c375_123_60 c326_110_57
  | 1 => entry 3901 c391_123_60 c342_110_57
  | _ => entry 11204 c375_123_60 c326_110_57
private def pr49_13_3i : List AQInterval := [⟨0, 343, 2, 6387306, 6911114, 150623953611, 149257276096, 0⟩, ⟨2, 331, 2, 6911115, 7056982, 18206293060, 16996057348, 0⟩, ⟨1, 363, 2, 7056983, 8400000, 0, 0, 0⟩]
private theorem pr49_13_3ok : Graded 49 13 3 :=
  ⟨3, pr49_13_3, pr49_13_3i, by decide +kernel⟩

private def pr50_13_3 : Nat → Ticket 50 13 3
  | 0 => entry 2695 c375_135_66 c325_122_63
  | 1 => entry 2042 c375_135_66 c325_122_63
  | 2 => entry 1906 c375_132_66 c325_119_63
  | _ => entry 12236 c375_135_66 c325_122_63
private def pr50_13_3i : List AQInterval := [⟨2, 344, 2, 6518377, 7089298, 155227425281, 153716696855, 0⟩, ⟨3, 331, 2, 7089299, 7131261, 41391164970, 39990802414, 0⟩, ⟨1, 355, 2, 7131262, 8400000, 0, 0, 0⟩]
private theorem pr50_13_3ok : Graded 50 13 3 :=
  ⟨4, pr50_13_3, pr50_13_3i, by decide +kernel⟩

private def pr51_13_3 : Nat → Ticket 51 13 3
  | 0 => entry 2712 c378_136_64 c327_123_61
  | 1 => entry 1754 c378_136_64 c327_123_61
  | _ => entry 11921 c378_136_64 c327_123_61
private def pr51_13_3i : List AQInterval := [⟨1, 348, 2, 6649448, 7198978, 217180353611, 215551346818, 0⟩, ⟨2, 335, 2, 7198979, 7412071, 40324230385, 38896597160, 0⟩, ⟨0, 360, 2, 7412072, 8400000, 0, 0, 0⟩]
private theorem pr51_13_3ok : Graded 51 13 3 :=
  ⟨3, pr51_13_3, pr51_13_3i, by decide +kernel⟩

private def pr52_13_3 : Nat → Ticket 52 13 3
  | 0 => entry 2601 c391_123_60 c339_110_57
  | _ => entry 3405 c385_138_66 c333_125_63
private def pr52_13_3i : List AQInterval := [⟨1, 351, 2, 6780519, 7397222, 204353992365, 202680410161, 0⟩, ⟨0, 369, 2, 7397223, 8400000, 0, 0, 0⟩]
private theorem pr52_13_3ok : Graded 52 13 3 :=
  ⟨2, pr52_13_3, pr52_13_3i, by decide +kernel⟩

private def pr53_13_3 : Nat → Ticket 53 13 3
  | 0 => entry 2733 c395_123_60 c342_110_57
  | _ => entry 2983 c394_138_66 c341_125_63
private def pr53_13_3i : List AQInterval := [⟨1, 360, 2, 6911590, 7377853, 252272754326, 250512537351, 0⟩, ⟨0, 371, 2, 7377854, 8400000, 20699409086, 19301380409, 0⟩]
private theorem pr53_13_3ok : Graded 53 13 3 :=
  ⟨2, pr53_13_3, pr53_13_3i, by decide +kernel⟩

private def pr54_13_3 : Nat → Ticket 54 13 3
  | _ => entry 2733 c395_123_60 c341_110_57
private def pr54_13_3i : List AQInterval := [⟨0, 365, 2, 7042661, 7695049, 86344309087, 84923961144, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_3ok : Graded 54 13 3 :=
  ⟨1, pr54_13_3, pr54_13_3i, by decide +kernel⟩

private def pr55_13_3 : Nat → Ticket 55 13 3
  | _ => entry 514 c378_136_64 c323_123_61
private def pr55_13_3i : List AQInterval := [⟨0, 362, 2, 7173732, 8400000, 64185935380, 62594379315, 0⟩]
private theorem pr55_13_3ok : Graded 55 13 3 :=
  ⟨1, pr55_13_3, pr55_13_3i, by decide +kernel⟩

private def pr56_13_3 : Nat → Ticket 56 13 3
  | _ => entry 530 c394_136_64 c338_123_61
private def pr56_13_3i : List AQInterval := [⟨0, 375, 2, 7304803, 8400000, 168036992644, 166296081906, 0⟩]
private theorem pr56_13_3ok : Graded 56 13 3 :=
  ⟨1, pr56_13_3, pr56_13_3i, by decide +kernel⟩

private def pr57_13_3 : Nat → Ticket 57 13 3
  | _ => entry 498 c375_123_60 c318_110_57
private def pr57_13_3i : List AQInterval := [⟨0, 365, 2, 7435874, 8400000, 0, 0, 0⟩]
private theorem pr57_13_3ok : Graded 57 13 3 :=
  ⟨1, pr57_13_3, pr57_13_3i, by decide +kernel⟩

private def pr58_13_3 : Nat → Ticket 58 13 3
  | _ => entry 493 c370_123_60 c312_110_57
private def pr58_13_3i : List AQInterval := [⟨0, 362, 2, 7566945, 8400000, 0, 0, 0⟩]
private theorem pr58_13_3ok : Graded 58 13 3 :=
  ⟨1, pr58_13_3, pr58_13_3i, by decide +kernel⟩

private def pr59_13_3 : Nat → Ticket 59 13 3
  | _ => entry 518 c395_123_60 c336_110_57
private def pr59_13_3i : List AQInterval := [⟨0, 378, 2, 7698016, 8400000, 0, 0, 0⟩]
private theorem pr59_13_3ok : Graded 59 13 3 :=
  ⟨1, pr59_13_3, pr59_13_3i, by decide +kernel⟩

private def pr60_13_3 : Nat → Ticket 60 13 3
  | _ => entry 518 c395_123_60 c335_110_57
private def pr60_13_3i : List AQInterval := [⟨0, 379, 2, 7829087, 8400000, 0, 0, 0⟩]
private theorem pr60_13_3ok : Graded 60 13 3 :=
  ⟨1, pr60_13_3, pr60_13_3i, by decide +kernel⟩

theorem group_13_3 (d : Nat) (h1 : 10 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 3) : Graded d 13 3 := by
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
  | 10 => exact pr10_13_3ok
  | 11 => exact pr11_13_3ok
  | 12 => exact pr12_13_3ok
  | 13 => exact pr13_13_3ok
  | 14 => exact pr14_13_3ok
  | 15 => exact pr15_13_3ok
  | 16 => exact pr16_13_3ok
  | 17 => exact pr17_13_3ok
  | 18 => exact pr18_13_3ok
  | 19 => exact pr19_13_3ok
  | 20 => exact pr20_13_3ok
  | 21 => exact pr21_13_3ok
  | 22 => exact pr22_13_3ok
  | 23 => exact pr23_13_3ok
  | 24 => exact pr24_13_3ok
  | 25 => exact pr25_13_3ok
  | 26 => exact pr26_13_3ok
  | 27 => exact pr27_13_3ok
  | 28 => exact pr28_13_3ok
  | 29 => exact pr29_13_3ok
  | 30 => exact pr30_13_3ok
  | 31 => exact pr31_13_3ok
  | 32 => exact pr32_13_3ok
  | 33 => exact pr33_13_3ok
  | 34 => exact pr34_13_3ok
  | 35 => exact pr35_13_3ok
  | 36 => exact pr36_13_3ok
  | 37 => exact pr37_13_3ok
  | 38 => exact pr38_13_3ok
  | 39 => exact pr39_13_3ok
  | 40 => exact pr40_13_3ok
  | 41 => exact pr41_13_3ok
  | 42 => exact pr42_13_3ok
  | 43 => exact pr43_13_3ok
  | 44 => exact pr44_13_3ok
  | 45 => exact pr45_13_3ok
  | 46 => exact pr46_13_3ok
  | 47 => exact pr47_13_3ok
  | 48 => exact pr48_13_3ok
  | 49 => exact pr49_13_3ok
  | 50 => exact pr50_13_3ok
  | 51 => exact pr51_13_3ok
  | 52 => exact pr52_13_3ok
  | 53 => exact pr53_13_3ok
  | 54 => exact pr54_13_3ok
  | 55 => exact pr55_13_3ok
  | 56 => exact pr56_13_3ok
  | 57 => exact pr57_13_3ok
  | 58 => exact pr58_13_3ok
  | 59 => exact pr59_13_3ok
  | 60 => exact pr60_13_3ok
  | _ + 61 => omega

end
end Koala7049
