import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_14_6 : Nat → Ticket 8 14 6
  | 0 => entry 586 c450_136_64 c442_122_58
  | 1 => entry 4761 c395_123_60 c387_109_54
  | _ => entry 7114 c450_136_64 c442_122_58
private def pr8_14_6i : List AQInterval := [⟨0, 358, 4, 1009955, 1669319, 3272297031, 0, 0⟩, ⟨1, 313, 3, 1669320, 2407130, 176767749625, 171944375612, 0⟩, ⟨2, 366, 3, 2407131, 3875929, 277443687960, 271277800743, 0⟩, ⟨2, 331, 0, 3875930, 8400000, 0, 0, 0⟩]
private theorem pr8_14_6ok : Graded 8 14 6 :=
  ⟨3, pr8_14_6, pr8_14_6i, by decide +kernel⟩

private def pr9_14_6 : Nat → Ticket 9 14 6
  | 0 => entry 586 c450_136_64 c441_122_58
  | 1 => entry 4234 c435_123_60 c426_109_54
  | _ => entry 9702 c432_136_64 c423_122_58
private def pr9_14_6i : List AQInterval := [⟨0, 361, 4, 1141026, 1796348, 0, 0, 0⟩, ⟨1, 346, 3, 1796349, 2747279, 124681047541, 120624533064, 0⟩, ⟨2, 358, 3, 2747280, 4730287, 90021285739, 85593377875, 0⟩, ⟨2, 317, 0, 4730288, 8400000, 0, 0, 0⟩]
private theorem pr9_14_6ok : Graded 9 14 6 :=
  ⟨3, pr9_14_6, pr9_14_6i, by decide +kernel⟩

private def pr10_14_6 : Nat → Ticket 10 14 6
  | 0 => entry 586 c450_136_64 c440_122_58
  | 1 => entry 4234 c435_123_60 c425_109_54
  | _ => entry 9702 c432_136_64 c422_122_58
private def pr10_14_6i : List AQInterval := [⟨0, 364, 4, 1272097, 1914747, 0, 0, 0⟩, ⟨1, 348, 3, 1914748, 2871206, 96394900094, 92586897209, 0⟩, ⟨2, 360, 3, 2871207, 4856094, 51420709162, 47238138225, 0⟩, ⟨2, 317, 0, 4856095, 8400000, 0, 0, 0⟩]
private theorem pr10_14_6ok : Graded 10 14 6 :=
  ⟨3, pr10_14_6, pr10_14_6i, by decide +kernel⟩

private def pr11_14_6 : Nat → Ticket 11 14 6
  | 0 => entry 558 c435_123_60 c424_109_54
  | 1 => entry 6088 c412_123_60 c401_109_54
  | 2 => entry 9702 c432_136_64 c421_122_58
  | _ => entry 14553 c432_136_64 c421_122_58
private def pr11_14_6i : List AQInterval := [⟨0, 348, 3, 1403168, 2076761, 311428735207, 299515361215, 0⟩, ⟨1, 332, 3, 2076762, 3171660, 45493653415, 41871586897, 0⟩, ⟨2, 366, 3, 3171661, 5226606, 0, 0, 0⟩, ⟨3, 317, 0, 5226607, 8400000, 0, 0, 0⟩]
private theorem pr11_14_6ok : Graded 11 14 6 :=
  ⟨4, pr11_14_6, pr11_14_6i, by decide +kernel⟩

private def pr12_14_6 : Nat → Ticket 12 14 6
  | 0 => entry 573 c450_123_60 c438_109_54
  | 1 => entry 5270 c450_123_60 c438_109_54
  | 2 => entry 9181 c450_123_60 c438_109_54
  | _ => entry 9820 c342_123_60 c330_109_54
private def pr12_14_6i : List AQInterval := [⟨0, 361, 3, 1534239, 2307528, 261246203704, 253900723267, 0⟩, ⟨1, 364, 3, 2307529, 3386718, 8623341224, 18351006398, 0⟩, ⟨2, 382, 3, 3386719, 5005730, 0, 0, 0⟩, ⟨3, 251, 0, 5005731, 8400000, 0, 0, 0⟩]
private theorem pr12_14_6ok : Graded 12 14 6 :=
  ⟨4, pr12_14_6, pr12_14_6i, by decide +kernel⟩

private def pr13_14_6 : Nat → Ticket 13 14 6
  | 0 => entry 558 c435_123_60 c422_109_54
  | 1 => entry 6351 c435_123_60 c422_109_54
  | 2 => entry 9132 c412_123_60 c399_109_54
  | _ => entry 14553 c432_136_64 c419_122_58
private def pr13_14_6i : List AQInterval := [⟨0, 352, 3, 1665310, 2437195, 205757976595, 199719718344, 0⟩, ⟨1, 355, 3, 2437196, 3647860, 0, 0, 0⟩, ⟨2, 338, 2, 3647861, 6525798, 433195942713, 429868001227, 0⟩, ⟨3, 317, 0, 6525799, 8400000, 0, 0, 0⟩]
private theorem pr13_14_6ok : Graded 13 14 6 :=
  ⟨4, pr13_14_6, pr13_14_6i, by decide +kernel⟩

private def pr14_14_6 : Nat → Ticket 14 14 6
  | 0 => entry 535 c412_123_60 c398_109_54
  | 1 => entry 6088 c412_123_60 c398_109_54
  | _ => entry 10144 c450_144_69 c436_130_63
private def pr14_14_6i : List AQInterval := [⟨0, 338, 3, 1796381, 2545368, 169523933551, 164439255261, 0⟩, ⟨1, 340, 3, 2545369, 3626567, 0, 0, 0⟩, ⟨2, 386, 3, 3626568, 5786885, 0, 0, 0⟩, ⟨2, 331, 0, 5786886, 8400000, 0, 0, 0⟩]
private theorem pr14_14_6ok : Graded 14 14 6 :=
  ⟨3, pr14_14_6, pr14_14_6i, by decide +kernel⟩

private def pr15_14_6 : Nat → Ticket 15 14 6
  | 0 => entry 518 c395_123_60 c380_109_54
  | 1 => entry 4761 c395_123_60 c380_109_54
  | 2 => entry 7114 c450_136_64 c435_122_58
  | _ => entry 9390 c450_136_64 c435_122_58
private def pr15_14_6i : List AQInterval := [⟨0, 327, 3, 1927452, 2561101, 141476995102, 136270512878, 0⟩, ⟨1, 328, 3, 2561102, 3352870, 0, 0, 0⟩, ⟨2, 382, 3, 3352871, 4896577, 0, 0, 0⟩, ⟨3, 331, 0, 4896578, 8400000, 2146662904049, 2145766136879, 0⟩]
private theorem pr15_14_6ok : Graded 15 14 6 :=
  ⟨4, pr15_14_6, pr15_14_6i, by decide +kernel⟩

private def pr16_14_6 : Nat → Ticket 16 14 6
  | 0 => entry 535 c412_123_60 c396_109_54
  | 1 => entry 6468 c432_136_64 c416_122_58
  | _ => entry 10144 c450_144_69 c434_130_63
private def pr16_14_6i : List AQInterval := [⟨0, 342, 3, 2058523, 2822281, 95938779984, 91722395322, 0⟩, ⟨1, 359, 3, 2822282, 3874867, 227208680363, 220278498413, 0⟩, ⟨2, 390, 3, 3874868, 5960886, 0, 0, 0⟩, ⟨2, 331, 0, 5960887, 8400000, 0, 0, 0⟩]
private theorem pr16_14_6ok : Graded 16 14 6 :=
  ⟨3, pr16_14_6, pr16_14_6i, by decide +kernel⟩

private def pr17_14_6 : Nat → Ticket 17 14 6
  | 0 => entry 535 c412_123_60 c395_109_54
  | 1 => entry 6468 c432_136_64 c415_122_58
  | _ => entry 10144 c450_144_69 c433_130_63
private def pr17_14_6i : List AQInterval := [⟨0, 344, 3, 2189594, 2948509, 63780420707, 59910250382, 0⟩, ⟨1, 361, 3, 2948510, 4033228, 170344897405, 164253699248, 0⟩, ⟨2, 393, 3, 4033229, 6101149, 0, 0, 0⟩, ⟨2, 331, 0, 6101150, 8400000, 0, 0, 0⟩]
private theorem pr17_14_6ok : Graded 17 14 6 :=
  ⟨3, pr17_14_6, pr17_14_6i, by decide +kernel⟩

private def pr18_14_6 : Nat → Ticket 18 14 6
  | 0 => entry 518 c395_123_60 c377_109_54
  | 1 => entry 4084 c450_136_64 c432_122_58
  | 2 => entry 7211 c450_144_69 c432_130_63
  | _ => entry 12394 c450_136_64 c432_122_58
private def pr18_14_6i : List AQInterval := [⟨0, 333, 3, 2320665, 2962337, 43713845605, 38303475411, 0⟩, ⟨1, 376, 3, 2962338, 3734844, 219135698488, 212063984789, 0⟩, ⟨2, 388, 3, 3734845, 5269290, 19009669040, 14059314755, 0⟩, ⟨3, 326, 0, 5269291, 8400000, 2071016720883, 2070212998340, 0⟩]
private theorem pr18_14_6ok : Graded 18 14 6 :=
  ⟨4, pr18_14_6, pr18_14_6i, by decide +kernel⟩

private def pr19_14_6 : Nat → Ticket 19 14 6
  | 0 => entry 558 c435_123_60 c416_109_54
  | 1 => entry 6468 c432_136_64 c413_122_58
  | 2 => entry 9132 c412_123_60 c393_109_54
  | _ => entry 14553 c432_136_64 c413_122_58
private def pr19_14_6i : List AQInterval := [⟨0, 366, 3, 2451736, 3310812, 23533670455, 20249268596, 0⟩, ⟨1, 368, 3, 3310813, 4535619, 38515570685, 34219247993, 0⟩, ⟨2, 348, 2, 4535620, 7533172, 259888983316, 257242820428, 0⟩, ⟨3, 317, 0, 7533173, 8400000, 0, 0, 0⟩]
private theorem pr19_14_6ok : Graded 19 14 6 :=
  ⟨4, pr19_14_6, pr19_14_6i, by decide +kernel⟩

private def pr20_14_6 : Nat → Ticket 20 14 6
  | 0 => entry 578 c450_128_63 c430_114_57
  | 1 => entry 5311 c450_128_63 c430_114_57
  | 2 => entry 7751 c356_128_63 c336_114_57
  | _ => entry 10231 c356_128_63 c336_114_57
private def pr20_14_6i : List AQInterval := [⟨0, 379, 3, 2582807, 3398023, 132009492794, 126685479285, 0⟩, ⟨1, 383, 3, 3398024, 4409942, 0, 0, 0⟩, ⟨2, 306, 2, 4409943, 6609512, 283623723157, 278317528070, 0⟩, ⟨3, 262, 0, 6609513, 8400000, 0, 0, 0⟩]
private theorem pr20_14_6ok : Graded 20 14 6 :=
  ⟨4, pr20_14_6, pr20_14_6i, by decide +kernel⟩

private def pr21_14_6 : Nat → Ticket 21 14 6
  | 0 => entry 573 c450_123_60 c429_109_54
  | 1 => entry 5270 c450_123_60 c429_109_54
  | 2 => entry 7788 c363_123_60 c342_109_54
  | _ => entry 12962 c342_123_60 c321_109_54
private def pr21_14_6i : List AQInterval := [⟨0, 381, 3, 2713878, 3547700, 11727106340, 9122072729, 0⟩, ⟨1, 385, 3, 3547701, 4356644, 0, 0, 0⟩, ⟨2, 310, 2, 4356645, 6555501, 235466311520, 231931948242, 0⟩, ⟨3, 251, 0, 6555502, 8400000, 0, 0, 0⟩]
private theorem pr21_14_6ok : Graded 21 14 6 :=
  ⟨4, pr21_14_6, pr21_14_6i, by decide +kernel⟩

private def pr22_14_6 : Nat → Ticket 22 14 6
  | 0 => entry 573 c450_123_60 c428_109_54
  | 1 => entry 5270 c450_123_60 c428_109_54
  | 2 => entry 7619 c353_123_60 c331_109_54
  | _ => entry 9820 c342_123_60 c320_109_54
private def pr22_14_6i : List AQInterval := [⟨0, 383, 3, 2844949, 3650198, 0, 0, 0⟩, ⟨1, 387, 3, 3650199, 4420449, 0, 0, 0⟩, ⟨2, 303, 2, 4420450, 6577676, 180382491652, 177652693474, 0⟩, ⟨3, 251, 0, 6577677, 8400000, 0, 0, 0⟩]
private theorem pr22_14_6ok : Graded 22 14 6 :=
  ⟨4, pr22_14_6, pr22_14_6i, by decide +kernel⟩

private def pr23_14_6 : Nat → Ticket 23 14 6
  | 0 => entry 573 c450_123_60 c427_109_54
  | 1 => entry 5270 c450_123_60 c427_109_54
  | 2 => entry 7619 c353_123_60 c330_109_54
  | _ => entry 9820 c342_123_60 c319_109_54
private def pr23_14_6i : List AQInterval := [⟨0, 385, 3, 2976020, 3747215, 0, 0, 0⟩, ⟨1, 388, 3, 3747216, 4435308, 0, 0, 0⟩, ⟨2, 303, 2, 4435309, 6459708, 204799423155, 201351925447, 0⟩, ⟨3, 251, 0, 6459709, 8400000, 0, 0, 0⟩]
private theorem pr23_14_6ok : Graded 23 14 6 :=
  ⟨4, pr23_14_6, pr23_14_6i, by decide +kernel⟩

private def pr24_14_6 : Nat → Ticket 24 14 6
  | 0 => entry 586 c450_136_64 c426_122_58
  | 1 => entry 4084 c450_136_64 c426_122_58
  | _ => entry 7114 c450_136_64 c426_122_58
private def pr24_14_6i : List AQInterval := [⟨0, 388, 3, 3107091, 3733720, 281875785889, 268675784336, 0⟩, ⟨1, 389, 3, 3733721, 4564879, 0, 0, 0⟩, ⟨2, 403, 3, 4564880, 5790933, 0, 0, 0⟩, ⟨2, 395, 2, 5790934, 8400000, 409480676761, 405895634666, 0⟩]
private theorem pr24_14_6ok : Graded 24 14 6 :=
  ⟨3, pr24_14_6, pr24_14_6i, by decide +kernel⟩

private def pr25_14_6 : Nat → Ticket 25 14 6
  | 0 => entry 586 c450_136_64 c425_122_58
  | 1 => entry 5390 c450_136_64 c425_122_58
  | _ => entry 7114 c450_136_64 c425_122_58
private def pr25_14_6i : List AQInterval := [⟨0, 390, 3, 3238162, 3928077, 212243251984, 204125124761, 0⟩, ⟨1, 391, 3, 3928078, 4874353, 0, 0, 0⟩, ⟨2, 409, 3, 4874354, 6030591, 0, 0, 0⟩, ⟨2, 398, 2, 6030592, 8400000, 337957290544, 334926727309, 0⟩]
private theorem pr25_14_6ok : Graded 25 14 6 :=
  ⟨3, pr25_14_6, pr25_14_6i, by decide +kernel⟩

private def pr26_14_6 : Nat → Ticket 26 14 6
  | 0 => entry 586 c450_136_64 c424_122_58
  | 1 => entry 4084 c450_136_64 c424_122_58
  | _ => entry 7114 c450_136_64 c424_122_58
private def pr26_14_6i : List AQInterval := [⟨0, 392, 3, 3369233, 4086614, 157508860775, 150534683932, 0⟩, ⟨1, 396, 3, 4086615, 4940259, 0, 0, 0⟩, ⟨2, 410, 3, 4940260, 6042228, 0, 0, 0⟩, ⟨2, 398, 2, 6042229, 8400000, 385380144061, 381889684773, 0⟩]
private theorem pr26_14_6ok : Graded 26 14 6 :=
  ⟨3, pr26_14_6, pr26_14_6i, by decide +kernel⟩

private def pr27_14_6 : Nat → Ticket 27 14 6
  | 0 => entry 586 c450_136_64 c423_122_58
  | 1 => entry 5390 c450_136_64 c423_122_58
  | _ => entry 7114 c450_136_64 c423_122_58
private def pr27_14_6i : List AQInterval := [⟨0, 394, 3, 3500304, 4225273, 111628522075, 106379579812, 0⟩, ⟨1, 396, 3, 4225274, 5103956, 0, 0, 0⟩, ⟨2, 413, 3, 5103957, 6132111, 0, 0, 0⟩, ⟨2, 399, 2, 6132112, 8400000, 391624496650, 387484027620, 0⟩]
private theorem pr27_14_6ok : Graded 27 14 6 :=
  ⟨3, pr27_14_6, pr27_14_6i, by decide +kernel⟩

private def pr28_14_6 : Nat → Ticket 28 14 6
  | 0 => entry 586 c450_136_64 c422_122_58
  | 1 => entry 5390 c450_136_64 c422_122_58
  | _ => entry 7114 c450_136_64 c422_122_58
private def pr28_14_6i : List AQInterval := [⟨0, 396, 3, 3631375, 4354112, 70477466389, 65672955587, 0⟩, ⟨1, 398, 3, 4354113, 5183438, 0, 0, 0⟩, ⟨2, 414, 3, 5183439, 6136376, 0, 0, 0⟩, ⟨2, 398, 2, 6136377, 8400000, 396004093732, 391251285749, 0⟩]
private theorem pr28_14_6ok : Graded 28 14 6 :=
  ⟨3, pr28_14_6, pr28_14_6i, by decide +kernel⟩

private def pr29_14_6 : Nat → Ticket 29 14 6
  | 0 => entry 586 c450_136_64 c421_122_58
  | 1 => entry 5541 c345_112_54 c316_98_48
  | _ => entry 9390 c450_136_64 c421_122_58
private def pr29_14_6i : List AQInterval := [⟨0, 399, 3, 3762446, 4531222, 37655514262, 33229722942, 0⟩, ⟨1, 299, 2, 4531223, 5896020, 82327952853, 80341950918, 0⟩, ⟨2, 391, 2, 5896021, 8400000, 413042665848, 408021917924, 0⟩]
private theorem pr29_14_6ok : Graded 29 14 6 :=
  ⟨3, pr29_14_6, pr29_14_6i, by decide +kernel⟩

private def pr30_14_6 : Nat → Ticket 30 14 6
  | 0 => entry 586 c450_136_64 c420_122_58
  | 1 => entry 5541 c345_112_54 c315_98_48
  | _ => entry 9390 c450_136_64 c420_122_58
private def pr30_14_6i : List AQInterval := [⟨0, 401, 3, 3893517, 4648925, 1377586108, 0, 0⟩, ⟨1, 300, 2, 4648926, 6024871, 57318349309, 55553213089, 0⟩, ⟨2, 393, 2, 6024872, 8400000, 403170347841, 397119683334, 0⟩]
private theorem pr30_14_6ok : Graded 30 14 6 :=
  ⟨3, pr30_14_6, pr30_14_6i, by decide +kernel⟩

private def pr31_14_6 : Nat → Ticket 31 14 6
  | 0 => entry 586 c450_136_64 c419_122_58
  | 1 => entry 5541 c345_112_54 c314_98_48
  | _ => entry 9390 c450_136_64 c419_122_58
private def pr31_14_6i : List AQInterval := [⟨0, 403, 3, 4024588, 4750680, 0, 0, 0⟩, ⟨1, 301, 2, 4750681, 6123118, 40960782176, 39332405752, 0⟩, ⟨2, 394, 2, 6123119, 8400000, 379634968632, 374106664957, 0⟩]
private theorem pr31_14_6ok : Graded 31 14 6 :=
  ⟨3, pr31_14_6, pr31_14_6i, by decide +kernel⟩

private def pr32_14_6 : Nat → Ticket 32 14 6
  | 0 => entry 586 c450_136_64 c418_122_58
  | 1 => entry 5541 c345_112_54 c313_98_48
  | _ => entry 9390 c450_136_64 c418_122_58
private def pr32_14_6i : List AQInterval := [⟨0, 405, 3, 4155659, 4845256, 0, 0, 0⟩, ⟨1, 302, 2, 4845257, 6206228, 28802740643, 27039313582, 0⟩, ⟨2, 395, 2, 6206229, 8400000, 373707372189, 367833008371, 0⟩]
private theorem pr32_14_6ok : Graded 32 14 6 :=
  ⟨3, pr32_14_6, pr32_14_6i, by decide +kernel⟩

private def pr33_14_6 : Nat → Ticket 33 14 6
  | 0 => entry 594 c450_144_69 c417_130_63
  | 1 => entry 5541 c345_112_54 c312_98_48
  | _ => entry 7114 c450_136_64 c417_122_58
private def pr33_14_6i : List AQInterval := [⟨0, 407, 3, 4286730, 4969175, 59306635162, 53831408920, 0⟩, ⟨1, 303, 2, 4969176, 6314219, 6910952571, 5330354578, 0⟩, ⟨2, 397, 2, 6314220, 8400000, 387893193354, 379712711300, 0⟩]
private theorem pr33_14_6ok : Graded 33 14 6 :=
  ⟨3, pr33_14_6, pr33_14_6i, by decide +kernel⟩

private def pr34_14_6 : Nat → Ticket 34 14 6
  | 0 => entry 594 c450_144_69 c416_130_63
  | 1 => entry 5541 c345_112_54 c311_98_48
  | _ => entry 7114 c450_136_64 c416_122_58
private def pr34_14_6i : List AQInterval := [⟨0, 410, 3, 4417801, 5150358, 19499081946, 14539896246, 0⟩, ⟨1, 305, 2, 5150359, 6466072, 0, 0, 0⟩, ⟨2, 400, 2, 6466073, 8400000, 426126693337, 411740862892, 0⟩]
private theorem pr34_14_6ok : Graded 34 14 6 :=
  ⟨3, pr34_14_6, pr34_14_6i, by decide +kernel⟩

private def pr35_14_6 : Nat → Ticket 35 14 6
  | 0 => entry 594 c450_144_69 c415_130_63
  | 1 => entry 4509 c450_144_69 c415_130_63
  | _ => entry 8776 c391_123_60 c356_109_54
private def pr35_14_6i : List AQInterval := [⟨0, 412, 3, 4548872, 5261227, 0, 0, 0⟩, ⟨1, 415, 3, 5261228, 5896296, 0, 0, 0⟩, ⟨2, 347, 2, 5896297, 8400000, 6441776056, 4466148603, 0⟩]
private theorem pr35_14_6ok : Graded 35 14 6 :=
  ⟨3, pr35_14_6, pr35_14_6i, by decide +kernel⟩

private def pr36_14_6 : Nat → Ticket 36 14 6
  | 0 => entry 594 c450_144_69 c414_130_63
  | 1 => entry 5541 c345_112_54 c309_98_48
  | _ => entry 7114 c450_136_64 c414_122_58
private def pr36_14_6i : List AQInterval := [⟨0, 414, 3, 4679943, 5360364, 0, 0, 0⟩, ⟨1, 307, 2, 5360365, 6553634, 0, 0, 0⟩, ⟨2, 400, 2, 6553635, 8400000, 356746331657, 350386706983, 0⟩]
private theorem pr36_14_6ok : Graded 36 14 6 :=
  ⟨3, pr36_14_6, pr36_14_6i, by decide +kernel⟩

private def pr37_14_6 : Nat → Ticket 37 14 6
  | 0 => entry 594 c450_144_69 c413_130_63
  | 1 => entry 5541 c345_112_54 c308_98_48
  | _ => entry 7114 c450_136_64 c413_122_58
private def pr37_14_6i : List AQInterval := [⟨0, 416, 3, 4811014, 5452639, 0, 0, 0⟩, ⟨1, 308, 2, 5452640, 6594512, 0, 0, 0⟩, ⟨2, 400, 2, 6594513, 8400000, 342876460087, 336167637603, 0⟩]
private theorem pr37_14_6ok : Graded 37 14 6 :=
  ⟨3, pr37_14_6, pr37_14_6i, by decide +kernel⟩

private def pr38_14_6 : Nat → Ticket 38 14 6
  | 0 => entry 594 c450_144_69 c412_130_63
  | 1 => entry 5541 c345_112_54 c307_98_48
  | _ => entry 7114 c450_136_64 c412_122_58
private def pr38_14_6i : List AQInterval := [⟨0, 418, 3, 4942085, 5534848, 0, 0, 0⟩, ⟨1, 309, 2, 5534849, 6632678, 0, 0, 0⟩, ⟨2, 400, 2, 6632679, 8400000, 333758139590, 326646691405, 0⟩]
private theorem pr38_14_6ok : Graded 38 14 6 :=
  ⟨3, pr38_14_6, pr38_14_6i, by decide +kernel⟩

private def pr39_14_6 : Nat → Ticket 39 14 6
  | 0 => entry 594 c450_144_69 c411_130_63
  | 1 => entry 4198 c345_112_54 c306_98_48
  | _ => entry 4761 c395_123_60 c356_109_54
private def pr39_14_6i : List AQInterval := [⟨0, 421, 3, 5073156, 5647346, 0, 0, 0⟩, ⟨1, 312, 2, 5647347, 6566068, 0, 0, 0⟩, ⟨2, 363, 2, 6566069, 8400000, 0, 0, 0⟩]
private theorem pr39_14_6ok : Graded 39 14 6 :=
  ⟨3, pr39_14_6, pr39_14_6i, by decide +kernel⟩

private def pr40_14_6 : Nat → Ticket 40 14 6
  | 0 => entry 594 c450_144_69 c410_130_63
  | 1 => entry 5328 c356_112_54 c316_98_48
  | _ => entry 6468 c432_136_64 c392_122_58
private def pr40_14_6i : List AQInterval := [⟨0, 423, 3, 5204227, 5711028, 0, 0, 0⟩, ⟨1, 320, 2, 5711029, 6834626, 0, 0, 0⟩, ⟨2, 393, 2, 6834627, 8400000, 278702533171, 272432236723, 0⟩]
private theorem pr40_14_6ok : Graded 40 14 6 :=
  ⟨3, pr40_14_6, pr40_14_6i, by decide +kernel⟩

private def pr41_14_6 : Nat → Ticket 41 14 6
  | 0 => entry 594 c450_144_69 c409_130_63
  | 1 => entry 3780 c375_123_60 c334_109_54
  | _ => entry 6468 c432_136_64 c391_122_58
private def pr41_14_6i : List AQInterval := [⟨0, 425, 3, 5335298, 5763482, 0, 0, 0⟩, ⟨1, 336, 2, 5763483, 6742574, 128003407214, 123280041665, 0⟩, ⟨2, 390, 2, 6742575, 8400000, 264710033683, 259268013162, 0⟩]
private theorem pr41_14_6ok : Graded 41 14 6 :=
  ⟨3, pr41_14_6, pr41_14_6i, by decide +kernel⟩

private def pr42_14_6 : Nat → Ticket 42 14 6
  | 0 => entry 468 c356_112_54 c314_98_48
  | 1 => entry 5851 c391_123_60 c349_109_54
  | _ => entry 6468 c432_136_64 c390_122_58
private def pr42_14_6i : List AQInterval := [⟨0, 328, 2, 5466369, 6178028, 63185809215, 60860392430, 0⟩, ⟨1, 351, 2, 6178029, 7820408, 38624319461, 36233640974, 0⟩, ⟨2, 404, 2, 7820409, 8400000, 0, 0, 0⟩]
private theorem pr42_14_6ok : Graded 42 14 6 :=
  ⟨3, pr42_14_6, pr42_14_6i, by decide +kernel⟩

private def pr43_14_6 : Nat → Ticket 43 14 6
  | 0 => entry 594 c450_144_69 c407_130_63
  | 1 => entry 3645 c357_123_60 c314_109_54
  | _ => entry 6270 c415_136_64 c372_122_58
private def pr43_14_6i : List AQInterval := [⟨0, 429, 3, 5597440, 5795210, 0, 0, 0⟩, ⟨1, 322, 2, 5795211, 6555708, 73746896158, 71247765223, 0⟩, ⟨2, 374, 2, 6555709, 8400000, 224166854285, 219435239970, 0⟩]
private theorem pr43_14_6ok : Graded 43 14 6 :=
  ⟨3, pr43_14_6, pr43_14_6i, by decide +kernel⟩

private def pr44_14_6 : Nat → Ticket 44 14 6
  | 0 => entry 468 c356_112_54 c312_98_48
  | 1 => entry 5851 c391_123_60 c347_109_54
  | _ => entry 6468 c432_136_64 c388_122_58
private def pr44_14_6i : List AQInterval := [⟨0, 331, 2, 5728511, 6512059, 17978767975, 16113921389, 0⟩, ⟨1, 355, 2, 6512060, 8167917, 0, 0, 0⟩, ⟨2, 408, 2, 8167918, 8400000, 0, 0, 0⟩]
private theorem pr44_14_6ok : Graded 44 14 6 :=
  ⟨3, pr44_14_6, pr44_14_6i, by decide +kernel⟩

private def pr45_14_6 : Nat → Ticket 45 14 6
  | 0 => entry 480 c357_123_60 c312_109_54
  | _ => entry 6034 c394_136_64 c349_122_58
private def pr45_14_6i : List AQInterval := [⟨0, 332, 2, 5859582, 6606784, 108269751282, 104906730296, 0⟩, ⟨1, 358, 2, 6606785, 8400000, 69506442036, 66745875114, 0⟩]
private theorem pr45_14_6ok : Graded 45 14 6 :=
  ⟨2, pr45_14_6, pr45_14_6i, by decide +kernel⟩

private def pr46_14_6 : Nat → Ticket 46 14 6
  | 0 => entry 457 c345_112_54 c299_98_48
  | 1 => entry 4761 c395_123_60 c349_109_54
  | _ => entry 5390 c450_136_64 c404_122_58
private def pr46_14_6i : List AQInterval := [⟨0, 324, 2, 5990653, 6542310, 0, 0, 0⟩, ⟨1, 358, 2, 6542311, 7871437, 2336657370, 283503187, 0⟩, ⟨2, 418, 2, 7871438, 8400000, 72148204202, 68855295133, 0⟩]
private theorem pr46_14_6ok : Graded 46 14 6 :=
  ⟨3, pr46_14_6, pr46_14_6i, by decide +kernel⟩

private def pr47_14_6 : Nat → Ticket 47 14 6
  | 0 => entry 498 c375_123_60 c328_109_54
  | _ => entry 6088 c412_123_60 c365_109_54
private def pr47_14_6i : List AQInterval := [⟨0, 347, 2, 6121724, 6858605, 106919126261, 102299315275, 0⟩, ⟨1, 374, 2, 6858606, 8400000, 5347483723, 3190700831, 0⟩]
private theorem pr47_14_6ok : Graded 47 14 6 :=
  ⟨2, pr47_14_6, pr47_14_6i, by decide +kernel⟩

private def pr48_14_6 : Nat → Ticket 48 14 6
  | 0 => entry 484 c356_128_63 c308_114_57
  | _ => entry 5872 c356_128_63 c308_114_57
private def pr48_14_6i : List AQInterval := [⟨0, 336, 2, 6252795, 7225899, 43698829837, 41083508270, 0⟩, ⟨1, 337, 2, 7225900, 8400000, 0, 0, 0⟩]
private theorem pr48_14_6ok : Graded 48 14 6 :=
  ⟨2, pr48_14_6, pr48_14_6i, by decide +kernel⟩

private def pr49_14_6 : Nat → Ticket 49 14 6
  | 0 => entry 486 c363_123_60 c314_109_54
  | _ => entry 5900 c363_123_60 c314_109_54
private def pr49_14_6i : List AQInterval := [⟨0, 343, 2, 6383866, 7384479, 1342140021, 0, 0⟩, ⟨1, 344, 2, 7384480, 8400000, 0, 0, 0⟩]
private theorem pr49_14_6ok : Graded 49 14 6 :=
  ⟨2, pr49_14_6, pr49_14_6i, by decide +kernel⟩

private def pr50_14_6 : Nat → Ticket 50 14 6
  | 0 => entry 495 c367_128_63 c317_114_57
  | _ => entry 3371 c356_128_63 c306_114_57
private def pr50_14_6i : List AQInterval := [⟨0, 347, 2, 6514937, 7565781, 20327270058, 17975730338, 0⟩, ⟨1, 346, 2, 7565782, 8400000, 0, 0, 0⟩]
private theorem pr50_14_6ok : Graded 50 14 6 :=
  ⟨2, pr50_14_6, pr50_14_6i, by decide +kernel⟩

private def pr51_14_6 : Nat → Ticket 51 14 6
  | 0 => entry 493 c370_123_60 c319_109_54
  | _ => entry 5900 c363_123_60 c312_109_54
private def pr51_14_6i : List AQInterval := [⟨0, 351, 2, 6646008, 7608039, 0, 0, 0⟩, ⟨1, 347, 2, 7608040, 8400000, 0, 0, 0⟩]
private theorem pr51_14_6ok : Graded 51 14 6 :=
  ⟨2, pr51_14_6, pr51_14_6i, by decide +kernel⟩

private def pr52_14_6 : Nat → Ticket 52 14 6
  | 0 => entry 518 c395_123_60 c343_109_54
  | _ => entry 3607 c395_123_60 c343_109_54
private def pr52_14_6i : List AQInterval := [⟨0, 369, 2, 6777079, 7532014, 62193887114, 59385184275, 0⟩, ⟨1, 372, 2, 7532015, 8400000, 0, 0, 0⟩]
private theorem pr52_14_6ok : Graded 52 14 6 :=
  ⟨2, pr52_14_6, pr52_14_6i, by decide +kernel⟩

private def pr53_14_6 : Nat → Ticket 53 14 6
  | 0 => entry 518 c395_123_60 c342_109_54
  | _ => entry 4084 c450_136_64 c397_122_58
private def pr53_14_6i : List AQInterval := [⟨0, 372, 2, 6908150, 7723251, 56301300178, 53125552987, 0⟩, ⟨1, 413, 2, 7723252, 8400000, 181614612972, 176153459195, 0⟩]
private theorem pr53_14_6ok : Graded 53 14 6 :=
  ⟨2, pr53_14_6, pr53_14_6i, by decide +kernel⟩

private def pr54_14_6 : Nat → Ticket 54 14 6
  | 0 => entry 544 c400_144_69 c346_130_63
  | _ => entry 3793 c400_144_69 c346_130_63
private def pr54_14_6i : List AQInterval := [⟨0, 377, 2, 7039221, 8112473, 245038127404, 235521942957, 0⟩, ⟨1, 384, 2, 8112474, 8400000, 0, 0, 0⟩]
private theorem pr54_14_6ok : Graded 54 14 6 :=
  ⟨2, pr54_14_6, pr54_14_6i, by decide +kernel⟩

private def pr55_14_6 : Nat → Ticket 55 14 6
  | _ => entry 544 c400_144_69 c345_130_63
private def pr55_14_6i : List AQInterval := [⟨0, 379, 2, 7170292, 8400000, 173705446855, 168539107732, 0⟩]
private theorem pr55_14_6ok : Graded 55 14 6 :=
  ⟨1, pr55_14_6, pr55_14_6i, by decide +kernel⟩

private def pr56_14_6 : Nat → Ticket 56 14 6
  | _ => entry 544 c400_144_69 c344_130_63
private def pr56_14_6i : List AQInterval := [⟨0, 377, 2, 7301363, 8400000, 73835417456, 70840189459, 0⟩]
private theorem pr56_14_6ok : Graded 56 14 6 :=
  ⟨1, pr56_14_6, pr56_14_6i, by decide +kernel⟩

private def pr57_14_6 : Nat → Ticket 57 14 6
  | _ => entry 544 c400_144_69 c343_130_63
private def pr57_14_6i : List AQInterval := [⟨0, 377, 2, 7432434, 8400000, 17412067594, 14664804907, 0⟩]
private theorem pr57_14_6ok : Graded 57 14 6 :=
  ⟨1, pr57_14_6, pr57_14_6i, by decide +kernel⟩

private def pr58_14_6 : Nat → Ticket 58 14 6
  | _ => entry 544 c400_144_69 c342_130_63
private def pr58_14_6i : List AQInterval := [⟨0, 378, 2, 7563505, 8400000, 0, 0, 0⟩]
private theorem pr58_14_6ok : Graded 58 14 6 :=
  ⟨1, pr58_14_6, pr58_14_6i, by decide +kernel⟩

private def pr59_14_6 : Nat → Ticket 59 14 6
  | _ => entry 571 c427_144_69 c368_130_63
private def pr59_14_6i : List AQInterval := [⟨0, 399, 2, 7694576, 8400000, 127889347406, 123838157495, 0⟩]
private theorem pr59_14_6ok : Graded 59 14 6 :=
  ⟨1, pr59_14_6, pr59_14_6i, by decide +kernel⟩

private def pr60_14_6 : Nat → Ticket 60 14 6
  | _ => entry 568 c432_136_64 c372_122_58
private def pr60_14_6i : List AQInterval := [⟨0, 404, 2, 7825647, 8400000, 95298739822, 91256100624, 0⟩]
private theorem pr60_14_6ok : Graded 60 14 6 :=
  ⟨1, pr60_14_6, pr60_14_6i, by decide +kernel⟩

theorem group_14_6 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 14 6) : Graded d 14 6 := by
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
  | 8 => exact pr8_14_6ok
  | 9 => exact pr9_14_6ok
  | 10 => exact pr10_14_6ok
  | 11 => exact pr11_14_6ok
  | 12 => exact pr12_14_6ok
  | 13 => exact pr13_14_6ok
  | 14 => exact pr14_14_6ok
  | 15 => exact pr15_14_6ok
  | 16 => exact pr16_14_6ok
  | 17 => exact pr17_14_6ok
  | 18 => exact pr18_14_6ok
  | 19 => exact pr19_14_6ok
  | 20 => exact pr20_14_6ok
  | 21 => exact pr21_14_6ok
  | 22 => exact pr22_14_6ok
  | 23 => exact pr23_14_6ok
  | 24 => exact pr24_14_6ok
  | 25 => exact pr25_14_6ok
  | 26 => exact pr26_14_6ok
  | 27 => exact pr27_14_6ok
  | 28 => exact pr28_14_6ok
  | 29 => exact pr29_14_6ok
  | 30 => exact pr30_14_6ok
  | 31 => exact pr31_14_6ok
  | 32 => exact pr32_14_6ok
  | 33 => exact pr33_14_6ok
  | 34 => exact pr34_14_6ok
  | 35 => exact pr35_14_6ok
  | 36 => exact pr36_14_6ok
  | 37 => exact pr37_14_6ok
  | 38 => exact pr38_14_6ok
  | 39 => exact pr39_14_6ok
  | 40 => exact pr40_14_6ok
  | 41 => exact pr41_14_6ok
  | 42 => exact pr42_14_6ok
  | 43 => exact pr43_14_6ok
  | 44 => exact pr44_14_6ok
  | 45 => exact pr45_14_6ok
  | 46 => exact pr46_14_6ok
  | 47 => exact pr47_14_6ok
  | 48 => exact pr48_14_6ok
  | 49 => exact pr49_14_6ok
  | 50 => exact pr50_14_6ok
  | 51 => exact pr51_14_6ok
  | 52 => exact pr52_14_6ok
  | 53 => exact pr53_14_6ok
  | 54 => exact pr54_14_6ok
  | 55 => exact pr55_14_6ok
  | 56 => exact pr56_14_6ok
  | 57 => exact pr57_14_6ok
  | 58 => exact pr58_14_6ok
  | 59 => exact pr59_14_6ok
  | 60 => exact pr60_14_6ok
  | _ + 61 => omega

end
end Koala7049
