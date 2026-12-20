import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_16_8 : Nat → Ticket 8 16 8
  | 0 => entry 585 c450_135_66 c442_119_58
  | 1 => entry 5386 c450_135_66 c442_119_58
  | 2 => entry 7109 c450_135_66 c442_119_58
  | _ => entry 8180 c375_135_66 c367_119_58
private def pr8_16_8i : List AQInterval := [⟨0, 352, 3, 1002935, 1713539, 355492929883, 346090739020, 0⟩, ⟨1, 354, 3, 1713540, 2754568, 67114845226, 62470324135, 0⟩, ⟨2, 374, 3, 2754569, 4265248, 0, 0, 0⟩, ⟨3, 276, 0, 4265249, 8400000, 0, 0, 0⟩]
private theorem pr8_16_8ok : Graded 8 16 8 :=
  ⟨4, pr8_16_8, pr8_16_8i, by decide +kernel⟩

private def pr9_16_8 : Nat → Ticket 9 16 8
  | 0 => entry 582 c450_132_66 c441_116_58
  | 1 => entry 5352 c450_132_66 c441_116_58
  | 2 => entry 9324 c450_132_66 c441_116_58
  | _ => entry 13918 c367_132_66 c358_116_58
private def pr9_16_8i : List AQInterval := [⟨0, 355, 3, 1134006, 2080750, 159346077910, 151371852137, 0⟩, ⟨1, 361, 3, 2080751, 3217319, 0, 0, 0⟩, ⟨2, 361, 2, 3217320, 6295445, 538448540889, 534811535362, 0⟩, ⟨3, 270, 0, 6295446, 8400000, 0, 0, 0⟩]
private theorem pr9_16_8ok : Graded 9 16 8 :=
  ⟨4, pr9_16_8, pr9_16_8i, by decide +kernel⟩

private def pr10_16_8 : Nat → Ticket 10 16 8
  | 0 => entry 573 c450_123_60 c440_107_52
  | 1 => entry 5270 c450_123_60 c440_107_52
  | 2 => entry 9181 c450_123_60 c440_107_52
  | _ => entry 12962 c342_123_60 c332_107_52
private def pr10_16_8i : List AQInterval := [⟨0, 357, 3, 1265077, 2299708, 0, 0, 0⟩, ⟨1, 365, 3, 2299709, 3183916, 0, 0, 0⟩, ⟨2, 361, 2, 3183917, 6085066, 379223511882, 376050717709, 0⟩, ⟨3, 251, 0, 6085067, 8400000, 0, 0, 0⟩]
private theorem pr10_16_8ok : Graded 10 16 8 :=
  ⟨4, pr10_16_8, pr10_16_8i, by decide +kernel⟩

private def pr11_16_8 : Nat → Ticket 11 16 8
  | 0 => entry 578 c450_128_63 c439_112_55
  | 1 => entry 5311 c450_128_63 c439_112_55
  | 2 => entry 9253 c450_128_63 c439_112_55
  | _ => entry 13504 c356_128_63 c345_112_55
private def pr11_16_8i : List AQInterval := [⟨0, 359, 3, 1396148, 2392927, 23832147567, 20254493533, 0⟩, ⟨1, 367, 3, 2392928, 3429408, 0, 0, 0⟩, ⟨2, 364, 2, 3429409, 6413111, 444995589534, 441459698484, 0⟩, ⟨3, 262, 0, 6413112, 8400000, 0, 0, 0⟩]
private theorem pr11_16_8ok : Graded 11 16 8 :=
  ⟨4, pr11_16_8, pr11_16_8i, by decide +kernel⟩

private def pr12_16_8 : Nat → Ticket 12 16 8
  | 0 => entry 582 c450_132_66 c438_116_58
  | 1 => entry 5352 c450_132_66 c438_116_58
  | 2 => entry 9324 c450_132_66 c438_116_58
  | _ => entry 10544 c367_132_66 c355_116_58
private def pr12_16_8i : List AQInterval := [⟨0, 361, 3, 1527219, 2454685, 93907643132, 81054661421, 0⟩, ⟨1, 367, 3, 2454686, 3494577, 0, 0, 0⟩, ⟨2, 384, 3, 3494578, 4815671, 0, 0, 0⟩, ⟨3, 270, 0, 4815672, 8400000, 746737506771, 746425246977, 0⟩]
private theorem pr12_16_8ok : Graded 12 16 8 :=
  ⟨4, pr12_16_8, pr12_16_8i, by decide +kernel⟩

private def pr13_16_8 : Nat → Ticket 13 16 8
  | 0 => entry 585 c450_135_66 c437_119_58
  | 1 => entry 5386 c450_135_66 c437_119_58
  | 2 => entry 9383 c450_135_66 c437_119_58
  | _ => entry 8180 c375_135_66 c362_119_58
private def pr13_16_8i : List AQInterval := [⟨0, 363, 3, 1658290, 2515961, 115475359491, 110277038946, 0⟩, ⟨1, 368, 3, 2515962, 3566387, 0, 0, 0⟩, ⟨2, 385, 3, 3566388, 4961420, 0, 0, 0⟩, ⟨3, 276, 0, 4961421, 8400000, 1038065018996, 1037648291683, 0⟩]
private theorem pr13_16_8ok : Graded 13 16 8 :=
  ⟨4, pr13_16_8, pr13_16_8i, by decide +kernel⟩

private def pr14_16_8 : Nat → Ticket 14 16 8
  | 0 => entry 582 c450_132_66 c436_116_58
  | 1 => entry 5352 c450_132_66 c436_116_58
  | 2 => entry 9279 c447_132_66 c433_116_58
  | _ => entry 10544 c367_132_66 c353_116_58
private def pr14_16_8i : List AQInterval := [⟨0, 365, 3, 1789361, 2691214, 26296977730, 22302278083, 0⟩, ⟨1, 371, 3, 2691215, 3660909, 0, 0, 0⟩, ⟨2, 384, 3, 3660910, 4815192, 0, 0, 0⟩, ⟨3, 265, 0, 4815193, 8400000, 1468595837852, 1468150478667, 0⟩]
private theorem pr14_16_8ok : Graded 14 16 8 :=
  ⟨4, pr14_16_8, pr14_16_8i, by decide +kernel⟩

private def pr15_16_8 : Nat → Ticket 15 16 8
  | 0 => entry 585 c450_135_66 c435_119_58
  | 1 => entry 5386 c450_135_66 c435_119_58
  | 2 => entry 9193 c439_135_66 c424_119_58
  | _ => entry 10797 c375_135_66 c360_119_58
private def pr15_16_8i : List AQInterval := [⟨0, 368, 3, 1920432, 2826316, 78412870453, 64023863322, 0⟩, ⟨1, 373, 3, 2826317, 3799104, 0, 0, 0⟩, ⟨2, 381, 3, 3799105, 4990439, 0, 0, 0⟩, ⟨3, 271, 0, 4990440, 8400000, 1566075096392, 1565565386932, 0⟩]
private theorem pr15_16_8ok : Graded 15 16 8 :=
  ⟨4, pr15_16_8, pr15_16_8i, by decide +kernel⟩

private def pr16_16_8 : Nat → Ticket 16 16 8
  | 0 => entry 585 c450_135_66 c434_119_58
  | 1 => entry 5386 c450_135_66 c434_119_58
  | 2 => entry 7109 c450_135_66 c434_119_58
  | _ => entry 10797 c375_135_66 c359_119_58
private def pr16_16_8i : List AQInterval := [⟨0, 370, 3, 2051503, 2945843, 42650180100, 35887568180, 0⟩, ⟨1, 375, 3, 2945844, 3880365, 0, 0, 0⟩, ⟨2, 393, 3, 3880366, 4891282, 0, 0, 0⟩, ⟨3, 298, 1, 4891283, 8400000, 852918096100, 851444171912, 0⟩]
private theorem pr16_16_8ok : Graded 16 16 8 :=
  ⟨4, pr16_16_8, pr16_16_8i, by decide +kernel⟩

private def pr17_16_8 : Nat → Ticket 17 16 8
  | 0 => entry 582 c450_132_66 c433_116_58
  | 1 => entry 5352 c450_132_66 c433_116_58
  | 2 => entry 9279 c447_132_66 c430_116_58
  | _ => entry 10798 c379_132_66 c362_116_58
private def pr17_16_8i : List AQInterval := [⟨0, 372, 3, 2182574, 3082911, 0, 0, 0⟩, ⟨1, 378, 3, 3082912, 3926007, 0, 0, 0⟩, ⟨2, 388, 3, 3926008, 4833755, 0, 0, 0⟩, ⟨3, 329, 2, 4833756, 8400000, 0, 0, 0⟩]
private theorem pr17_16_8ok : Graded 17 16 8 :=
  ⟨4, pr17_16_8, pr17_16_8i, by decide +kernel⟩

private def pr18_16_8 : Nat → Ticket 18 16 8
  | 0 => entry 594 c450_144_69 c432_128_61
  | 1 => entry 4103 c445_144_69 c427_128_61
  | 2 => entry 7211 c450_144_69 c432_128_61
  | _ => entry 11511 c400_144_69 c382_128_61
private def pr18_16_8i : List AQInterval := [⟨0, 374, 3, 2313645, 2913016, 292970918379, 283556842495, 0⟩, ⟨1, 372, 3, 2913017, 3676632, 27397017310, 22304954255, 0⟩, ⟨2, 387, 3, 3676633, 4870178, 0, 0, 0⟩, ⟨3, 343, 2, 4870179, 8400000, 183612987154, 180941597694, 0⟩]
private theorem pr18_16_8ok : Graded 18 16 8 :=
  ⟨4, pr18_16_8, pr18_16_8i, by decide +kernel⟩

private def pr19_16_8 : Nat → Ticket 19 16 8
  | 0 => entry 585 c450_135_66 c431_119_58
  | 1 => entry 5386 c450_135_66 c431_119_58
  | 2 => entry 7109 c450_135_66 c431_119_58
  | _ => entry 11039 c387_135_66 c368_119_58
private def pr19_16_8i : List AQInterval := [⟨0, 376, 3, 2444716, 3284990, 0, 0, 0⟩, ⟨1, 381, 3, 3284991, 4100161, 0, 0, 0⟩, ⟨2, 396, 3, 4100162, 4885990, 0, 0, 0⟩, ⟨3, 334, 2, 4885991, 8400000, 37277710018, 35012201820, 0⟩]
private theorem pr19_16_8ok : Graded 19 16 8 :=
  ⟨4, pr19_16_8, pr19_16_8i, by decide +kernel⟩

private def pr20_16_8 : Nat → Ticket 20 16 8
  | 0 => entry 594 c450_144_69 c430_128_61
  | 1 => entry 5415 c445_144_69 c425_128_61
  | 2 => entry 7211 c450_144_69 c430_128_61
  | _ => entry 8721 c400_144_69 c380_128_61
private def pr20_16_8i : List AQInterval := [⟨0, 379, 3, 2575787, 3305552, 167742369773, 161523599734, 0⟩, ⟨1, 377, 3, 3305553, 4167740, 0, 0, 0⟩, ⟨2, 397, 3, 4167741, 5288797, 0, 0, 0⟩, ⟨3, 353, 2, 5288798, 8400000, 210167885007, 207222737069, 0⟩]
private theorem pr20_16_8ok : Graded 20 16 8 :=
  ⟨4, pr20_16_8, pr20_16_8i, by decide +kernel⟩

private def pr21_16_8 : Nat → Ticket 21 16 8
  | 0 => entry 594 c450_144_69 c429_128_61
  | 1 => entry 5463 c450_144_69 c429_128_61
  | 2 => entry 7211 c450_144_69 c429_128_61
  | _ => entry 8721 c400_144_69 c379_128_61
private def pr21_16_8i : List AQInterval := [⟨0, 381, 3, 2706858, 3442631, 118294840628, 112573301405, 0⟩, ⟨1, 383, 3, 3442632, 4313172, 0, 0, 0⟩, ⟨2, 399, 3, 4313173, 5344041, 0, 0, 0⟩, ⟨3, 353, 2, 5344042, 8400000, 192414604895, 189310727532, 0⟩]
private theorem pr21_16_8ok : Graded 21 16 8 :=
  ⟨4, pr21_16_8, pr21_16_8i, by decide +kernel⟩

private def pr22_16_8 : Nat → Ticket 22 16 8
  | 0 => entry 594 c450_144_69 c428_128_61
  | 1 => entry 5463 c450_144_69 c428_128_61
  | 2 => entry 7211 c450_144_69 c428_128_61
  | _ => entry 8721 c400_144_69 c378_128_61
private def pr22_16_8i : List AQInterval := [⟨0, 383, 3, 2837929, 3572989, 84646944213, 67196982169, 0⟩, ⟨1, 385, 3, 3572990, 4398787, 0, 0, 0⟩, ⟨2, 400, 3, 4398788, 5352907, 0, 0, 0⟩, ⟨3, 353, 2, 5352908, 8400000, 219995044643, 216719247893, 0⟩]
private theorem pr22_16_8ok : Graded 22 16 8 :=
  ⟨4, pr22_16_8, pr22_16_8i, by decide +kernel⟩

private def pr23_16_8 : Nat → Ticket 23 16 8
  | 0 => entry 594 c450_144_69 c427_128_61
  | 1 => entry 4139 c450_144_69 c427_128_61
  | 2 => entry 7211 c450_144_69 c427_128_61
  | _ => entry 8929 c413_144_69 c390_128_61
private def pr23_16_8i : List AQInterval := [⟨0, 385, 3, 2969000, 3699130, 42549532133, 36978516926, 0⟩, ⟨1, 389, 3, 3699131, 4416772, 0, 0, 0⟩, ⟨2, 400, 3, 4416773, 5317527, 0, 0, 0⟩, ⟨3, 360, 2, 5317528, 8400000, 244731960991, 241185150272, 0⟩]
private theorem pr23_16_8ok : Graded 23 16 8 :=
  ⟨4, pr23_16_8, pr23_16_8i, by decide +kernel⟩

private def pr24_16_8 : Nat → Ticket 24 16 8
  | 0 => entry 594 c450_144_69 c426_128_61
  | 1 => entry 4139 c450_144_69 c426_128_61
  | 2 => entry 7211 c450_144_69 c426_128_61
  | _ => entry 9434 c445_144_69 c421_128_61
private def pr24_16_8i : List AQInterval := [⟨0, 387, 3, 3100071, 3819498, 0, 0, 0⟩, ⟨1, 391, 3, 3819499, 4495415, 0, 0, 0⟩, ⟨2, 401, 3, 4495416, 5320587, 0, 0, 0⟩, ⟨3, 382, 2, 5320588, 8400000, 387265055614, 382661005761, 0⟩]
private theorem pr24_16_8ok : Graded 24 16 8 :=
  ⟨4, pr24_16_8, pr24_16_8i, by decide +kernel⟩

private def pr25_16_8 : Nat → Ticket 25 16 8
  | 0 => entry 594 c450_144_69 c425_128_61
  | 1 => entry 4509 c450_144_69 c425_128_61
  | 2 => entry 8776 c391_123_60 c366_107_52
  | _ => entry 10144 c450_144_69 c425_128_61
private def pr25_16_8i : List AQInterval := [⟨0, 390, 3, 3231142, 3989583, 0, 0, 0⟩, ⟨1, 394, 3, 3989584, 4660670, 0, 0, 0⟩, ⟨2, 334, 2, 4660671, 7228974, 34800576764, 32702261909, 0⟩, ⟨3, 331, 0, 7228975, 8400000, 0, 0, 0⟩]
private theorem pr25_16_8ok : Graded 25 16 8 :=
  ⟨4, pr25_16_8, pr25_16_8i, by decide +kernel⟩

private def pr26_16_8 : Nat → Ticket 26 16 8
  | 0 => entry 594 c450_144_69 c424_128_61
  | 1 => entry 4509 c450_144_69 c424_128_61
  | 2 => entry 8776 c391_123_60 c365_107_52
  | _ => entry 10144 c450_144_69 c424_128_61
private def pr26_16_8i : List AQInterval := [⟨0, 392, 3, 3362213, 4092611, 0, 0, 0⟩, ⟨1, 396, 3, 4092612, 4724459, 0, 0, 0⟩, ⟨2, 334, 2, 4724460, 7221683, 22138910292, 20163095185, 0⟩, ⟨3, 331, 0, 7221684, 8400000, 1352582985398, 1351857061335, 0⟩]
private theorem pr26_16_8ok : Graded 26 16 8 :=
  ⟨4, pr26_16_8, pr26_16_8i, by decide +kernel⟩

private def pr27_16_8 : Nat → Ticket 27 16 8
  | 0 => entry 594 c450_144_69 c423_128_61
  | 1 => entry 4509 c450_144_69 c423_128_61
  | 2 => entry 8776 c391_123_60 c364_107_52
  | _ => entry 10144 c450_144_69 c423_128_61
private def pr27_16_8i : List AQInterval := [⟨0, 394, 3, 3493284, 4189572, 0, 0, 0⟩, ⟨1, 397, 3, 4189573, 4738644, 0, 0, 0⟩, ⟨2, 334, 2, 4738645, 7158496, 31576107740, 29476987745, 0⟩, ⟨3, 330, 0, 7158497, 8400000, 2210632212641, 2209734451280, 0⟩]
private theorem pr27_16_8ok : Graded 27 16 8 :=
  ⟨4, pr27_16_8, pr27_16_8i, by decide +kernel⟩

private def pr28_16_8 : Nat → Ticket 28 16 8
  | 0 => entry 594 c450_144_69 c422_128_61
  | 1 => entry 4509 c450_144_69 c422_128_61
  | 2 => entry 6088 c412_123_60 c384_107_52
  | _ => entry 10144 c450_144_69 c422_128_61
private def pr28_16_8i : List AQInterval := [⟨0, 396, 3, 3624355, 4280892, 0, 0, 0⟩, ⟨1, 399, 3, 4280893, 4790390, 0, 0, 0⟩, ⟨2, 353, 2, 4790391, 6713363, 120944124086, 118112172879, 0⟩, ⟨3, 406, 2, 6713364, 8400000, 0, 0, 0⟩]
private theorem pr28_16_8ok : Graded 28 16 8 :=
  ⟨4, pr28_16_8, pr28_16_8i, by decide +kernel⟩

private def pr29_16_8 : Nat → Ticket 29 16 8
  | 0 => entry 594 c450_144_69 c421_128_61
  | 1 => entry 4509 c450_144_69 c421_128_61
  | 2 => entry 6088 c412_123_60 c383_107_52
  | _ => entry 10144 c450_144_69 c421_128_61
private def pr29_16_8i : List AQInterval := [⟨0, 398, 3, 3755426, 4366491, 0, 0, 0⟩, ⟨1, 400, 3, 4366492, 4793813, 0, 0, 0⟩, ⟨2, 352, 2, 4793814, 6599864, 119336525856, 116516528640, 0⟩, ⟨3, 404, 2, 6599865, 8400000, 55915862867, 52722791152, 0⟩]
private theorem pr29_16_8ok : Graded 29 16 8 :=
  ⟨4, pr29_16_8, pr29_16_8i, by decide +kernel⟩

private def pr30_16_8 : Nat → Ticket 30 16 8
  | 0 => entry 594 c450_144_69 c420_128_61
  | 1 => entry 4509 c450_144_69 c420_128_61
  | 2 => entry 6088 c412_123_60 c382_107_52
  | _ => entry 6763 c450_144_69 c420_128_61
private def pr30_16_8i : List AQInterval := [⟨0, 401, 3, 3886497, 4484616, 0, 0, 0⟩, ⟨1, 402, 3, 4484617, 4823285, 0, 0, 0⟩, ⟨2, 352, 2, 4823286, 6557832, 121322693657, 118478183346, 0⟩, ⟨3, 404, 2, 6557833, 8400000, 109206692244, 105497945574, 0⟩]
private theorem pr30_16_8ok : Graded 30 16 8 :=
  ⟨4, pr30_16_8, pr30_16_8i, by decide +kernel⟩

private def pr31_16_8 : Nat → Ticket 31 16 8
  | 0 => entry 492 c380_112_54 c349_96_46
  | 1 => entry 6197 c398_112_54 c367_96_46
  | _ => entry 8931 c311_112_54 c280_96_46
private def pr31_16_8i : List AQInterval := [⟨0, 328, 2, 4017568, 4929455, 65399579463, 63234208103, 0⟩, ⟨1, 342, 2, 4929456, 6376053, 0, 0, 0⟩, ⟨2, 258, 1, 6376054, 8400000, 278314184494, 276279506914, 0⟩]
private theorem pr31_16_8ok : Graded 31 16 8 :=
  ⟨3, pr31_16_8, pr31_16_8i, by decide +kernel⟩

private def pr32_16_8 : Nat → Ticket 32 16 8
  | 0 => entry 594 c450_144_69 c418_128_61
  | 1 => entry 2004 c450_144_69 c418_128_61
  | 2 => entry 5851 c391_123_60 c359_107_52
  | _ => entry 6763 c450_144_69 c418_128_61
private def pr32_16_8i : List AQInterval := [⟨0, 405, 3, 4148639, 4614686, 0, 0, 0⟩, ⟨1, 407, 3, 4614687, 4732168, 0, 0, 0⟩, ⟨2, 334, 2, 4732169, 6033317, 124623635150, 121593905138, 0⟩, ⟨3, 395, 2, 6033318, 8400000, 306336198007, 300635400839, 0⟩]
private theorem pr32_16_8ok : Graded 32 16 8 :=
  ⟨4, pr32_16_8, pr32_16_8i, by decide +kernel⟩

private def pr33_16_8 : Nat → Ticket 33 16 8
  | 0 => entry 492 c380_112_54 c347_96_46
  | 1 => entry 6197 c398_112_54 c365_96_46
  | 2 => entry 8701 c431_112_54 c398_96_46
  | _ => entry 11788 c311_112_54 c278_96_46
private def pr33_16_8i : List AQInterval := [⟨0, 331, 2, 4279710, 5205547, 30336060489, 28500329693, 0⟩, ⟨1, 345, 2, 5205548, 6514644, 0, 0, 0⟩, ⟨2, 387, 2, 6514645, 8205380, 0, 0, 0⟩, ⟨3, 228, 0, 8205381, 8400000, 445060274748, 444915659959, 0⟩]
private theorem pr33_16_8ok : Graded 33 16 8 :=
  ⟨4, pr33_16_8, pr33_16_8i, by decide +kernel⟩

private def pr34_16_8 : Nat → Ticket 34 16 8
  | 0 => entry 492 c380_112_54 c346_96_46
  | 1 => entry 6197 c398_112_54 c364_96_46
  | 2 => entry 8701 c431_112_54 c397_96_46
  | _ => entry 11788 c311_112_54 c277_96_46
private def pr34_16_8i : List AQInterval := [⟨0, 333, 2, 4410781, 5366590, 16510791194, 14809332876, 0⟩, ⟨1, 347, 2, 5366591, 6611493, 0, 0, 0⟩, ⟨2, 388, 2, 6611494, 8198175, 0, 0, 0⟩, ⟨3, 228, 0, 8198176, 8400000, 633782987207, 633572564667, 0⟩]
private theorem pr34_16_8ok : Graded 34 16 8 :=
  ⟨4, pr34_16_8, pr34_16_8i, by decide +kernel⟩

private def pr35_16_8 : Nat → Ticket 35 16 8
  | 0 => entry 492 c380_112_54 c345_96_46
  | 1 => entry 4994 c431_112_54 c396_96_46
  | 2 => entry 8701 c431_112_54 c396_96_46
  | _ => entry 11788 c311_112_54 c276_96_46
private def pr35_16_8i : List AQInterval := [⟨0, 334, 2, 4541852, 5453898, 0, 0, 0⟩, ⟨1, 374, 2, 5453899, 6639674, 0, 0, 0⟩, ⟨2, 387, 2, 6639675, 8099793, 0, 0, 0⟩, ⟨3, 226, 0, 8099794, 8400000, 729862649099, 729627721921, 0⟩]
private theorem pr35_16_8ok : Graded 35 16 8 :=
  ⟨4, pr35_16_8, pr35_16_8i, by decide +kernel⟩

private def pr36_16_8 : Nat → Ticket 36 16 8
  | 0 => entry 492 c380_112_54 c344_96_46
  | 1 => entry 4994 c431_112_54 c395_96_46
  | 2 => entry 8701 c431_112_54 c395_96_46
  | _ => entry 11788 c311_112_54 c275_96_46
private def pr36_16_8i : List AQInterval := [⟨0, 336, 2, 4672923, 5584248, 0, 0, 0⟩, ⟨1, 375, 2, 5584249, 6665564, 0, 0, 0⟩, ⟨2, 387, 2, 6665565, 8041919, 0, 0, 0⟩, ⟨3, 272, 1, 8041920, 8400000, 0, 0, 0⟩]
private theorem pr36_16_8ok : Graded 36 16 8 :=
  ⟨4, pr36_16_8, pr36_16_8i, by decide +kernel⟩

private def pr37_16_8 : Nat → Ticket 37 16 8
  | 0 => entry 510 c398_112_54 c361_96_46
  | 1 => entry 4994 c431_112_54 c394_96_46
  | 2 => entry 8701 c431_112_54 c394_96_46
  | _ => entry 8931 c311_112_54 c274_96_46
private def pr37_16_8i : List AQInterval := [⟨0, 350, 2, 4803994, 5661150, 3482082759, 1709556873, 0⟩, ⟨1, 376, 2, 5661151, 6686948, 0, 0, 0⟩, ⟨2, 387, 2, 6686949, 7978960, 0, 0, 0⟩, ⟨3, 272, 1, 7978961, 8400000, 49382558117, 48733074166, 0⟩]
private theorem pr37_16_8ok : Graded 37 16 8 :=
  ⟨4, pr37_16_8, pr37_16_8i, by decide +kernel⟩

private def pr38_16_8 : Nat → Ticket 38 16 8
  | 0 => entry 498 c375_123_60 c337_107_52
  | 1 => entry 4059 c412_123_60 c374_107_52
  | _ => entry 6763 c450_144_69 c412_128_61
private def pr38_16_8i : List AQInterval := [⟨0, 333, 2, 4935065, 5403962, 145017277868, 135388274827, 0⟩, ⟨1, 359, 2, 5403963, 6545030, 60784282979, 58246400681, 0⟩, ⟨2, 402, 2, 6545031, 8400000, 225827945391, 220772272585, 0⟩]
private theorem pr38_16_8ok : Graded 38 16 8 :=
  ⟨3, pr38_16_8, pr38_16_8i, by decide +kernel⟩

private def pr39_16_8 : Nat → Ticket 39 16 8
  | 0 => entry 514 c391_123_60 c352_107_52
  | 1 => entry 5851 c391_123_60 c352_107_52
  | _ => entry 6763 c450_144_69 c411_128_61
private def pr39_16_8i : List AQInterval := [⟨0, 347, 2, 5066136, 5752346, 135446699386, 131334857282, 0⟩, ⟨1, 346, 2, 5752347, 7108315, 0, 0, 0⟩, ⟨2, 410, 2, 7108316, 8400000, 45978812294, 42591454415, 0⟩]
private theorem pr39_16_8ok : Graded 39 16 8 :=
  ⟨3, pr39_16_8, pr39_16_8i, by decide +kernel⟩

private def pr40_16_8 : Nat → Ticket 40 16 8
  | 0 => entry 512 c389_123_60 c349_107_52
  | 1 => entry 5153 c437_123_60 c397_107_52
  | _ => entry 10057 c353_123_60 c313_107_52
private def pr40_16_8i : List AQInterval := [⟨0, 349, 2, 5197207, 6042903, 111612147258, 108118390858, 0⟩, ⟨1, 384, 2, 6042904, 7499918, 2755456148, 460416234, 0⟩, ⟨2, 339, 2, 7499919, 8400000, 0, 0, 0⟩]
private theorem pr40_16_8ok : Graded 40 16 8 :=
  ⟨3, pr40_16_8, pr40_16_8i, by decide +kernel⟩

private def pr41_16_8 : Nat → Ticket 41 16 8
  | 0 => entry 512 c389_123_60 c348_107_52
  | 1 => entry 5153 c437_123_60 c396_107_52
  | _ => entry 10057 c353_123_60 c312_107_52
private def pr41_16_8i : List AQInterval := [⟨0, 350, 2, 5328278, 6210498, 75668951445, 72643134553, 0⟩, ⟨1, 386, 2, 6210499, 7629487, 0, 0, 0⟩, ⟨2, 340, 2, 7629488, 8400000, 0, 0, 0⟩]
private theorem pr41_16_8ok : Graded 41 16 8 :=
  ⟨3, pr41_16_8, pr41_16_8i, by decide +kernel⟩

private def pr42_16_8 : Nat → Ticket 42 16 8
  | 0 => entry 512 c389_123_60 c347_107_52
  | 1 => entry 5270 c450_123_60 c408_107_52
  | _ => entry 9820 c342_123_60 c300_107_52
private def pr42_16_8i : List AQInterval := [⟨0, 352, 2, 5459349, 6395314, 53083526764, 50423036201, 0⟩, ⟨1, 398, 2, 6395315, 7842154, 3667314913, 1305012463, 0⟩, ⟨2, 289, 1, 7842155, 8400000, 328467388467, 326684623737, 0⟩]
private theorem pr42_16_8ok : Graded 42 16 8 :=
  ⟨3, pr42_16_8, pr42_16_8i, by decide +kernel⟩

private def pr43_16_8 : Nat → Ticket 43 16 8
  | 0 => entry 512 c389_123_60 c346_107_52
  | 1 => entry 5270 c450_123_60 c407_107_52
  | _ => entry 10425 c370_123_60 c327_107_52
private def pr43_16_8i : List AQInterval := [⟨0, 353, 2, 5590420, 6522464, 24868402248, 22508780793, 0⟩, ⟨1, 399, 2, 6522465, 7883462, 0, 0, 0⟩, ⟨2, 355, 2, 7883463, 8400000, 0, 0, 0⟩]
private theorem pr43_16_8ok : Graded 43 16 8 :=
  ⟨3, pr43_16_8, pr43_16_8i, by decide +kernel⟩

private def pr44_16_8 : Nat → Ticket 44 16 8
  | 0 => entry 514 c391_123_60 c347_107_52
  | _ => entry 6763 c450_144_69 c406_128_61
private def pr44_16_8i : List AQInterval := [⟨0, 355, 2, 5721491, 6606647, 1378737408, 0, 0⟩, ⟨1, 399, 2, 6606648, 8400000, 236498957326, 231418396155, 0⟩]
private theorem pr44_16_8ok : Graded 44 16 8 :=
  ⟨2, pr44_16_8, pr44_16_8i, by decide +kernel⟩

private def pr45_16_8 : Nat → Ticket 45 16 8
  | 0 => entry 521 c389_132_66 c344_116_58
  | 1 => entry 5326 c447_132_66 c402_116_58
  | _ => entry 6052 c367_132_66 c322_116_58
private def pr45_16_8i : List AQInterval := [⟨0, 356, 2, 5852562, 6633494, 140268650417, 135484117746, 0⟩, ⟨1, 397, 2, 6633495, 8140499, 38052542786, 34915595727, 0⟩, ⟨2, 360, 2, 8140500, 8400000, 0, 0, 0⟩]
private theorem pr45_16_8ok : Graded 45 16 8 :=
  ⟨3, pr45_16_8, pr45_16_8i, by decide +kernel⟩

private def pr46_16_8 : Nat → Ticket 46 16 8
  | 0 => entry 535 c412_123_60 c366_107_52
  | _ => entry 4509 c450_144_69 c404_128_61
private def pr46_16_8i : List AQInterval := [⟨0, 374, 2, 5983633, 6853052, 29895761953, 27366258216, 0⟩, ⟨1, 405, 2, 6853053, 8400000, 231344844436, 224591581790, 0⟩]
private theorem pr46_16_8ok : Graded 46 16 8 :=
  ⟨2, pr46_16_8, pr46_16_8i, by decide +kernel⟩

private def pr47_16_8 : Nat → Ticket 47 16 8
  | 0 => entry 535 c412_123_60 c365_107_52
  | _ => entry 4509 c450_144_69 c403_128_61
private def pr47_16_8i : List AQInterval := [⟨0, 376, 2, 6114704, 6999757, 15012386012, 12538853984, 0⟩, ⟨1, 406, 2, 6999758, 8400000, 150659624684, 146608325954, 0⟩]
private theorem pr47_16_8ok : Graded 47 16 8 :=
  ⟨2, pr47_16_8, pr47_16_8i, by decide +kernel⟩

private def pr48_16_8 : Nat → Ticket 48 16 8
  | 0 => entry 518 c395_123_60 c347_107_52
  | _ => entry 4139 c450_144_69 c402_128_61
private def pr48_16_8i : List AQInterval := [⟨0, 364, 2, 6245775, 6988241, 0, 0, 0⟩, ⟨1, 405, 2, 6988242, 8400000, 156115732988, 151466403961, 0⟩]
private theorem pr48_16_8ok : Graded 48 16 8 :=
  ⟨2, pr48_16_8, pr48_16_8i, by decide +kernel⟩

private def pr49_16_8 : Nat → Ticket 49 16 8
  | 0 => entry 529 c397_132_66 c348_116_58
  | _ => entry 6313 c389_132_66 c340_116_58
private def pr49_16_8i : List AQInterval := [⟨0, 368, 2, 6376846, 7405785, 16826454222, 14368696769, 0⟩, ⟨1, 363, 2, 7405786, 8400000, 0, 0, 0⟩]
private theorem pr49_16_8ok : Graded 49 16 8 :=
  ⟨2, pr49_16_8, pr49_16_8i, by decide +kernel⟩

private def pr50_16_8 : Nat → Ticket 50 16 8
  | 0 => entry 544 c400_144_69 c350_128_61
  | _ => entry 5125 c413_144_69 c363_128_61
private def pr50_16_8i : List AQInterval := [⟨0, 368, 2, 6507917, 7066377, 201983958205, 192137661948, 0⟩, ⟨1, 376, 2, 7066378, 8400000, 0, 0, 0⟩]
private theorem pr50_16_8ok : Graded 50 16 8 :=
  ⟨2, pr50_16_8, pr50_16_8i, by decide +kernel⟩

private def pr51_16_8 : Nat → Ticket 51 16 8
  | 0 => entry 544 c400_144_69 c349_128_61
  | _ => entry 2874 c400_144_69 c349_128_61
private def pr51_16_8i : List AQInterval := [⟨0, 373, 2, 6638988, 7616110, 141765174653, 137465240053, 0⟩, ⟨1, 379, 2, 7616111, 8400000, 0, 0, 0⟩]
private theorem pr51_16_8ok : Graded 51 16 8 :=
  ⟨2, pr51_16_8, pr51_16_8i, by decide +kernel⟩

private def pr52_16_8 : Nat → Ticket 52 16 8
  | 0 => entry 544 c400_144_69 c348_128_61
  | _ => entry 2874 c400_144_69 c348_128_61
private def pr52_16_8i : List AQInterval := [⟨0, 374, 2, 6770059, 7818178, 78451143560, 75052232394, 0⟩, ⟨1, 381, 2, 7818179, 8400000, 0, 0, 0⟩]
private theorem pr52_16_8ok : Graded 52 16 8 :=
  ⟨2, pr52_16_8, pr52_16_8i, by decide +kernel⟩

private def pr53_16_8 : Nat → Ticket 53 16 8
  | 0 => entry 544 c400_144_69 c347_128_61
  | _ => entry 3793 c400_144_69 c347_128_61
private def pr53_16_8i : List AQInterval := [⟨0, 376, 2, 6901130, 8029143, 39177035626, 36085726032, 0⟩, ⟨1, 383, 2, 8029144, 8400000, 0, 0, 0⟩]
private theorem pr53_16_8ok : Graded 53 16 8 :=
  ⟨2, pr53_16_8, pr53_16_8i, by decide +kernel⟩

private def pr54_16_8 : Nat → Ticket 54 16 8
  | 0 => entry 544 c400_144_69 c346_128_61
  | _ => entry 2874 c400_144_69 c346_128_61
private def pr54_16_8i : List AQInterval := [⟨0, 377, 2, 7032201, 8154310, 0, 0, 0⟩, ⟨1, 385, 2, 8154311, 8400000, 0, 0, 0⟩]
private theorem pr54_16_8ok : Graded 54 16 8 :=
  ⟨2, pr54_16_8, pr54_16_8i, by decide +kernel⟩

private def pr55_16_8 : Nat → Ticket 55 16 8
  | 0 => entry 561 c429_132_66 c374_116_58
  | _ => entry 3684 c397_132_66 c342_116_58
private def pr55_16_8i : List AQInterval := [⟨0, 400, 2, 7163272, 8107912, 0, 0, 0⟩, ⟨1, 381, 2, 8107913, 8400000, 0, 0, 0⟩]
private theorem pr55_16_8ok : Graded 55 16 8 :=
  ⟨2, pr55_16_8, pr55_16_8i, by decide +kernel⟩

private def pr56_16_8 : Nat → Ticket 56 16 8
  | _ => entry 571 c427_144_69 c371_128_61
private def pr56_16_8i : List AQInterval := [⟨0, 399, 2, 7294343, 8400000, 38988815932, 35663504442, 0⟩]
private theorem pr56_16_8ok : Graded 56 16 8 :=
  ⟨1, pr56_16_8, pr56_16_8i, by decide +kernel⟩

private def pr57_16_8 : Nat → Ticket 57 16 8
  | _ => entry 544 c400_144_69 c343_128_61
private def pr57_16_8i : List AQInterval := [⟨0, 381, 2, 7425414, 8400000, 0, 0, 0⟩]
private theorem pr57_16_8ok : Graded 57 16 8 :=
  ⟨1, pr57_16_8, pr57_16_8i, by decide +kernel⟩

private def pr58_16_8 : Nat → Ticket 58 16 8
  | _ => entry 544 c400_144_69 c342_128_61
private def pr58_16_8i : List AQInterval := [⟨0, 381, 2, 7556485, 8400000, 0, 0, 0⟩]
private theorem pr58_16_8ok : Graded 58 16 8 :=
  ⟨1, pr58_16_8, pr58_16_8i, by decide +kernel⟩

private def pr59_16_8 : Nat → Ticket 59 16 8
  | _ => entry 594 c450_144_69 c391_128_61
private def pr59_16_8i : List AQInterval := [⟨0, 416, 2, 7687556, 8400000, 29076144738, 25541490679, 0⟩]
private theorem pr59_16_8ok : Graded 59 16 8 :=
  ⟨1, pr59_16_8, pr59_16_8i, by decide +kernel⟩

private def pr60_16_8 : Nat → Ticket 60 16 8
  | _ => entry 594 c450_144_69 c390_128_61
private def pr60_16_8i : List AQInterval := [⟨0, 418, 2, 7818627, 8400000, 0, 0, 0⟩]
private theorem pr60_16_8ok : Graded 60 16 8 :=
  ⟨1, pr60_16_8, pr60_16_8i, by decide +kernel⟩

theorem group_16_8 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 16 8) : Graded d 16 8 := by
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
  | 8 => exact pr8_16_8ok
  | 9 => exact pr9_16_8ok
  | 10 => exact pr10_16_8ok
  | 11 => exact pr11_16_8ok
  | 12 => exact pr12_16_8ok
  | 13 => exact pr13_16_8ok
  | 14 => exact pr14_16_8ok
  | 15 => exact pr15_16_8ok
  | 16 => exact pr16_16_8ok
  | 17 => exact pr17_16_8ok
  | 18 => exact pr18_16_8ok
  | 19 => exact pr19_16_8ok
  | 20 => exact pr20_16_8ok
  | 21 => exact pr21_16_8ok
  | 22 => exact pr22_16_8ok
  | 23 => exact pr23_16_8ok
  | 24 => exact pr24_16_8ok
  | 25 => exact pr25_16_8ok
  | 26 => exact pr26_16_8ok
  | 27 => exact pr27_16_8ok
  | 28 => exact pr28_16_8ok
  | 29 => exact pr29_16_8ok
  | 30 => exact pr30_16_8ok
  | 31 => exact pr31_16_8ok
  | 32 => exact pr32_16_8ok
  | 33 => exact pr33_16_8ok
  | 34 => exact pr34_16_8ok
  | 35 => exact pr35_16_8ok
  | 36 => exact pr36_16_8ok
  | 37 => exact pr37_16_8ok
  | 38 => exact pr38_16_8ok
  | 39 => exact pr39_16_8ok
  | 40 => exact pr40_16_8ok
  | 41 => exact pr41_16_8ok
  | 42 => exact pr42_16_8ok
  | 43 => exact pr43_16_8ok
  | 44 => exact pr44_16_8ok
  | 45 => exact pr45_16_8ok
  | 46 => exact pr46_16_8ok
  | 47 => exact pr47_16_8ok
  | 48 => exact pr48_16_8ok
  | 49 => exact pr49_16_8ok
  | 50 => exact pr50_16_8ok
  | 51 => exact pr51_16_8ok
  | 52 => exact pr52_16_8ok
  | 53 => exact pr53_16_8ok
  | 54 => exact pr54_16_8ok
  | 55 => exact pr55_16_8ok
  | 56 => exact pr56_16_8ok
  | 57 => exact pr57_16_8ok
  | 58 => exact pr58_16_8ok
  | 59 => exact pr59_16_8ok
  | 60 => exact pr60_16_8ok
  | _ + 61 => omega

end
end Koala7049
