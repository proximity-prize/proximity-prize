import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr13_19_6 : Nat → Ticket 13 19 6
  | 0 => entry 594 c450_144_69 c437_125_63
  | 1 => entry 4761 c395_123_60 c382_104_54
  | 2 => entry 9390 c450_136_64 c437_117_58
  | _ => entry 16360 c450_136_64 c437_117_58
private def pr13_19_6i : List AQInterval := [⟨0, 363, 3, 1647760, 2456079, 0, 0, 0⟩, ⟨1, 313, 2, 2456080, 3730548, 160412998018, 156985045970, 0⟩, ⟨2, 368, 2, 3730549, 6827663, 195060893677, 191689117254, 0⟩, ⟨3, 331, 0, 6827664, 8400000, 0, 0, 0⟩]
private theorem pr13_19_6ok : Graded 13 19 6 :=
  ⟨4, pr13_19_6, pr13_19_6i, by decide +kernel⟩

private def pr14_19_6 : Nat → Ticket 14 19 6
  | 0 => entry 594 c450_144_69 c436_125_63
  | 1 => entry 4761 c395_123_60 c381_104_54
  | 2 => entry 9390 c450_136_64 c436_117_58
  | _ => entry 16360 c450_136_64 c436_117_58
private def pr14_19_6i : List AQInterval := [⟨0, 365, 3, 1778831, 2552932, 0, 0, 0⟩, ⟨1, 314, 2, 2552933, 3831721, 142385094126, 139298448350, 0⟩, ⟨2, 369, 2, 3831722, 6914222, 175321359807, 171962738151, 0⟩, ⟨3, 331, 0, 6914223, 8400000, 0, 0, 0⟩]
private theorem pr14_19_6ok : Graded 14 19 6 :=
  ⟨4, pr14_19_6, pr14_19_6i, by decide +kernel⟩

private def pr15_19_6 : Nat → Ticket 15 19 6
  | 0 => entry 594 c450_144_69 c435_125_63
  | 1 => entry 4761 c395_123_60 c380_104_54
  | 2 => entry 9390 c450_136_64 c435_117_58
  | _ => entry 16360 c450_136_64 c435_117_58
private def pr15_19_6i : List AQInterval := [⟨0, 368, 3, 1909902, 2689440, 0, 0, 0⟩, ⟨1, 316, 2, 2689441, 4050010, 115313782045, 112621790023, 0⟩, ⟨2, 371, 2, 4050011, 7175268, 109281174884, 106137430375, 0⟩, ⟨3, 331, 0, 7175269, 8400000, 0, 0, 0⟩]
private theorem pr15_19_6ok : Graded 15 19 6 :=
  ⟨4, pr15_19_6, pr15_19_6i, by decide +kernel⟩

private def pr16_19_6 : Nat → Ticket 16 19 6
  | 0 => entry 558 c435_123_60 c419_104_54
  | 1 => entry 6351 c435_123_60 c419_104_54
  | _ => entry 10144 c450_144_69 c434_125_63
private def pr16_19_6i : List AQInterval := [⟨0, 346, 2, 2040973, 2852832, 338731566473, 318880168518, 0⟩, ⟨1, 346, 2, 2852833, 4749256, 84362891688, 81741323601, 0⟩, ⟨2, 383, 2, 4749257, 8400000, 135933187067, 132575456955, 0⟩]
private theorem pr16_19_6ok : Graded 16 19 6 :=
  ⟨3, pr16_19_6, pr16_19_6i, by decide +kernel⟩

private def pr17_19_6 : Nat → Ticket 17 19 6
  | 0 => entry 558 c435_123_60 c418_104_54
  | 1 => entry 6351 c435_123_60 c418_104_54
  | _ => entry 9702 c432_136_64 c415_117_58
private def pr17_19_6i : List AQInterval := [⟨0, 349, 2, 2172044, 3282078, 286703939356, 279284927816, 0⟩, ⟨1, 352, 2, 3282079, 5381072, 8102310259, 5853710275, 0⟩, ⟨2, 344, 1, 5381073, 8400000, 931988293203, 930021955271, 0⟩]
private theorem pr17_19_6ok : Graded 17 19 6 :=
  ⟨3, pr17_19_6, pr17_19_6i, by decide +kernel⟩

private def pr18_19_6 : Nat → Ticket 18 19 6
  | 0 => entry 558 c435_123_60 c417_104_54
  | 1 => entry 6351 c435_123_60 c417_104_54
  | _ => entry 9702 c432_136_64 c414_117_58
private def pr18_19_6i : List AQInterval := [⟨0, 350, 2, 2303115, 3480525, 244631394677, 239700469885, 0⟩, ⟨1, 355, 2, 3480526, 5620526, 0, 0, 0⟩, ⟨2, 347, 1, 5620527, 8400000, 921876819947, 919869318404, 0⟩]
private theorem pr18_19_6ok : Graded 18 19 6 :=
  ⟨3, pr18_19_6, pr18_19_6i, by decide +kernel⟩

private def pr19_19_6 : Nat → Ticket 19 19 6
  | 0 => entry 558 c435_123_60 c416_104_54
  | 1 => entry 6351 c435_123_60 c416_104_54
  | _ => entry 9702 c432_136_64 c413_117_58
private def pr19_19_6i : List AQInterval := [⟨0, 352, 2, 2434186, 3703540, 216050638538, 211717394896, 0⟩, ⟨1, 358, 2, 3703541, 5838757, 0, 0, 0⟩, ⟨2, 349, 1, 5838758, 8400000, 887613841791, 885771258000, 0⟩]
private theorem pr19_19_6ok : Graded 19 19 6 :=
  ⟨3, pr19_19_6, pr19_19_6i, by decide +kernel⟩

private def pr20_19_6 : Nat → Ticket 20 19 6
  | 0 => entry 558 c435_123_60 c415_104_54
  | 1 => entry 6351 c435_123_60 c415_104_54
  | _ => entry 9702 c432_136_64 c412_117_58
private def pr20_19_6i : List AQInterval := [⟨0, 353, 2, 2565257, 3839536, 186283096710, 182657443633, 0⟩, ⟨1, 360, 2, 3839537, 5966964, 0, 0, 0⟩, ⟨2, 350, 1, 5966965, 8400000, 925118690430, 922324243848, 0⟩]
private theorem pr20_19_6ok : Graded 20 19 6 :=
  ⟨3, pr20_19_6, pr20_19_6i, by decide +kernel⟩

private def pr21_19_6 : Nat → Ticket 21 19 6
  | 0 => entry 518 c395_123_60 c374_104_54
  | 1 => entry 5302 c395_123_60 c374_104_54
  | _ => entry 6546 c299_96_46 c278_77_40
private def pr21_19_6i : List AQInterval := [⟨0, 325, 2, 2696328, 3744176, 151644229136, 148489630085, 0⟩, ⟨1, 326, 2, 3744177, 5100444, 0, 0, 0⟩, ⟨2, 247, 1, 5100445, 8400000, 130343862184, 129288585947, 0⟩]
private theorem pr21_19_6ok : Graded 21 19 6 :=
  ⟨3, pr21_19_6, pr21_19_6i, by decide +kernel⟩

private def pr22_19_6 : Nat → Ticket 22 19 6
  | 0 => entry 518 c395_123_60 c373_104_54
  | 1 => entry 6284 c395_123_60 c373_104_54
  | _ => entry 9390 c450_136_64 c428_117_58
private def pr22_19_6i : List AQInterval := [⟨0, 326, 2, 2827399, 3873060, 123734588116, 120809207031, 0⟩, ⟨1, 328, 2, 3873061, 5445326, 0, 0, 0⟩, ⟨2, 390, 2, 5445327, 8400000, 0, 0, 0⟩]
private theorem pr22_19_6ok : Graded 22 19 6 :=
  ⟨3, pr22_19_6, pr22_19_6i, by decide +kernel⟩

private def pr23_19_6 : Nat → Ticket 23 19 6
  | 0 => entry 518 c395_123_60 c372_104_54
  | 1 => entry 5390 c450_136_64 c427_117_58
  | _ => entry 7114 c450_136_64 c427_117_58
private def pr23_19_6i : List AQInterval := [⟨0, 328, 2, 2958470, 4071441, 100201568907, 97472040002, 0⟩, ⟨1, 373, 2, 4071442, 5767042, 275517695722, 270099815687, 0⟩, ⟨2, 395, 2, 5767043, 8400000, 0, 0, 0⟩]
private theorem pr23_19_6ok : Graded 23 19 6 :=
  ⟨3, pr23_19_6, pr23_19_6i, by decide +kernel⟩

private def pr24_19_6 : Nat → Ticket 24 19 6
  | 0 => entry 578 c450_128_63 c426_109_57
  | 1 => entry 5311 c450_128_63 c426_109_57
  | _ => entry 11511 c416_128_63 c392_109_57
private def pr24_19_6i : List AQInterval := [⟨0, 370, 2, 3089541, 4111989, 299979726520, 291888953932, 0⟩, ⟨1, 373, 2, 4111990, 5973244, 9319623161, 6661340267, 0⟩, ⟨2, 369, 2, 5973245, 8400000, 0, 0, 0⟩]
private theorem pr24_19_6ok : Graded 24 19 6 :=
  ⟨3, pr24_19_6, pr24_19_6i, by decide +kernel⟩

private def pr25_19_6 : Nat → Ticket 25 19 6
  | 0 => entry 518 c395_123_60 c370_104_54
  | 1 => entry 5390 c450_136_64 c425_117_58
  | _ => entry 7114 c450_136_64 c425_117_58
private def pr25_19_6i : List AQInterval := [⟨0, 330, 2, 3220612, 4283496, 53202550033, 50779990168, 0⟩, ⟨1, 375, 2, 4283497, 6021898, 210705691231, 206243658167, 0⟩, ⟨2, 398, 2, 6021899, 8400000, 0, 0, 0⟩]
private theorem pr25_19_6ok : Graded 25 19 6 :=
  ⟨3, pr25_19_6, pr25_19_6i, by decide +kernel⟩

private def pr26_19_6 : Nat → Ticket 26 19 6
  | 0 => entry 518 c395_123_60 c369_104_54
  | 1 => entry 5390 c450_136_64 c424_117_58
  | _ => entry 9390 c450_136_64 c424_117_58
private def pr26_19_6i : List AQInterval := [⟨0, 332, 2, 3351683, 4461763, 33871237089, 31507680588, 0⟩, ⟨1, 377, 2, 4461764, 6268744, 158255742463, 154469966184, 0⟩, ⟨2, 401, 2, 6268745, 8400000, 0, 0, 0⟩]
private theorem pr26_19_6ok : Graded 26 19 6 :=
  ⟨3, pr26_19_6, pr26_19_6i, by decide +kernel⟩

private def pr27_19_6 : Nat → Ticket 27 19 6
  | 0 => entry 518 c395_123_60 c368_104_54
  | 1 => entry 5390 c450_136_64 c423_117_58
  | _ => entry 7114 c450_136_64 c423_117_58
private def pr27_19_6i : List AQInterval := [⟨0, 333, 2, 3482754, 4553090, 13393436037, 11170191706, 0⟩, ⟨1, 378, 2, 4553091, 6358893, 139937236411, 136134073358, 0⟩, ⟨2, 402, 2, 6358894, 8400000, 0, 0, 0⟩]
private theorem pr27_19_6ok : Graded 27 19 6 :=
  ⟨3, pr27_19_6, pr27_19_6i, by decide +kernel⟩

private def pr28_19_6 : Nat → Ticket 28 19 6
  | 0 => entry 518 c395_123_60 c367_104_54
  | 1 => entry 5390 c450_136_64 c422_117_58
  | _ => entry 9390 c450_136_64 c422_117_58
private def pr28_19_6i : List AQInterval := [⟨0, 335, 2, 3613825, 4721002, 0, 0, 0⟩, ⟨1, 380, 2, 4721003, 6569980, 100164736737, 96797054530, 0⟩, ⟨2, 404, 2, 6569981, 8400000, 0, 0, 0⟩]
private theorem pr28_19_6ok : Graded 28 19 6 :=
  ⟨3, pr28_19_6, pr28_19_6i, by decide +kernel⟩

private def pr29_19_6 : Nat → Ticket 29 19 6
  | 0 => entry 578 c450_128_63 c421_109_57
  | 1 => entry 7010 c450_128_63 c421_109_57
  | _ => entry 10231 c356_128_63 c327_109_57
private def pr29_19_6i : List AQInterval := [⟨0, 377, 2, 3744896, 4993735, 134275212870, 130815447659, 0⟩, ⟨1, 381, 2, 4993736, 6845193, 0, 0, 0⟩, ⟨2, 297, 1, 6845194, 8400000, 420883785567, 419036438580, 0⟩]
private theorem pr29_19_6ok : Graded 29 19 6 :=
  ⟨3, pr29_19_6, pr29_19_6i, by decide +kernel⟩

private def pr30_19_6 : Nat → Ticket 30 19 6
  | 0 => entry 535 c412_123_60 c382_104_54
  | 1 => entry 6670 c450_136_64 c420_117_58
  | _ => entry 14553 c432_136_64 c402_117_58
private def pr30_19_6i : List AQInterval := [⟨0, 351, 2, 3875967, 5088791, 0, 0, 0⟩, ⟨1, 384, 2, 5088792, 7290110, 15350265741, 12360846741, 0⟩, ⟨2, 355, 1, 7290111, 8400000, 816171899193, 811936991873, 0⟩]
private theorem pr30_19_6ok : Graded 30 19 6 :=
  ⟨3, pr30_19_6, pr30_19_6i, by decide +kernel⟩

private def pr31_19_6 : Nat → Ticket 31 19 6
  | 0 => entry 573 c450_123_60 c419_104_54
  | 1 => entry 6956 c450_123_60 c419_104_54
  | _ => entry 9820 c342_123_60 c311_104_54
private def pr31_19_6i : List AQInterval := [⟨0, 380, 2, 4007038, 5287329, 0, 0, 0⟩, ⟨1, 385, 2, 5287330, 6745273, 0, 0, 0⟩, ⟨2, 283, 1, 6745274, 8400000, 315617642715, 314019855054, 0⟩]
private theorem pr31_19_6ok : Graded 31 19 6 :=
  ⟨3, pr31_19_6, pr31_19_6i, by decide +kernel⟩

private def pr32_19_6 : Nat → Ticket 32 19 6
  | 0 => entry 578 c450_128_63 c418_109_57
  | 1 => entry 7010 c450_128_63 c418_109_57
  | _ => entry 10231 c356_128_63 c324_109_57
private def pr32_19_6i : List AQInterval := [⟨0, 382, 2, 4138109, 5444777, 68756051778, 65839423410, 0⟩, ⟨1, 386, 2, 5444778, 7096459, 0, 0, 0⟩, ⟨2, 297, 1, 7096460, 8400000, 391082713167, 389319768132, 0⟩]
private theorem pr32_19_6ok : Graded 32 19 6 :=
  ⟨3, pr32_19_6, pr32_19_6i, by decide +kernel⟩

private def pr33_19_6 : Nat → Ticket 33 19 6
  | 0 => entry 518 c395_123_60 c362_104_54
  | 1 => entry 5390 c450_136_64 c417_117_58
  | _ => entry 7114 c450_136_64 c417_117_58
private def pr33_19_6i : List AQInterval := [⟨0, 342, 2, 4269180, 5201979, 0, 0, 0⟩, ⟨1, 384, 2, 5201980, 6904635, 4195967536, 1201449304, 0⟩, ⟨2, 408, 2, 6904636, 8400000, 0, 0, 0⟩]
private theorem pr33_19_6ok : Graded 33 19 6 :=
  ⟨3, pr33_19_6, pr33_19_6i, by decide +kernel⟩

private def pr34_19_6 : Nat → Ticket 34 19 6
  | 0 => entry 578 c450_128_63 c416_109_57
  | 1 => entry 7010 c450_128_63 c416_109_57
  | _ => entry 11511 c416_128_63 c382_109_57
private def pr34_19_6i : List AQInterval := [⟨0, 385, 2, 4400251, 5701052, 28122497785, 25372852570, 0⟩, ⟨1, 389, 2, 5701053, 7219682, 0, 0, 0⟩, ⟨2, 382, 2, 7219683, 8400000, 0, 0, 0⟩]
private theorem pr34_19_6ok : Graded 34 19 6 :=
  ⟨3, pr34_19_6, pr34_19_6i, by decide +kernel⟩

private def pr35_19_6 : Nat → Ticket 35 19 6
  | 0 => entry 586 c450_136_64 c415_117_58
  | 1 => entry 5390 c450_136_64 c415_117_58
  | _ => entry 7114 c450_136_64 c415_117_58
private def pr35_19_6i : List AQInterval := [⟨0, 386, 2, 4531322, 5399076, 295151628469, 279702455665, 0⟩, ⟨1, 386, 2, 5399077, 7019073, 0, 0, 0⟩, ⟨2, 409, 2, 7019074, 8400000, 0, 0, 0⟩]
private theorem pr35_19_6ok : Graded 35 19 6 :=
  ⟨3, pr35_19_6, pr35_19_6i, by decide +kernel⟩

private def pr36_19_6 : Nat → Ticket 36 19 6
  | 0 => entry 586 c450_136_64 c414_117_58
  | 1 => entry 5390 c450_136_64 c414_117_58
  | _ => entry 7114 c450_136_64 c414_117_58
private def pr36_19_6i : List AQInterval := [⟨0, 388, 2, 4662393, 5698538, 240633620211, 233795959737, 0⟩, ⟨1, 390, 2, 5698539, 7324477, 0, 0, 0⟩, ⟨2, 412, 2, 7324478, 8400000, 0, 0, 0⟩]
private theorem pr36_19_6ok : Graded 36 19 6 :=
  ⟨3, pr36_19_6, pr36_19_6i, by decide +kernel⟩

private def pr37_19_6 : Nat → Ticket 37 19 6
  | 0 => entry 586 c450_136_64 c413_117_58
  | 1 => entry 5390 c450_136_64 c413_117_58
  | _ => entry 7114 c450_136_64 c413_117_58
private def pr37_19_6i : List AQInterval := [⟨0, 389, 2, 4793464, 5880350, 192898764953, 188157027485, 0⟩, ⟨1, 393, 2, 5880351, 7528784, 0, 0, 0⟩, ⟨2, 415, 2, 7528785, 8400000, 0, 0, 0⟩]
private theorem pr37_19_6ok : Graded 37 19 6 :=
  ⟨3, pr37_19_6, pr37_19_6i, by decide +kernel⟩

private def pr38_19_6 : Nat → Ticket 38 19 6
  | 0 => entry 586 c450_136_64 c412_117_58
  | 1 => entry 5390 c450_136_64 c412_117_58
  | _ => entry 7114 c450_136_64 c412_117_58
private def pr38_19_6i : List AQInterval := [⟨0, 391, 2, 4924535, 6080379, 162572716794, 158230919134, 0⟩, ⟨1, 395, 2, 6080380, 7647495, 0, 0, 0⟩, ⟨2, 416, 2, 7647496, 8400000, 0, 0, 0⟩]
private theorem pr38_19_6ok : Graded 38 19 6 :=
  ⟨3, pr38_19_6, pr38_19_6i, by decide +kernel⟩

private def pr39_19_6 : Nat → Ticket 39 19 6
  | 0 => entry 586 c450_136_64 c411_117_58
  | 1 => entry 5390 c450_136_64 c411_117_58
  | _ => entry 7114 c450_136_64 c411_117_58
private def pr39_19_6i : List AQInterval := [⟨0, 392, 2, 5055606, 6212424, 126682721296, 122693535806, 0⟩, ⟨1, 397, 2, 6212425, 7757972, 0, 0, 0⟩, ⟨2, 417, 2, 7757973, 8400000, 0, 0, 0⟩]
private theorem pr39_19_6ok : Graded 39 19 6 :=
  ⟨3, pr39_19_6, pr39_19_6i, by decide +kernel⟩

private def pr40_19_6 : Nat → Ticket 40 19 6
  | 0 => entry 586 c450_136_64 c410_117_58
  | _ => entry 5103 c299_96_46 c259_77_40
private def pr40_19_6i : List AQInterval := [⟨0, 393, 2, 5186677, 6332007, 93810642089, 90129073591, 0⟩, ⟨1, 250, 1, 6332008, 8400000, 79213969402, 77929328672, 0⟩]
private theorem pr40_19_6ok : Graded 40 19 6 :=
  ⟨2, pr40_19_6, pr40_19_6i, by decide +kernel⟩

private def pr41_19_6 : Nat → Ticket 41 19 6
  | 0 => entry 586 c450_136_64 c409_117_58
  | _ => entry 4287 c299_96_46 c258_77_40
private def pr41_19_6i : List AQInterval := [⟨0, 395, 2, 5317748, 6506564, 70237038532, 66610040965, 0⟩, ⟨1, 253, 1, 6506565, 8400000, 77022457781, 75807264976, 0⟩]
private theorem pr41_19_6ok : Graded 41 19 6 :=
  ⟨2, pr41_19_6, pr41_19_6i, by decide +kernel⟩

private def pr42_19_6 : Nat → Ticket 42 19 6
  | 0 => entry 586 c450_136_64 c408_117_58
  | _ => entry 4024 c299_96_46 c257_77_40
private def pr42_19_6i : List AQInterval := [⟨0, 396, 2, 5448819, 6610083, 41396704061, 38022162350, 0⟩, ⟨1, 254, 1, 6610084, 8400000, 72427173462, 71357711329, 0⟩]
private theorem pr42_19_6ok : Graded 42 19 6 :=
  ⟨2, pr42_19_6, pr42_19_6i, by decide +kernel⟩

private def pr43_19_6 : Nat → Ticket 43 19 6
  | 0 => entry 586 c450_136_64 c407_117_58
  | _ => entry 3611 c299_96_46 c256_77_40
private def pr43_19_6i : List AQInterval := [⟨0, 398, 2, 5579890, 6773769, 20662150284, 17506761877, 0⟩, ⟨1, 256, 1, 6773770, 8400000, 65855700548, 64868706292, 0⟩]
private theorem pr43_19_6ok : Graded 43 19 6 :=
  ⟨2, pr43_19_6, pr43_19_6i, by decide +kernel⟩

private def pr44_19_6 : Nat → Ticket 44 19 6
  | 0 => entry 586 c450_136_64 c406_117_58
  | _ => entry 3263 c299_96_46 c255_77_40
private def pr44_19_6i : List AQInterval := [⟨0, 399, 2, 5710961, 6860855, 0, 0, 0⟩, ⟨1, 257, 1, 6860856, 8400000, 69494955383, 68303672262, 0⟩]
private theorem pr44_19_6ok : Graded 44 19 6 :=
  ⟨2, pr44_19_6, pr44_19_6i, by decide +kernel⟩

private def pr45_19_6 : Nat → Ticket 45 19 6
  | 0 => entry 594 c450_144_69 c405_125_63
  | _ => entry 5463 c450_144_69 c405_125_63
private def pr45_19_6i : List AQInterval := [⟨0, 401, 2, 5842032, 6954685, 130876798419, 126282959956, 0⟩, ⟨1, 405, 2, 6954686, 8400000, 0, 0, 0⟩]
private theorem pr45_19_6ok : Graded 45 19 6 :=
  ⟨2, pr45_19_6, pr45_19_6i, by decide +kernel⟩

private def pr46_19_6 : Nat → Ticket 46 19 6
  | 0 => entry 594 c450_144_69 c404_125_63
  | _ => entry 5463 c450_144_69 c404_125_63
private def pr46_19_6i : List AQInterval := [⟨0, 402, 2, 5973103, 7085897, 90369583206, 86167083118, 0⟩, ⟨1, 406, 2, 7085898, 8400000, 0, 0, 0⟩]
private theorem pr46_19_6ok : Graded 46 19 6 :=
  ⟨2, pr46_19_6, pr46_19_6i, by decide +kernel⟩

private def pr47_19_6 : Nat → Ticket 47 19 6
  | 0 => entry 594 c450_144_69 c403_125_63
  | _ => entry 4139 c450_144_69 c403_125_63
private def pr47_19_6i : List AQInterval := [⟨0, 404, 2, 6104174, 7268734, 60868847158, 56997001998, 0⟩, ⟨1, 411, 2, 7268735, 8400000, 0, 0, 0⟩]
private theorem pr47_19_6ok : Graded 47 19 6 :=
  ⟨2, pr47_19_6, pr47_19_6i, by decide +kernel⟩

private def pr48_19_6 : Nat → Ticket 48 19 6
  | 0 => entry 594 c450_144_69 c402_125_63
  | _ => entry 3136 c450_144_69 c402_125_63
private def pr48_19_6i : List AQInterval := [⟨0, 405, 2, 6235245, 7381030, 25661137782, 22087730797, 0⟩, ⟨1, 413, 2, 7381031, 8400000, 0, 0, 0⟩]
private theorem pr48_19_6ok : Graded 48 19 6 :=
  ⟨2, pr48_19_6, pr48_19_6i, by decide +kernel⟩

private def pr49_19_6 : Nat → Ticket 49 19 6
  | 0 => entry 594 c450_144_69 c401_125_63
  | _ => entry 3136 c450_144_69 c401_125_63
private def pr49_19_6i : List AQInterval := [⟨0, 407, 2, 6366316, 7548153, 0, 0, 0⟩, ⟨1, 415, 2, 7548154, 8400000, 0, 0, 0⟩]
private theorem pr49_19_6ok : Graded 49 19 6 :=
  ⟨2, pr49_19_6, pr49_19_6i, by decide +kernel⟩

private def pr50_19_6 : Nat → Ticket 50 19 6
  | 0 => entry 594 c450_144_69 c400_125_63
  | _ => entry 3136 c450_144_69 c400_125_63
private def pr50_19_6i : List AQInterval := [⟨0, 408, 2, 6497387, 7617791, 0, 0, 0⟩, ⟨1, 416, 2, 7617792, 8400000, 0, 0, 0⟩]
private theorem pr50_19_6ok : Graded 50 19 6 :=
  ⟨2, pr50_19_6, pr50_19_6i, by decide +kernel⟩

private def pr51_19_6 : Nat → Ticket 51 19 6
  | 0 => entry 594 c450_144_69 c399_125_63
  | _ => entry 3136 c450_144_69 c399_125_63
private def pr51_19_6i : List AQInterval := [⟨0, 410, 2, 6628458, 7750962, 0, 0, 0⟩, ⟨1, 417, 2, 7750963, 8400000, 0, 0, 0⟩]
private theorem pr51_19_6ok : Graded 51 19 6 :=
  ⟨2, pr51_19_6, pr51_19_6i, by decide +kernel⟩

private def pr52_19_6 : Nat → Ticket 52 19 6
  | 0 => entry 594 c450_144_69 c398_125_63
  | _ => entry 3136 c450_144_69 c398_125_63
private def pr52_19_6i : List AQInterval := [⟨0, 411, 2, 6759529, 7810952, 0, 0, 0⟩, ⟨1, 418, 2, 7810953, 8400000, 0, 0, 0⟩]
private theorem pr52_19_6ok : Graded 52 19 6 :=
  ⟨2, pr52_19_6, pr52_19_6i, by decide +kernel⟩

private def pr53_19_6 : Nat → Ticket 53 19 6
  | 0 => entry 594 c450_144_69 c397_125_63
  | _ => entry 3136 c450_144_69 c397_125_63
private def pr53_19_6i : List AQInterval := [⟨0, 413, 2, 6890600, 7925772, 0, 0, 0⟩, ⟨1, 419, 2, 7925773, 8400000, 0, 0, 0⟩]
private theorem pr53_19_6ok : Graded 53 19 6 :=
  ⟨2, pr53_19_6, pr53_19_6i, by decide +kernel⟩

private def pr54_19_6 : Nat → Ticket 54 19 6
  | 0 => entry 594 c450_144_69 c396_125_63
  | _ => entry 2376 c450_144_69 c396_125_63
private def pr54_19_6i : List AQInterval := [⟨0, 414, 2, 7021671, 7978683, 0, 0, 0⟩, ⟨1, 420, 2, 7978684, 8400000, 0, 0, 0⟩]
private theorem pr54_19_6ok : Graded 54 19 6 :=
  ⟨2, pr54_19_6, pr54_19_6i, by decide +kernel⟩

private def pr55_19_6 : Nat → Ticket 55 19 6
  | 0 => entry 594 c450_144_69 c395_125_63
  | _ => entry 2376 c450_144_69 c395_125_63
private def pr55_19_6i : List AQInterval := [⟨0, 415, 2, 7152742, 8028628, 0, 0, 0⟩, ⟨1, 420, 2, 8028629, 8400000, 0, 0, 0⟩]
private theorem pr55_19_6ok : Graded 55 19 6 :=
  ⟨2, pr55_19_6, pr55_19_6i, by decide +kernel⟩

private def pr56_19_6 : Nat → Ticket 56 19 6
  | 0 => entry 594 c450_144_69 c394_125_63
  | _ => entry 2376 c450_144_69 c394_125_63
private def pr56_19_6i : List AQInterval := [⟨0, 417, 2, 7283813, 8123348, 0, 0, 0⟩, ⟨1, 421, 2, 8123349, 8400000, 0, 0, 0⟩]
private theorem pr56_19_6ok : Graded 56 19 6 :=
  ⟨2, pr56_19_6, pr56_19_6i, by decide +kernel⟩

private def pr57_19_6 : Nat → Ticket 57 19 6
  | 0 => entry 594 c450_144_69 c393_125_63
  | _ => entry 1800 c450_144_69 c393_125_63
private def pr57_19_6i : List AQInterval := [⟨0, 418, 2, 7414884, 8164252, 0, 0, 0⟩, ⟨1, 422, 2, 8164253, 8400000, 0, 0, 0⟩]
private theorem pr57_19_6ok : Graded 57 19 6 :=
  ⟨2, pr57_19_6, pr57_19_6i, by decide +kernel⟩

private def pr58_19_6 : Nat → Ticket 58 19 6
  | _ => entry 379 c283_96_46 c225_77_40
private def pr58_19_6i : List AQInterval := [⟨0, 253, 1, 7545955, 8400000, 26378536030, 25454909648, 0⟩]
private theorem pr58_19_6ok : Graded 58 19 6 :=
  ⟨1, pr58_19_6, pr58_19_6i, by decide +kernel⟩

private def pr59_19_6 : Nat → Ticket 59 19 6
  | _ => entry 389 c293_96_46 c234_77_40
private def pr59_19_6i : List AQInterval := [⟨0, 259, 1, 7677026, 8400000, 24688274177, 23988779464, 0⟩]
private theorem pr59_19_6ok : Graded 59 19 6 :=
  ⟨1, pr59_19_6, pr59_19_6i, by decide +kernel⟩

private def pr60_19_6 : Nat → Ticket 60 19 6
  | _ => entry 395 c299_96_46 c239_77_40
private def pr60_19_6i : List AQInterval := [⟨0, 263, 1, 7808097, 8400000, 23844952091, 23219707385, 0⟩]
private theorem pr60_19_6ok : Graded 60 19 6 :=
  ⟨1, pr60_19_6, pr60_19_6i, by decide +kernel⟩

theorem group_19_6 (d : Nat) (h1 : 13 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 19 6) : Graded d 19 6 := by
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
  | 13 => exact pr13_19_6ok
  | 14 => exact pr14_19_6ok
  | 15 => exact pr15_19_6ok
  | 16 => exact pr16_19_6ok
  | 17 => exact pr17_19_6ok
  | 18 => exact pr18_19_6ok
  | 19 => exact pr19_19_6ok
  | 20 => exact pr20_19_6ok
  | 21 => exact pr21_19_6ok
  | 22 => exact pr22_19_6ok
  | 23 => exact pr23_19_6ok
  | 24 => exact pr24_19_6ok
  | 25 => exact pr25_19_6ok
  | 26 => exact pr26_19_6ok
  | 27 => exact pr27_19_6ok
  | 28 => exact pr28_19_6ok
  | 29 => exact pr29_19_6ok
  | 30 => exact pr30_19_6ok
  | 31 => exact pr31_19_6ok
  | 32 => exact pr32_19_6ok
  | 33 => exact pr33_19_6ok
  | 34 => exact pr34_19_6ok
  | 35 => exact pr35_19_6ok
  | 36 => exact pr36_19_6ok
  | 37 => exact pr37_19_6ok
  | 38 => exact pr38_19_6ok
  | 39 => exact pr39_19_6ok
  | 40 => exact pr40_19_6ok
  | 41 => exact pr41_19_6ok
  | 42 => exact pr42_19_6ok
  | 43 => exact pr43_19_6ok
  | 44 => exact pr44_19_6ok
  | 45 => exact pr45_19_6ok
  | 46 => exact pr46_19_6ok
  | 47 => exact pr47_19_6ok
  | 48 => exact pr48_19_6ok
  | 49 => exact pr49_19_6ok
  | 50 => exact pr50_19_6ok
  | 51 => exact pr51_19_6ok
  | 52 => exact pr52_19_6ok
  | 53 => exact pr53_19_6ok
  | 54 => exact pr54_19_6ok
  | 55 => exact pr55_19_6ok
  | 56 => exact pr56_19_6ok
  | 57 => exact pr57_19_6ok
  | 58 => exact pr58_19_6ok
  | 59 => exact pr59_19_6ok
  | 60 => exact pr60_19_6ok
  | _ + 61 => omega

end
end Koala7049
