import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R8
import ProximityPrize.SubmissionLower.Bundle7049R9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr12_14_2 : Nat → Ticket 12 14 2
  | 0 => entry 586 c450_136_64 c438_122_62
  | 1 => entry 4761 c395_123_60 c383_109_58
  | 2 => entry 7114 c450_136_64 c438_122_62
  | _ => entry 9390 c450_136_64 c438_122_62
private def pr12_14_2i : List AQInterval := [⟨0, 370, 4, 1534239, 2150229, 0, 0, 0⟩, ⟨1, 321, 3, 2150230, 2941417, 44004900984, 40738660885, 0⟩, ⟨2, 375, 3, 2941418, 4479475, 125248136845, 120543716854, 0⟩, ⟨3, 331, 0, 4479476, 8400000, 1437788385613, 1437016759590, 0⟩]
private theorem pr12_14_2ok : Graded 12 14 2 :=
  ⟨4, pr12_14_2, pr12_14_2i, by decide +kernel⟩

private def pr13_14_2 : Nat → Ticket 13 14 2
  | 0 => entry 558 c435_123_60 c422_109_58
  | 1 => entry 6351 c435_123_60 c422_109_58
  | 2 => entry 9132 c412_123_60 c399_109_58
  | _ => entry 14553 c432_136_64 c419_122_62
private def pr13_14_2i : List AQInterval := [⟨0, 352, 3, 1665310, 2437195, 205757976595, 199719718344, 0⟩, ⟨1, 355, 3, 2437196, 3647860, 0, 0, 0⟩, ⟨2, 338, 2, 3647861, 6525798, 433195942713, 429868001227, 0⟩, ⟨3, 317, 0, 6525799, 8400000, 0, 0, 0⟩]
private theorem pr13_14_2ok : Graded 13 14 2 :=
  ⟨4, pr13_14_2, pr13_14_2i, by decide +kernel⟩

private def pr14_14_2 : Nat → Ticket 14 14 2
  | 0 => entry 535 c412_123_60 c398_109_58
  | 1 => entry 6088 c412_123_60 c398_109_58
  | _ => entry 10144 c450_144_69 c436_130_67
private def pr14_14_2i : List AQInterval := [⟨0, 338, 3, 1796381, 2545368, 169523933551, 164439255261, 0⟩, ⟨1, 340, 3, 2545369, 3626567, 0, 0, 0⟩, ⟨2, 386, 3, 3626568, 5797313, 0, 0, 0⟩, ⟨2, 331, 0, 5797314, 8400000, 0, 0, 0⟩]
private theorem pr14_14_2ok : Graded 14 14 2 :=
  ⟨3, pr14_14_2, pr14_14_2i, by decide +kernel⟩

private def pr15_14_2 : Nat → Ticket 15 14 2
  | 0 => entry 573 c450_123_60 c435_109_58
  | 1 => entry 5270 c450_123_60 c435_109_58
  | 2 => entry 9820 c342_123_60 c327_109_58
  | _ => entry 12962 c342_123_60 c327_109_58
private def pr15_14_2i : List AQInterval := [⟨0, 368, 3, 1927452, 2792091, 149230966799, 144515280931, 0⟩, ⟨1, 373, 3, 2792092, 3880826, 0, 0, 0⟩, ⟨2, 289, 2, 3880827, 6702422, 208203342659, 205903016213, 0⟩, ⟨3, 251, 0, 6702423, 8400000, 0, 0, 0⟩]
private theorem pr15_14_2ok : Graded 15 14 2 :=
  ⟨4, pr15_14_2, pr15_14_2i, by decide +kernel⟩

private def pr16_14_2 : Nat → Ticket 16 14 2
  | 0 => entry 558 c435_123_60 c419_109_58
  | 1 => entry 6351 c435_123_60 c419_109_58
  | 2 => entry 8776 c391_123_60 c375_109_58
  | _ => entry 14553 c432_136_64 c416_122_62
private def pr16_14_2i : List AQInterval := [⟨0, 359, 3, 2058523, 2896652, 103724803535, 99484554214, 0⟩, ⟨1, 363, 3, 2896653, 4036678, 0, 0, 0⟩, ⟨2, 327, 2, 4036679, 6814870, 303357252349, 300523305879, 0⟩, ⟨3, 317, 0, 6814871, 8400000, 0, 0, 0⟩]
private theorem pr16_14_2ok : Graded 16 14 2 :=
  ⟨4, pr16_14_2, pr16_14_2i, by decide +kernel⟩

private def pr17_14_2 : Nat → Ticket 17 14 2
  | 0 => entry 558 c435_123_60 c418_109_58
  | 1 => entry 6468 c432_136_64 c415_122_62
  | 2 => entry 8776 c391_123_60 c374_109_58
  | _ => entry 14553 c432_136_64 c415_122_62
private def pr17_14_2i : List AQInterval := [⟨0, 361, 3, 2189594, 3019187, 82863869484, 69157172646, 0⟩, ⟨1, 362, 3, 3019188, 4126565, 162894725411, 157231970293, 0⟩, ⟨2, 328, 2, 4126566, 6839061, 304134014721, 300961344683, 0⟩, ⟨3, 317, 0, 6839062, 8400000, 0, 0, 0⟩]
private theorem pr17_14_2ok : Graded 17 14 2 :=
  ⟨4, pr17_14_2, pr17_14_2i, by decide +kernel⟩

private def pr18_14_2 : Nat → Ticket 18 14 2
  | 0 => entry 518 c395_123_60 c377_109_58
  | 1 => entry 4084 c450_136_64 c432_122_62
  | 2 => entry 7211 c450_144_69 c432_130_67
  | _ => entry 9390 c450_136_64 c432_122_62
private def pr18_14_2i : List AQInterval := [⟨0, 333, 3, 2320665, 2962337, 43713845605, 38303475411, 0⟩, ⟨1, 376, 3, 2962338, 3697225, 270298515969, 260362712795, 0⟩, ⟨2, 388, 3, 3697226, 5248768, 64431511291, 59470071552, 0⟩, ⟨3, 360, 1, 5248769, 8400000, 1411546571561, 1407822834339, 0⟩]
private theorem pr18_14_2ok : Graded 18 14 2 :=
  ⟨4, pr18_14_2, pr18_14_2i, by decide +kernel⟩

private def pr19_14_2 : Nat → Ticket 19 14 2
  | 0 => entry 518 c395_123_60 c376_109_58
  | 1 => entry 4084 c450_136_64 c431_122_62
  | 2 => entry 7211 c450_144_69 c431_130_67
  | _ => entry 9390 c450_136_64 c431_122_62
private def pr19_14_2i : List AQInterval := [⟨0, 336, 3, 2451736, 3142643, 14761807294, 11493750880, 0⟩, ⟨1, 380, 3, 3142644, 4007106, 195375893728, 188271755838, 0⟩, ⟨2, 394, 3, 4007107, 5625824, 0, 0, 0⟩, ⟨3, 331, 0, 5625825, 8400000, 1948311806616, 1947474922588, 0⟩]
private theorem pr19_14_2ok : Graded 19 14 2 :=
  ⟨4, pr19_14_2, pr19_14_2i, by decide +kernel⟩

private def pr20_14_2 : Nat → Ticket 20 14 2
  | 0 => entry 518 c395_123_60 c375_109_58
  | 1 => entry 4084 c450_136_64 c430_122_62
  | 2 => entry 7211 c450_144_69 c430_130_67
  | _ => entry 9390 c450_136_64 c430_122_62
private def pr20_14_2i : List AQInterval := [⟨0, 338, 3, 2582807, 3255086, 0, 0, 0⟩, ⟨1, 381, 3, 3255087, 4083288, 143206859200, 137857085196, 0⟩, ⟨2, 395, 3, 4083289, 5658271, 0, 0, 0⟩, ⟨3, 328, 0, 5658272, 8400000, 2098857426114, 2098026068265, 0⟩]
private theorem pr20_14_2ok : Graded 20 14 2 :=
  ⟨4, pr20_14_2, pr20_14_2i, by decide +kernel⟩

private def pr21_14_2 : Nat → Ticket 21 14 2
  | 0 => entry 518 c395_123_60 c374_109_58
  | 1 => entry 4084 c450_136_64 c429_122_62
  | 2 => entry 7211 c450_144_69 c429_130_67
  | _ => entry 9390 c450_136_64 c429_122_62
private def pr21_14_2i : List AQInterval := [⟨0, 340, 3, 2713878, 3362845, 0, 0, 0⟩, ⟨1, 383, 3, 3362846, 4207426, 113162712052, 107591115702, 0⟩, ⟨2, 397, 3, 4207427, 5747716, 0, 0, 0⟩, ⟨3, 362, 1, 5747717, 8400000, 1264087907044, 1262111719359, 0⟩]
private theorem pr21_14_2ok : Graded 21 14 2 :=
  ⟨4, pr21_14_2, pr21_14_2i, by decide +kernel⟩

private def pr22_14_2 : Nat → Ticket 22 14 2
  | 0 => entry 558 c435_123_60 c413_109_58
  | 1 => entry 6468 c432_136_64 c410_122_62
  | 2 => entry 8776 c391_123_60 c369_109_58
  | _ => entry 14553 c432_136_64 c410_122_62
private def pr22_14_2i : List AQInterval := [⟨0, 372, 3, 2844949, 3630490, 0, 0, 0⟩, ⟨1, 372, 3, 3630491, 4737110, 0, 0, 0⟩, ⟨2, 335, 2, 4737111, 7514964, 191235598787, 188500991243, 0⟩, ⟨3, 317, 0, 7514965, 8400000, 0, 0, 0⟩]
private theorem pr22_14_2ok : Graded 22 14 2 :=
  ⟨4, pr22_14_2, pr22_14_2i, by decide +kernel⟩

private def pr23_14_2 : Nat → Ticket 23 14 2
  | 0 => entry 558 c435_123_60 c412_109_58
  | 1 => entry 6468 c432_136_64 c409_122_62
  | 2 => entry 8505 c375_123_60 c352_109_58
  | _ => entry 14553 c432_136_64 c409_122_62
private def pr23_14_2i : List AQInterval := [⟨0, 374, 3, 2976020, 3726640, 0, 0, 0⟩, ⟨1, 374, 3, 3726641, 4831156, 0, 0, 0⟩, ⟨2, 326, 2, 4831157, 7606835, 151868768968, 149036795654, 0⟩, ⟨3, 317, 0, 7606836, 8400000, 0, 0, 0⟩]
private theorem pr23_14_2ok : Graded 23 14 2 :=
  ⟨4, pr23_14_2, pr23_14_2i, by decide +kernel⟩

private def pr24_14_2 : Nat → Ticket 24 14 2
  | 0 => entry 558 c435_123_60 c411_109_58
  | 1 => entry 6468 c432_136_64 c408_122_62
  | 2 => entry 8505 c375_123_60 c351_109_58
  | _ => entry 14553 c432_136_64 c408_122_62
private def pr24_14_2i : List AQInterval := [⟨0, 377, 3, 3107091, 3858207, 0, 0, 0⟩, ⟨1, 376, 3, 3858208, 4921631, 0, 0, 0⟩, ⟨2, 327, 2, 4921632, 7696196, 136168176766, 133570877230, 0⟩, ⟨3, 317, 0, 7696197, 8400000, 0, 0, 0⟩]
private theorem pr24_14_2ok : Graded 24 14 2 :=
  ⟨4, pr24_14_2, pr24_14_2i, by decide +kernel⟩

private def pr25_14_2 : Nat → Ticket 25 14 2
  | 0 => entry 586 c450_136_64 c425_122_62
  | 1 => entry 4084 c450_136_64 c425_122_62
  | _ => entry 7114 c450_136_64 c425_122_62
private def pr25_14_2i : List AQInterval := [⟨0, 390, 3, 3238162, 3849556, 277768131273, 264059984536, 0⟩, ⟨1, 391, 3, 3849557, 4681047, 0, 0, 0⟩, ⟨2, 405, 3, 4681048, 5900118, 0, 0, 0⟩, ⟨2, 396, 2, 5900119, 8400000, 417352801295, 413828163887, 0⟩]
private theorem pr25_14_2ok : Graded 25 14 2 :=
  ⟨3, pr25_14_2, pr25_14_2i, by decide +kernel⟩

private def pr26_14_2 : Nat → Ticket 26 14 2
  | 0 => entry 586 c450_136_64 c424_122_62
  | 1 => entry 5390 c450_136_64 c424_122_62
  | _ => entry 7114 c450_136_64 c424_122_62
private def pr26_14_2i : List AQInterval := [⟨0, 392, 3, 3369233, 4049299, 205393500295, 198346068099, 0⟩, ⟨1, 393, 3, 4049300, 4989679, 0, 0, 0⟩, ⟨2, 411, 3, 4989680, 6140580, 0, 0, 0⟩, ⟨2, 399, 2, 6140581, 8400000, 340689597453, 337456746594, 0⟩]
private theorem pr26_14_2ok : Graded 26 14 2 :=
  ⟨3, pr26_14_2, pr26_14_2i, by decide +kernel⟩

private def pr27_14_2 : Nat → Ticket 27 14 2
  | 0 => entry 586 c450_136_64 c423_122_62
  | 1 => entry 4084 c450_136_64 c423_122_62
  | _ => entry 7114 c450_136_64 c423_122_62
private def pr27_14_2i : List AQInterval := [⟨0, 394, 3, 3500304, 4202857, 152743624412, 146189241531, 0⟩, ⟨1, 397, 3, 4202858, 4997706, 0, 0, 0⟩, ⟨2, 410, 3, 4997707, 6067056, 0, 0, 0⟩, ⟨2, 398, 2, 6067057, 8400000, 465279808158, 459965121836, 0⟩]
private theorem pr27_14_2ok : Graded 27 14 2 :=
  ⟨3, pr27_14_2, pr27_14_2i, by decide +kernel⟩

private def pr28_14_2 : Nat → Ticket 28 14 2
  | 0 => entry 586 c450_136_64 c422_122_62
  | 1 => entry 5390 c450_136_64 c422_122_62
  | _ => entry 7114 c450_136_64 c422_122_62
private def pr28_14_2i : List AQInterval := [⟨0, 396, 3, 3631375, 4340820, 107051554358, 101061179503, 0⟩, ⟨1, 398, 3, 4340821, 5216497, 0, 0, 0⟩, ⟨2, 414, 3, 5216498, 6199487, 0, 0, 0⟩, ⟨2, 399, 2, 6199488, 8400000, 393802052124, 389653280285, 0⟩]
private theorem pr28_14_2ok : Graded 28 14 2 :=
  ⟨3, pr28_14_2, pr28_14_2i, by decide +kernel⟩

private def pr29_14_2 : Nat → Ticket 29 14 2
  | 0 => entry 586 c450_136_64 c421_122_62
  | 1 => entry 5541 c345_112_54 c316_98_52
  | _ => entry 8294 c395_123_60 c366_109_58
private def pr29_14_2i : List AQInterval := [⟨0, 399, 3, 3762446, 4520369, 72839345160, 67451842044, 0⟩, ⟨1, 298, 2, 4520370, 5818337, 79691578447, 77734391210, 0⟩, ⟨2, 352, 2, 5818338, 8400000, 5237901209, 3218098472, 0⟩]
private theorem pr29_14_2ok : Graded 29 14 2 :=
  ⟨3, pr29_14_2, pr29_14_2i, by decide +kernel⟩

private def pr30_14_2 : Nat → Ticket 30 14 2
  | 0 => entry 586 c450_136_64 c420_122_62
  | 1 => entry 5541 c345_112_54 c315_98_52
  | _ => entry 9390 c450_136_64 c420_122_62
private def pr30_14_2i : List AQInterval := [⟨0, 401, 3, 3893517, 4643380, 34480994431, 29611006185, 0⟩, ⟨1, 300, 2, 4643381, 6016944, 61571152090, 59807022632, 0⟩, ⟨2, 393, 2, 6016945, 8400000, 465426493127, 456561942624, 0⟩]
private theorem pr30_14_2ok : Graded 30 14 2 :=
  ⟨3, pr30_14_2, pr30_14_2i, by decide +kernel⟩

private def pr31_14_2 : Nat → Ticket 31 14 2
  | 0 => entry 586 c450_136_64 c419_122_62
  | 1 => entry 5541 c345_112_54 c314_98_52
  | _ => entry 9390 c450_136_64 c419_122_62
private def pr31_14_2i : List AQInterval := [⟨0, 403, 3, 4024588, 4758893, 0, 0, 0⟩, ⟨1, 301, 2, 4758894, 6130775, 39902496229, 38185427321, 0⟩, ⟨2, 394, 2, 6130776, 8400000, 405188838378, 399612894193, 0⟩]
private theorem pr31_14_2ok : Graded 31 14 2 :=
  ⟨3, pr31_14_2, pr31_14_2i, by decide +kernel⟩

private def pr32_14_2 : Nat → Ticket 32 14 2
  | 0 => entry 586 c450_136_64 c418_122_62
  | 1 => entry 5541 c345_112_54 c313_98_52
  | _ => entry 9390 c450_136_64 c418_122_62
private def pr32_14_2i : List AQInterval := [⟨0, 405, 3, 4155659, 4861468, 0, 0, 0⟩, ⟨1, 302, 2, 4861469, 6223508, 24493538803, 22932122503, 0⟩, ⟨2, 395, 2, 6223509, 8400000, 385095666266, 379930318502, 0⟩]
private theorem pr32_14_2ok : Graded 32 14 2 :=
  ⟨3, pr32_14_2, pr32_14_2i, by decide +kernel⟩

private def pr33_14_2 : Nat → Ticket 33 14 2
  | 0 => entry 594 c450_144_69 c417_130_67
  | 1 => entry 4509 c450_144_69 c417_130_67
  | _ => entry 8776 c391_123_60 c358_109_58
private def pr33_14_2i : List AQInterval := [⟨0, 407, 3, 4286730, 4966900, 73648153792, 68168051040, 0⟩, ⟨1, 410, 3, 4966901, 5723468, 0, 0, 0⟩, ⟨2, 346, 2, 5723469, 8400000, 42282845050, 40182283484, 0⟩]
private theorem pr33_14_2ok : Graded 33 14 2 :=
  ⟨3, pr33_14_2, pr33_14_2i, by decide +kernel⟩

private def pr34_14_2 : Nat → Ticket 34 14 2
  | 0 => entry 594 c450_144_69 c416_130_67
  | 1 => entry 5541 c345_112_54 c311_98_52
  | _ => entry 7114 c450_136_64 c416_122_62
private def pr34_14_2i : List AQInterval := [⟨0, 410, 3, 4417801, 5150556, 32482605765, 27519005308, 0⟩, ⟨1, 305, 2, 5150557, 6471036, 0, 0, 0⟩, ⟨2, 399, 2, 6471037, 8400000, 362636600723, 356842202300, 0⟩]
private theorem pr34_14_2ok : Graded 34 14 2 :=
  ⟨3, pr34_14_2, pr34_14_2i, by decide +kernel⟩

private def pr35_14_2 : Nat → Ticket 35 14 2
  | 0 => entry 594 c450_144_69 c415_130_67
  | 1 => entry 4509 c450_144_69 c415_130_67
  | _ => entry 8776 c391_123_60 c356_109_58
private def pr35_14_2i : List AQInterval := [⟨0, 412, 3, 4548872, 5269944, 0, 0, 0⟩, ⟨1, 416, 3, 5269945, 5959722, 0, 0, 0⟩, ⟨2, 348, 2, 5959723, 8400000, 0, 0, 0⟩]
private theorem pr35_14_2ok : Graded 35 14 2 :=
  ⟨3, pr35_14_2, pr35_14_2i, by decide +kernel⟩

private def pr36_14_2 : Nat → Ticket 36 14 2
  | 0 => entry 594 c450_144_69 c414_130_67
  | 1 => entry 4509 c450_144_69 c414_130_67
  | _ => entry 8776 c391_123_60 c355_109_58
private def pr36_14_2i : List AQInterval := [⟨0, 414, 3, 4679943, 5369673, 0, 0, 0⟩, ⟨1, 417, 3, 5369674, 5973667, 0, 0, 0⟩, ⟨2, 348, 2, 5973668, 8400000, 371660190, 0, 0⟩]
private theorem pr36_14_2ok : Graded 36 14 2 :=
  ⟨3, pr36_14_2, pr36_14_2i, by decide +kernel⟩

private def pr37_14_2 : Nat → Ticket 37 14 2
  | 0 => entry 594 c450_144_69 c413_130_67
  | 1 => entry 4198 c345_112_54 c308_98_52
  | _ => entry 4761 c395_123_60 c358_109_58
private def pr37_14_2i : List AQInterval := [⟨0, 416, 3, 4811014, 5460945, 0, 0, 0⟩, ⟨1, 310, 2, 5460946, 6486931, 0, 0, 0⟩, ⟨2, 362, 2, 6486932, 8400000, 0, 0, 0⟩]
private theorem pr37_14_2ok : Graded 37 14 2 :=
  ⟨3, pr37_14_2, pr37_14_2i, by decide +kernel⟩

private def pr38_14_2 : Nat → Ticket 38 14 2
  | 0 => entry 594 c450_144_69 c412_130_67
  | 1 => entry 5541 c345_112_54 c307_98_52
  | _ => entry 7114 c450_136_64 c412_122_62
private def pr38_14_2i : List AQInterval := [⟨0, 418, 3, 4942085, 5546402, 0, 0, 0⟩, ⟨1, 309, 2, 5546403, 6639405, 0, 0, 0⟩, ⟨2, 400, 2, 6639406, 8400000, 371183804310, 363541964595, 0⟩]
private theorem pr38_14_2ok : Graded 38 14 2 :=
  ⟨3, pr38_14_2, pr38_14_2i, by decide +kernel⟩

private def pr39_14_2 : Nat → Ticket 39 14 2
  | 0 => entry 594 c450_144_69 c411_130_67
  | 1 => entry 4198 c345_112_54 c306_98_52
  | _ => entry 4761 c395_123_60 c356_109_58
private def pr39_14_2i : List AQInterval := [⟨0, 421, 3, 5073156, 5663226, 0, 0, 0⟩, ⟨1, 312, 2, 5663227, 6571830, 0, 0, 0⟩, ⟨2, 363, 2, 6571831, 8400000, 0, 0, 0⟩]
private theorem pr39_14_2ok : Graded 39 14 2 :=
  ⟨3, pr39_14_2, pr39_14_2i, by decide +kernel⟩

private def pr40_14_2 : Nat → Ticket 40 14 2
  | 0 => entry 457 c345_112_54 c305_98_52
  | 1 => entry 4761 c395_123_60 c355_109_58
  | _ => entry 7114 c450_136_64 c410_122_62
private def pr40_14_2i : List AQInterval := [⟨0, 316, 2, 5204227, 5856078, 71058997565, 67883111122, 0⟩, ⟨1, 351, 2, 5856079, 7050916, 168638505883, 163487159832, 0⟩, ⟨2, 407, 2, 7050917, 8400000, 277317405070, 271565754136, 0⟩]
private theorem pr40_14_2ok : Graded 40 14 2 :=
  ⟨3, pr40_14_2, pr40_14_2i, by decide +kernel⟩

private def pr41_14_2 : Nat → Ticket 41 14 2
  | 0 => entry 457 c345_112_54 c304_98_52
  | 1 => entry 4761 c395_123_60 c354_109_58
  | _ => entry 7114 c450_136_64 c409_122_62
private def pr41_14_2i : List AQInterval := [⟨0, 317, 2, 5335298, 6052727, 36441070777, 34663441768, 0⟩, ⟨1, 353, 2, 6052728, 7417243, 89748490187, 87064427804, 0⟩, ⟨2, 413, 2, 7417244, 8400000, 194278118961, 190014359270, 0⟩]
private theorem pr41_14_2ok : Graded 41 14 2 :=
  ⟨3, pr41_14_2, pr41_14_2i, by decide +kernel⟩

private def pr42_14_2 : Nat → Ticket 42 14 2
  | 0 => entry 468 c356_112_54 c314_98_52
  | 1 => entry 5851 c391_123_60 c349_109_58
  | _ => entry 6468 c432_136_64 c390_122_62
private def pr42_14_2i : List AQInterval := [⟨0, 328, 2, 5466369, 6173324, 65770138359, 63406923941, 0⟩, ⟨1, 351, 2, 6173325, 7814491, 40975923505, 38586812892, 0⟩, ⟨2, 404, 2, 7814492, 8400000, 0, 0, 0⟩]
private theorem pr42_14_2ok : Graded 42 14 2 :=
  ⟨3, pr42_14_2, pr42_14_2i, by decide +kernel⟩

private def pr43_14_2 : Nat → Ticket 43 14 2
  | 0 => entry 457 c345_112_54 c302_98_52
  | 1 => entry 4761 c395_123_60 c352_109_58
  | _ => entry 7114 c450_136_64 c407_122_62
private def pr43_14_2i : List AQInterval := [⟨0, 320, 2, 5597440, 6343335, 0, 0, 0⟩, ⟨1, 357, 2, 6343336, 7823477, 34087477001, 31831435220, 0⟩, ⟨2, 418, 2, 7823478, 8400000, 77443004396, 74167301880, 0⟩]
private theorem pr43_14_2ok : Graded 43 14 2 :=
  ⟨3, pr43_14_2, pr43_14_2i, by decide +kernel⟩

private def pr44_14_2 : Nat → Ticket 44 14 2
  | 0 => entry 457 c345_112_54 c301_98_52
  | 1 => entry 4761 c395_123_60 c351_109_58
  | _ => entry 7114 c450_136_64 c406_122_62
private def pr44_14_2i : List AQInterval := [⟨0, 322, 2, 5728511, 6456253, 0, 0, 0⟩, ⟨1, 358, 2, 6456254, 7924996, 10775095200, 8714819366, 0⟩, ⟨2, 419, 2, 7924997, 8400000, 51848156438, 48770935086, 0⟩]
private theorem pr44_14_2ok : Graded 44 14 2 :=
  ⟨3, pr44_14_2, pr44_14_2i, by decide +kernel⟩

private def pr45_14_2 : Nat → Ticket 45 14 2
  | 0 => entry 465 c342_123_60 c297_109_58
  | 1 => entry 4810 c400_123_60 c355_109_58
  | _ => entry 9820 c342_123_60 c297_109_58
private def pr45_14_2i : List AQInterval := [⟨0, 321, 2, 5859582, 6661335, 46197273337, 43520704147, 0⟩, ⟨1, 364, 2, 6661336, 8142216, 0, 0, 0⟩, ⟨2, 291, 1, 8142217, 8400000, 376123895415, 374084356541, 0⟩]
private theorem pr45_14_2ok : Graded 45 14 2 :=
  ⟨3, pr45_14_2, pr45_14_2i, by decide +kernel⟩

private def pr46_14_2 : Nat → Ticket 46 14 2
  | 0 => entry 457 c345_112_54 c299_98_52
  | 1 => entry 4761 c395_123_60 c349_109_58
  | _ => entry 5390 c450_136_64 c404_122_62
private def pr46_14_2i : List AQInterval := [⟨0, 324, 2, 5990653, 6549098, 0, 0, 0⟩, ⟨1, 358, 2, 6549099, 7872047, 0, 0, 0⟩, ⟨2, 418, 2, 7872048, 8400000, 94640537816, 91004184397, 0⟩]
private theorem pr46_14_2ok : Graded 46 14 2 :=
  ⟨3, pr46_14_2, pr46_14_2i, by decide +kernel⟩

private def pr47_14_2 : Nat → Ticket 47 14 2
  | 0 => entry 498 c375_123_60 c328_109_58
  | _ => entry 6088 c412_123_60 c365_109_58
private def pr47_14_2i : List AQInterval := [⟨0, 347, 2, 6121724, 6858605, 106919126261, 102299315275, 0⟩, ⟨1, 374, 2, 6858606, 8400000, 5347483723, 3190700831, 0⟩]
private theorem pr47_14_2ok : Graded 47 14 2 :=
  ⟨2, pr47_14_2, pr47_14_2i, by decide +kernel⟩

private def pr48_14_2 : Nat → Ticket 48 14 2
  | 0 => entry 498 c375_123_60 c327_109_58
  | _ => entry 4312 c432_136_64 c384_122_62
private def pr48_14_2i : List AQInterval := [⟨0, 350, 2, 6252795, 7128091, 84548613419, 81578231190, 0⟩, ⟨1, 394, 2, 7128092, 8400000, 263922141879, 255831889472, 0⟩]
private theorem pr48_14_2ok : Graded 48 14 2 :=
  ⟨2, pr48_14_2, pr48_14_2i, by decide +kernel⟩

private def pr49_14_2 : Nat → Ticket 49 14 2
  | 0 => entry 486 c363_123_60 c314_109_58
  | _ => entry 5900 c363_123_60 c314_109_58
private def pr49_14_2i : List AQInterval := [⟨0, 343, 2, 6383866, 7384479, 1342140021, 0, 0⟩, ⟨1, 344, 2, 7384480, 8400000, 0, 0, 0⟩]
private theorem pr49_14_2ok : Graded 49 14 2 :=
  ⟨2, pr49_14_2, pr49_14_2i, by decide +kernel⟩

private def pr50_14_2 : Nat → Ticket 50 14 2
  | 0 => entry 498 c375_123_60 c325_109_58
  | _ => entry 2875 c432_136_64 c382_122_62
private def pr50_14_2i : List AQInterval := [⟨0, 353, 2, 6514937, 7478721, 23382763955, 21107985944, 0⟩, ⟨1, 400, 2, 7478722, 8400000, 170590272988, 165735373586, 0⟩]
private theorem pr50_14_2ok : Graded 50 14 2 :=
  ⟨2, pr50_14_2, pr50_14_2i, by decide +kernel⟩

private def pr51_14_2 : Nat → Ticket 51 14 2
  | 0 => entry 514 c378_136_64 c327_122_62
  | _ => entry 2712 c378_136_64 c327_122_62
private def pr51_14_2i : List AQInterval := [⟨0, 357, 2, 6646008, 7667057, 166790355923, 160004459901, 0⟩, ⟨1, 363, 2, 7667058, 8400000, 0, 0, 0⟩]
private theorem pr51_14_2ok : Graded 51 14 2 :=
  ⟨2, pr51_14_2, pr51_14_2i, by decide +kernel⟩

private def pr52_14_2 : Nat → Ticket 52 14 2
  | 0 => entry 518 c395_123_60 c343_109_58
  | _ => entry 3829 c395_123_60 c343_109_58
private def pr52_14_2i : List AQInterval := [⟨0, 369, 2, 6777079, 7532014, 62193887114, 59385184275, 0⟩, ⟨1, 370, 2, 7532015, 8400000, 0, 0, 0⟩]
private theorem pr52_14_2ok : Graded 52 14 2 :=
  ⟨2, pr52_14_2, pr52_14_2i, by decide +kernel⟩

private def pr53_14_2 : Nat → Ticket 53 14 2
  | 0 => entry 514 c378_136_64 c325_122_62
  | _ => entry 3579 c378_136_64 c325_122_62
private def pr53_14_2i : List AQInterval := [⟨0, 360, 2, 6908150, 8126450, 59798316168, 57188550670, 0⟩, ⟨1, 368, 2, 8126451, 8400000, 0, 0, 0⟩]
private theorem pr53_14_2ok : Graded 53 14 2 :=
  ⟨2, pr53_14_2, pr53_14_2i, by decide +kernel⟩

private def pr54_14_2 : Nat → Ticket 54 14 2
  | 0 => entry 530 c394_136_64 c340_122_62
  | _ => entry 4312 c432_136_64 c378_122_62
private def pr54_14_2i : List AQInterval := [⟨0, 372, 2, 7039221, 8143154, 110678603636, 107225101535, 0⟩, ⟨1, 408, 2, 8143155, 8400000, 0, 0, 0⟩]
private theorem pr54_14_2ok : Graded 54 14 2 :=
  ⟨2, pr54_14_2, pr54_14_2i, by decide +kernel⟩

private def pr55_14_2 : Nat → Ticket 55 14 2
  | _ => entry 514 c378_136_64 c323_122_62
private def pr55_14_2i : List AQInterval := [⟨0, 363, 2, 7170292, 8400000, 0, 0, 0⟩]
private theorem pr55_14_2ok : Graded 55 14 2 :=
  ⟨1, pr55_14_2, pr55_14_2i, by decide +kernel⟩

private def pr56_14_2 : Nat → Ticket 56 14 2
  | _ => entry 530 c394_136_64 c338_122_62
private def pr56_14_2i : List AQInterval := [⟨0, 374, 2, 7301363, 8400000, 19290694017, 16783641910, 0⟩]
private theorem pr56_14_2ok : Graded 56 14 2 :=
  ⟨1, pr56_14_2, pr56_14_2i, by decide +kernel⟩

private def pr57_14_2 : Nat → Ticket 57 14 2
  | _ => entry 551 c415_136_64 c358_122_62
private def pr57_14_2i : List AQInterval := [⟨0, 391, 2, 7432434, 8400000, 140197855867, 136394052177, 0⟩]
private theorem pr57_14_2ok : Graded 57 14 2 :=
  ⟨1, pr57_14_2, pr57_14_2i, by decide +kernel⟩

private def pr58_14_2 : Nat → Ticket 58 14 2
  | _ => entry 571 c427_144_69 c369_130_67
private def pr58_14_2i : List AQInterval := [⟨0, 398, 2, 7563505, 8400000, 200549471126, 196025742524, 0⟩]
private theorem pr58_14_2ok : Graded 58 14 2 :=
  ⟨1, pr58_14_2, pr58_14_2i, by decide +kernel⟩

private def pr59_14_2 : Nat → Ticket 59 14 2
  | _ => entry 571 c427_144_69 c368_130_67
private def pr59_14_2i : List AQInterval := [⟨0, 399, 2, 7694576, 8400000, 138371687819, 134316933632, 0⟩]
private theorem pr59_14_2ok : Graded 59 14 2 :=
  ⟨1, pr59_14_2, pr59_14_2i, by decide +kernel⟩

private def pr60_14_2 : Nat → Ticket 60 14 2
  | _ => entry 571 c427_144_69 c367_130_67
private def pr60_14_2i : List AQInterval := [⟨0, 401, 2, 7825647, 8400000, 95514714407, 91554778946, 0⟩]
private theorem pr60_14_2ok : Graded 60 14 2 :=
  ⟨1, pr60_14_2, pr60_14_2i, by decide +kernel⟩

theorem group_14_2 (d : Nat) (h1 : 12 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 14 2) : Graded d 14 2 := by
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
  | 12 => exact pr12_14_2ok
  | 13 => exact pr13_14_2ok
  | 14 => exact pr14_14_2ok
  | 15 => exact pr15_14_2ok
  | 16 => exact pr16_14_2ok
  | 17 => exact pr17_14_2ok
  | 18 => exact pr18_14_2ok
  | 19 => exact pr19_14_2ok
  | 20 => exact pr20_14_2ok
  | 21 => exact pr21_14_2ok
  | 22 => exact pr22_14_2ok
  | 23 => exact pr23_14_2ok
  | 24 => exact pr24_14_2ok
  | 25 => exact pr25_14_2ok
  | 26 => exact pr26_14_2ok
  | 27 => exact pr27_14_2ok
  | 28 => exact pr28_14_2ok
  | 29 => exact pr29_14_2ok
  | 30 => exact pr30_14_2ok
  | 31 => exact pr31_14_2ok
  | 32 => exact pr32_14_2ok
  | 33 => exact pr33_14_2ok
  | 34 => exact pr34_14_2ok
  | 35 => exact pr35_14_2ok
  | 36 => exact pr36_14_2ok
  | 37 => exact pr37_14_2ok
  | 38 => exact pr38_14_2ok
  | 39 => exact pr39_14_2ok
  | 40 => exact pr40_14_2ok
  | 41 => exact pr41_14_2ok
  | 42 => exact pr42_14_2ok
  | 43 => exact pr43_14_2ok
  | 44 => exact pr44_14_2ok
  | 45 => exact pr45_14_2ok
  | 46 => exact pr46_14_2ok
  | 47 => exact pr47_14_2ok
  | 48 => exact pr48_14_2ok
  | 49 => exact pr49_14_2ok
  | 50 => exact pr50_14_2ok
  | 51 => exact pr51_14_2ok
  | 52 => exact pr52_14_2ok
  | 53 => exact pr53_14_2ok
  | 54 => exact pr54_14_2ok
  | 55 => exact pr55_14_2ok
  | 56 => exact pr56_14_2ok
  | 57 => exact pr57_14_2ok
  | 58 => exact pr58_14_2ok
  | 59 => exact pr59_14_2ok
  | 60 => exact pr60_14_2ok
  | _ + 61 => omega

end
end Koala7049
