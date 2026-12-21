import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R35
import ProximityPrize.SubmissionLower.Bundle7049R5
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr13_14_1 : Nat → Ticket 13 14 1
  | 0 => entry 558 c435_123_60 c422_109_59
  | 1 => entry 6351 c435_123_60 c422_109_59
  | 2 => entry 9132 c412_123_60 c399_109_59
  | _ => entry 14553 c432_136_64 c419_122_63
private def pr13_14_1i : List AQInterval := [⟨0, 353, 3, 1665233, 2437195, 237826384244, 235335933204, 0⟩, ⟨1, 356, 3, 2437196, 3647860, 9246794976, 7002435936, 0⟩, ⟨3, 338, 2, 3647861, 6525798, 698749191026, 696786594542, 0⟩, ⟨3, 317, 0, 6525799, 8400000, 0, 0, 0⟩]
private theorem pr13_14_1ok : Graded 13 14 1 :=
  ⟨4, pr13_14_1, pr13_14_1i, by decide +kernel⟩

private def pr14_14_1 : Nat → Ticket 14 14 1
  | 0 => entry 535 c412_123_60 c398_109_59
  | 1 => entry 6088 c412_123_60 c398_109_59
  | _ => entry 10144 c450_144_69 c436_130_68
private def pr14_14_1i : List AQInterval := [⟨0, 339, 3, 1796304, 2545368, 185454483720, 183141219719, 0⟩, ⟨1, 341, 3, 2545369, 3626567, 0, 0, 0⟩, ⟨2, 387, 3, 3626568, 5797313, 64825635595, 61755883987, 0⟩, ⟨2, 331, 0, 5797314, 8400000, 0, 0, 0⟩]
private theorem pr14_14_1ok : Graded 14 14 1 :=
  ⟨3, pr14_14_1, pr14_14_1i, by decide +kernel⟩

private def pr15_14_1 : Nat → Ticket 15 14 1
  | 0 => entry 573 c450_123_60 c435_109_59
  | 1 => entry 5270 c450_123_60 c435_109_59
  | 2 => entry 9820 c342_123_60 c327_109_59
  | _ => entry 12962 c342_123_60 c327_109_59
private def pr15_14_1i : List AQInterval := [⟨0, 369, 3, 1927375, 2792091, 194022267044, 191453066564, 0⟩, ⟨1, 374, 3, 2792092, 3880826, 0, 0, 0⟩, ⟨3, 289, 2, 3880827, 6702422, 313537908085, 312279214621, 0⟩, ⟨3, 251, 0, 6702423, 8400000, 0, 0, 0⟩]
private theorem pr15_14_1ok : Graded 15 14 1 :=
  ⟨4, pr15_14_1, pr15_14_1i, by decide +kernel⟩

private def pr16_14_1 : Nat → Ticket 16 14 1
  | 0 => entry 518 c395_123_60 c379_109_59
  | 1 => entry 4761 c395_123_60 c379_109_59
  | 2 => entry 7211 c450_144_69 c434_130_68
  | _ => entry 9390 c450_136_64 c434_122_63
private def pr16_14_1i : List AQInterval := [⟨0, 330, 3, 2058446, 2705738, 140745874948, 138560653893, 0⟩, ⟨1, 332, 3, 2705739, 3511870, 0, 0, 0⟩, ⟨2, 386, 3, 3511871, 5077537, 164355105981, 161187901941, 0⟩, ⟨3, 331, 0, 5077538, 8400000, 2186082800000, 2185339531848, 0⟩]
private theorem pr16_14_1ok : Graded 16 14 1 :=
  ⟨4, pr16_14_1, pr16_14_1i, by decide +kernel⟩

private def pr17_14_1 : Nat → Ticket 17 14 1
  | 0 => entry 558 c435_123_60 c418_109_59
  | 1 => entry 6468 c432_136_64 c415_122_63
  | 2 => entry 8776 c391_123_60 c374_109_59
  | _ => entry 14553 c432_136_64 c415_122_63
private def pr17_14_1i : List AQInterval := [⟨0, 362, 3, 2189517, 3019187, 117581619316, 115160074036, 0⟩, ⟨1, 363, 3, 3019188, 4126565, 184194326471, 181436248783, 0⟩, ⟨3, 336, 2, 4126566, 6839061, 395571161845, 393848131129, 0⟩, ⟨3, 317, 0, 6839062, 8400000, 0, 0, 0⟩]
private theorem pr17_14_1ok : Graded 17 14 1 :=
  ⟨4, pr17_14_1, pr17_14_1i, by decide +kernel⟩

private def pr18_14_1 : Nat → Ticket 18 14 1
  | 0 => entry 518 c395_123_60 c377_109_59
  | 1 => entry 4084 c450_136_64 c432_122_63
  | 2 => entry 7211 c450_144_69 c432_130_68
  | _ => entry 9390 c450_136_64 c432_122_63
private def pr18_14_1i : List AQInterval := [⟨0, 334, 3, 2320588, 2962337, 79356848048, 77210956170, 0⟩, ⟨1, 377, 3, 2962338, 3697225, 310372591892, 307344234876, 0⟩, ⟨2, 389, 3, 3697226, 5248768, 123408705980, 120255423716, 0⟩, ⟨3, 359, 1, 5248769, 8400000, 1406135357080, 1404664177556, 0⟩]
private theorem pr18_14_1ok : Graded 18 14 1 :=
  ⟨4, pr18_14_1, pr18_14_1i, by decide +kernel⟩

private def pr19_14_1 : Nat → Ticket 19 14 1
  | 0 => entry 518 c395_123_60 c376_109_59
  | 1 => entry 4084 c450_136_64 c431_122_63
  | 2 => entry 7211 c450_144_69 c431_130_68
  | _ => entry 9390 c450_136_64 c431_122_63
private def pr19_14_1i : List AQInterval := [⟨0, 337, 3, 2451659, 3142643, 50404848048, 48268799850, 0⟩, ⟨1, 381, 3, 3142644, 4007106, 232458370241, 229479154921, 0⟩, ⟨2, 395, 3, 4007107, 5625824, 41515905980, 0, 0⟩, ⟨3, 332, 0, 5625825, 8400000, 2168016000000, 2167278874560, 0⟩]
private theorem pr19_14_1ok : Graded 19 14 1 :=
  ⟨4, pr19_14_1, pr19_14_1i, by decide +kernel⟩

private def pr20_14_1 : Nat → Ticket 20 14 1
  | 0 => entry 558 c435_123_60 c415_109_59
  | 1 => entry 6468 c432_136_64 c412_122_63
  | 2 => entry 9132 c412_123_60 c392_109_59
  | _ => entry 14553 c432_136_64 c412_122_63
private def pr20_14_1i : List AQInterval := [⟨0, 369, 3, 2582730, 3420409, 27830442724, 25458115844, 0⟩, ⟨1, 370, 3, 3420410, 4593161, 70240504859, 67543854291, 0⟩, ⟨3, 349, 2, 4593162, 7486713, 531349300515, 529451202507, 0⟩, ⟨3, 317, 0, 7486714, 8400000, 0, 0, 0⟩]
private theorem pr20_14_1ok : Graded 20 14 1 :=
  ⟨4, pr20_14_1, pr20_14_1i, by decide +kernel⟩

private def pr21_14_1 : Nat → Ticket 21 14 1
  | 0 => entry 518 c395_123_60 c374_109_59
  | 1 => entry 4084 c450_136_64 c429_122_63
  | 2 => entry 7211 c450_144_69 c429_130_68
  | _ => entry 9390 c450_136_64 c429_122_63
private def pr21_14_1i : List AQInterval := [⟨0, 341, 3, 2713801, 3362845, 0, 0, 0⟩, ⟨1, 384, 3, 3362846, 4207426, 151891012837, 148973224637, 0⟩, ⟨2, 398, 3, 4207427, 5747716, 0, 0, 0⟩, ⟨3, 362, 1, 5747717, 8400000, 1351934957080, 1350482205692, 0⟩]
private theorem pr21_14_1ok : Graded 21 14 1 :=
  ⟨4, pr21_14_1, pr21_14_1i, by decide +kernel⟩

private def pr22_14_1 : Nat → Ticket 22 14 1
  | 0 => entry 558 c435_123_60 c413_109_59
  | 1 => entry 6468 c432_136_64 c410_122_63
  | 2 => entry 8776 c391_123_60 c369_109_59
  | _ => entry 14553 c432_136_64 c410_122_63
private def pr22_14_1i : List AQInterval := [⟨0, 373, 3, 2844872, 3630490, 0, 0, 0⟩, ⟨1, 373, 3, 3630491, 4737110, 34106904859, 31422539715, 0⟩, ⟨3, 343, 2, 4737111, 7514964, 245674090316, 244024772144, 0⟩, ⟨3, 317, 0, 7514965, 8400000, 0, 0, 0⟩]
private theorem pr22_14_1ok : Graded 22 14 1 :=
  ⟨4, pr22_14_1, pr22_14_1i, by decide +kernel⟩

private def pr23_14_1 : Nat → Ticket 23 14 1
  | 0 => entry 518 c395_123_60 c372_109_59
  | 1 => entry 4084 c450_136_64 c427_122_63
  | 2 => entry 7211 c450_144_69 c427_130_68
  | _ => entry 9390 c450_136_64 c427_122_63
private def pr23_14_1i : List AQInterval := [⟨0, 345, 3, 2975943, 3556006, 0, 0, 0⟩, ⟨1, 387, 3, 3556007, 4379892, 115757412836, 112851910060, 0⟩, ⟨2, 400, 3, 4379893, 5807376, 0, 0, 0⟩, ⟨3, 396, 2, 5807377, 8400000, 575042500084, 572849551900, 0⟩]
private theorem pr23_14_1ok : Graded 23 14 1 :=
  ⟨4, pr23_14_1, pr23_14_1i, by decide +kernel⟩

private def pr24_14_1 : Nat → Ticket 24 14 1
  | 0 => entry 558 c435_123_60 c411_109_59
  | 1 => entry 6468 c432_136_64 c408_122_63
  | 2 => entry 8505 c375_123_60 c351_109_59
  | 3 => entry 14553 c432_136_64 c408_122_63
  | _ => entry 9005 c375_123_60 c351_109_59
private def pr24_14_1i : List AQInterval := [⟨0, 378, 3, 3107014, 3858207, 0, 0, 0⟩, ⟨1, 377, 3, 3858208, 4921631, 0, 0, 0⟩, ⟨4, 327, 2, 4921632, 7696196, 151775515247, 150457692587, 0⟩, ⟨3, 317, 0, 7696197, 8400000, 0, 0, 0⟩]
private theorem pr24_14_1ok : Graded 24 14 1 :=
  ⟨5, pr24_14_1, pr24_14_1i, by decide +kernel⟩

private def pr25_14_1 : Nat → Ticket 25 14 1
  | 0 => entry 586 c450_136_64 c425_122_63
  | 1 => entry 4084 c450_136_64 c425_122_63
  | _ => entry 7114 c450_136_64 c425_122_63
private def pr25_14_1i : List AQInterval := [⟨1, 388, 3, 3238085, 3849556, 297118479055, 294004472435, 0⟩, ⟨1, 392, 3, 3849557, 4681047, 40759527050, 37890880546, 0⟩, ⟨2, 406, 3, 4681048, 5900118, 0, 0, 0⟩, ⟨2, 397, 2, 5900119, 8400000, 580123190714, 577921028462, 0⟩]
private theorem pr25_14_1ok : Graded 25 14 1 :=
  ⟨3, pr25_14_1, pr25_14_1i, by decide +kernel⟩

private def pr26_14_1 : Nat → Ticket 26 14 1
  | 0 => entry 586 c450_136_64 c424_122_63
  | 1 => entry 5390 c450_136_64 c424_122_63
  | _ => entry 7114 c450_136_64 c424_122_63
private def pr26_14_1i : List AQInterval := [⟨0, 395, 3, 3369156, 4049299, 272661973086, 269511561629, 0⟩, ⟨1, 394, 3, 4049300, 4989679, 0, 0, 0⟩, ⟨2, 412, 3, 4989680, 6140580, 0, 0, 0⟩, ⟨2, 400, 2, 6140581, 8400000, 520842100084, 518667580036, 0⟩]
private theorem pr26_14_1ok : Graded 26 14 1 :=
  ⟨3, pr26_14_1, pr26_14_1i, by decide +kernel⟩

private def pr27_14_1 : Nat → Ticket 27 14 1
  | 0 => entry 586 c450_136_64 c423_122_63
  | 1 => entry 4084 c450_136_64 c423_122_63
  | _ => entry 7114 c450_136_64 c423_122_63
private def pr27_14_1i : List AQInterval := [⟨0, 395, 3, 3500227, 4202857, 183080057164, 180027282708, 0⟩, ⟨1, 398, 3, 4202858, 4997706, 0, 0, 0⟩, ⟨2, 411, 3, 4997707, 6067056, 0, 0, 0⟩, ⟨2, 398, 2, 6067057, 8400000, 547942300084, 545758565968, 0⟩]
private theorem pr27_14_1ok : Graded 27 14 1 :=
  ⟨3, pr27_14_1, pr27_14_1i, by decide +kernel⟩

private def pr28_14_1 : Nat → Ticket 28 14 1
  | 0 => entry 586 c450_136_64 c422_122_63
  | 1 => entry 5390 c450_136_64 c422_122_63
  | _ => entry 7114 c450_136_64 c422_122_63
private def pr28_14_1i : List AQInterval := [⟨0, 397, 3, 3631298, 4340820, 144032471246, 141004224492, 0⟩, ⟨1, 399, 3, 4340821, 5216497, 0, 0, 0⟩, ⟨2, 415, 3, 5216498, 6199487, 0, 0, 0⟩, ⟨2, 399, 2, 6199488, 8400000, 515789609466, 513624303486, 0⟩]
private theorem pr28_14_1ok : Graded 28 14 1 :=
  ⟨3, pr28_14_1, pr28_14_1i, by decide +kernel⟩

private def pr29_14_1 : Nat → Ticket 29 14 1
  | 0 => entry 586 c450_136_64 c421_122_63
  | 1 => entry 5541 c345_112_54 c316_98_53
  | 2 => entry 8294 c395_123_60 c366_109_59
  | _ => entry 5741 c345_112_54 c316_98_53
private def pr29_14_1i : List AQInterval := [⟨0, 400, 3, 3762369, 4520369, 107898871246, 104882909916, 0⟩, ⟨3, 298, 2, 4520370, 5818337, 84107633292, 83106885792, 0⟩, ⟨2, 353, 2, 5818338, 8400000, 125248574599, 123827393299, 0⟩]
private theorem pr29_14_1ok : Graded 29 14 1 :=
  ⟨4, pr29_14_1, pr29_14_1i, by decide +kernel⟩

private def pr30_14_1 : Nat → Ticket 30 14 1
  | 0 => entry 586 c450_136_64 c420_122_63
  | 1 => entry 5541 c345_112_54 c315_98_53
  | _ => entry 9390 c450_136_64 c420_122_63
private def pr30_14_1i : List AQInterval := [⟨0, 402, 3, 3893440, 4643380, 68865385345, 65873960506, 0⟩, ⟨1, 302, 2, 4643381, 6016944, 94151507576, 93126798066, 0⟩, ⟨2, 393, 2, 6016945, 8400000, 522940697105, 520803033329, 0⟩]
private theorem pr30_14_1ok : Graded 30 14 1 :=
  ⟨3, pr30_14_1, pr30_14_1i, by decide +kernel⟩

private def pr31_14_1 : Nat → Ticket 31 14 1
  | 0 => entry 586 c450_136_64 c419_122_63
  | 1 => entry 5541 c345_112_54 c314_98_53
  | _ => entry 9390 c450_136_64 c419_122_63
private def pr31_14_1i : List AQInterval := [⟨0, 404, 3, 4024511, 4758893, 29845999460, 26879119102, 0⟩, ⟨1, 303, 2, 4758894, 6130775, 73990863991, 72978134687, 0⟩, ⟨2, 394, 2, 6130776, 8400000, 490910206539, 488790970899, 0⟩]
private theorem pr31_14_1ok : Graded 31 14 1 :=
  ⟨3, pr31_14_1, pr31_14_1i, by decide +kernel⟩

private def pr32_14_1 : Nat → Ticket 32 14 1
  | 0 => entry 586 c450_136_64 c418_122_63
  | 1 => entry 5541 c345_112_54 c313_98_53
  | _ => entry 9390 c450_136_64 c418_122_63
private def pr32_14_1i : List AQInterval := [⟨0, 406, 3, 4155582, 4861468, 0, 0, 0⟩, ⟨1, 304, 2, 4861469, 6223508, 53846670416, 52845923715, 0⟩, ⟨2, 395, 2, 6223509, 8400000, 495840497105, 493712047397, 0⟩]
private theorem pr32_14_1ok : Graded 32 14 1 :=
  ⟨3, pr32_14_1, pr32_14_1i, by decide +kernel⟩

private def pr33_14_1 : Nat → Ticket 33 14 1
  | 0 => entry 594 c450_144_69 c417_130_68
  | 1 => entry 4509 c450_144_69 c417_130_68
  | _ => entry 8776 c391_123_60 c358_109_59
private def pr33_14_1i : List AQInterval := [⟨0, 409, 3, 4286653, 4966900, 143820538094, 140446274802, 0⟩, ⟨1, 411, 3, 4966901, 5723468, 0, 0, 0⟩, ⟨2, 349, 2, 5723469, 8400000, 111787805831, 110396155571, 0⟩]
private theorem pr33_14_1ok : Graded 33 14 1 :=
  ⟨3, pr33_14_1, pr33_14_1i, by decide +kernel⟩

private def pr34_14_1 : Nat → Ticket 34 14 1
  | 0 => entry 594 c450_144_69 c416_130_68
  | 1 => entry 4509 c450_144_69 c416_130_68
  | _ => entry 8776 c391_123_60 c357_109_59
private def pr34_14_1i : List AQInterval := [⟨0, 412, 3, 4417724, 5150556, 102874138094, 99513796578, 0⟩, ⟨1, 415, 3, 5150557, 5896168, 0, 0, 0⟩, ⟨2, 349, 2, 5896169, 8400000, 83171871374, 81802369394, 0⟩]
private theorem pr34_14_1ok : Graded 34 14 1 :=
  ⟨3, pr34_14_1, pr34_14_1i, by decide +kernel⟩

private def pr35_14_1 : Nat → Ticket 35 14 1
  | 0 => entry 594 c450_144_69 c415_130_68
  | 1 => entry 4509 c450_144_69 c415_130_68
  | _ => entry 8776 c391_123_60 c356_109_59
private def pr35_14_1i : List AQInterval := [⟨0, 413, 3, 4548795, 5269944, 54652169285, 0, 0⟩, ⟨1, 417, 3, 5269945, 5959722, 0, 0, 0⟩, ⟨2, 348, 2, 5959723, 8400000, 0, 0, 0⟩]
private theorem pr35_14_1ok : Graded 35 14 1 :=
  ⟨3, pr35_14_1, pr35_14_1i, by decide +kernel⟩

private def pr36_14_1 : Nat → Ticket 36 14 1
  | 0 => entry 594 c450_144_69 c414_130_68
  | 1 => entry 4509 c450_144_69 c414_130_68
  | _ => entry 8776 c391_123_60 c355_109_59
private def pr36_14_1i : List AQInterval := [⟨0, 415, 3, 4679866, 5369673, 0, 0, 0⟩, ⟨1, 418, 3, 5369674, 5973667, 0, 0, 0⟩, ⟨2, 349, 2, 5973668, 8400000, 54614686942, 53267333242, 0⟩]
private theorem pr36_14_1ok : Graded 36 14 1 :=
  ⟨3, pr36_14_1, pr36_14_1i, by decide +kernel⟩

private def pr37_14_1 : Nat → Ticket 37 14 1
  | 0 => entry 594 c450_144_69 c413_130_68
  | 1 => entry 4198 c345_112_54 c308_98_53
  | _ => entry 4761 c395_123_60 c358_109_59
private def pr37_14_1i : List AQInterval := [⟨0, 417, 3, 4810937, 5460945, 0, 0, 0⟩, ⟨1, 311, 2, 5460946, 6486931, 0, 0, 0⟩, ⟨2, 362, 2, 6486932, 8400000, 0, 0, 0⟩]
private theorem pr37_14_1ok : Graded 37 14 1 :=
  ⟨3, pr37_14_1, pr37_14_1i, by decide +kernel⟩

private def pr38_14_1 : Nat → Ticket 38 14 1
  | 0 => entry 594 c450_144_69 c412_130_68
  | 1 => entry 5541 c345_112_54 c307_98_53
  | _ => entry 7114 c450_136_64 c412_122_63
private def pr38_14_1i : List AQInterval := [⟨0, 419, 3, 4942008, 5546402, 0, 0, 0⟩, ⟨1, 310, 2, 5546403, 6639405, 0, 0, 0⟩, ⟨2, 400, 2, 6639406, 8400000, 409609606539, 407518013103, 0⟩]
private theorem pr38_14_1ok : Graded 38 14 1 :=
  ⟨3, pr38_14_1, pr38_14_1i, by decide +kernel⟩

private def pr39_14_1 : Nat → Ticket 39 14 1
  | 0 => entry 594 c450_144_69 c411_130_68
  | 1 => entry 4198 c345_112_54 c306_98_53
  | _ => entry 4761 c395_123_60 c356_109_59
private def pr39_14_1i : List AQInterval := [⟨0, 422, 3, 5073079, 5663226, 0, 0, 0⟩, ⟨1, 313, 2, 5663227, 6571830, 0, 0, 0⟩, ⟨2, 363, 2, 6571831, 8400000, 0, 0, 0⟩]
private theorem pr39_14_1ok : Graded 39 14 1 :=
  ⟨3, pr39_14_1, pr39_14_1i, by decide +kernel⟩

private def pr40_14_1 : Nat → Ticket 40 14 1
  | 0 => entry 457 c345_112_54 c305_98_53
  | 1 => entry 4761 c395_123_60 c355_109_59
  | 2 => entry 7114 c450_136_64 c410_122_63
  | 3 => entry 1957 c345_112_54 c305_98_53
  | _ => entry 5261 c395_123_60 c355_109_59
private def pr40_14_1i : List AQInterval := [⟨3, 315, 2, 5204150, 5856078, 79529750383, 78464315843, 0⟩, ⟨4, 350, 2, 5856079, 7050916, 172107566838, 170664253238, 0⟩, ⟨2, 407, 2, 7050917, 8400000, 370263528265, 368162721560, 0⟩]
private theorem pr40_14_1ok : Graded 40 14 1 :=
  ⟨5, pr40_14_1, pr40_14_1i, by decide +kernel⟩

private def pr41_14_1 : Nat → Ticket 41 14 1
  | 0 => entry 449 c337_112_54 c296_98_53
  | 1 => entry 4695 c398_112_54 c357_98_53
  | 2 => entry 9684 c346_112_54 c305_98_53
  | _ => entry 4895 c398_112_54 c357_98_53
private def pr41_14_1i : List AQInterval := [⟨2, 312, 2, 5335221, 6090893, 72162519177, 71114605908, 0⟩, ⟨3, 356, 2, 6090894, 7277070, 20032273525, 18845758525, 0⟩, ⟨2, 330, 2, 7277071, 8400000, 0, 0, 0⟩]
private theorem pr41_14_1ok : Graded 41 14 1 :=
  ⟨4, pr41_14_1, pr41_14_1i, by decide +kernel⟩

private def pr42_14_1 : Nat → Ticket 42 14 1
  | 0 => entry 468 c356_112_54 c314_98_53
  | 1 => entry 5851 c391_123_60 c349_109_59
  | 2 => entry 6468 c432_136_64 c390_122_63
  | _ => entry 1968 c356_112_54 c314_98_53
private def pr42_14_1i : List AQInterval := [⟨3, 327, 2, 5466292, 6173324, 85188485291, 84069118251, 0⟩, ⟨1, 352, 2, 6173325, 7814491, 64900613599, 63531111619, 0⟩, ⟨2, 404, 2, 7814492, 8400000, 0, 0, 0⟩]
private theorem pr42_14_1ok : Graded 42 14 1 :=
  ⟨4, pr42_14_1, pr42_14_1i, by decide +kernel⟩

private def pr43_14_1 : Nat → Ticket 43 14 1
  | 0 => entry 594 c450_144_69 c407_130_68
  | 1 => entry 3780 c375_123_60 c332_109_59
  | 2 => entry 6088 c412_123_60 c369_109_59
  | 3 => entry 3208 c450_144_67 c407_130_66
  | 4 => entry 594 c450_144_67 c407_130_66
  | 5 => entry 7143 c375_123_60 c332_109_59
  | _ => entry 6138 c412_123_60 c369_109_59
private def pr43_14_1i : List AQInterval := [⟨0, 429, 3, 5597363, 5811248, 0, 0, 0⟩, ⟨3, 422, 3, 5811249, 5841796, 0, 0, 0⟩, ⟨4, 430, 3, 5841797, 5940517, 0, 0, 0⟩, ⟨5, 328, 2, 5940518, 6594726, 97831288526, 96550407631, 0⟩, ⟨6, 372, 2, 6594727, 8400000, 46584604164, 45133891824, 0⟩]
private theorem pr43_14_1ok : Graded 43 14 1 :=
  ⟨7, pr43_14_1, pr43_14_1i, by decide +kernel⟩

private def pr44_14_1 : Nat → Ticket 44 14 1
  | 0 => entry 457 c345_112_54 c301_98_53
  | 1 => entry 4761 c395_123_60 c351_109_59
  | _ => entry 7114 c450_136_64 c406_122_63
private def pr44_14_1i : List AQInterval := [⟨0, 323, 2, 5728434, 6456253, 0, 0, 0⟩, ⟨1, 359, 2, 6456254, 7924996, 31490640142, 30113755402, 0⟩, ⟨2, 420, 2, 7924997, 8400000, 249816600084, 247734228706, 0⟩]
private theorem pr44_14_1ok : Graded 44 14 1 :=
  ⟨3, pr44_14_1, pr44_14_1i, by decide +kernel⟩

private def pr45_14_1 : Nat → Ticket 45 14 1
  | 0 => entry 465 c342_123_60 c297_109_59
  | 1 => entry 4810 c400_123_60 c355_109_59
  | _ => entry 9820 c342_123_60 c297_109_59
private def pr45_14_1i : List AQInterval := [⟨2, 320, 2, 5859505, 6661335, 94628291098, 93390504268, 0⟩, ⟨1, 365, 2, 6661336, 8142216, 23173958882, 21774925862, 0⟩, ⟨2, 291, 1, 8142217, 8400000, 423039230927, 422320858017, 0⟩]
private theorem pr45_14_1ok : Graded 45 14 1 :=
  ⟨3, pr45_14_1, pr45_14_1i, by decide +kernel⟩

private def pr46_14_1 : Nat → Ticket 46 14 1
  | 0 => entry 457 c345_112_54 c299_98_53
  | 1 => entry 4761 c395_123_60 c349_109_59
  | _ => entry 5390 c450_136_64 c404_122_63
private def pr46_14_1i : List AQInterval := [⟨0, 325, 2, 5990576, 6549098, 0, 0, 0⟩, ⟨1, 359, 2, 6549099, 7872047, 31488290141, 30111406200, 0⟩, ⟨2, 419, 2, 7872048, 8400000, 281823590714, 279722850326, 0⟩]
private theorem pr46_14_1ok : Graded 46 14 1 :=
  ⟨3, pr46_14_1, pr46_14_1i, by decide +kernel⟩

private def pr47_14_1 : Nat → Ticket 47 14 1
  | 0 => entry 498 c375_123_60 c328_109_59
  | 1 => entry 6088 c412_123_60 c365_109_59
  | _ => entry 1998 c375_123_60 c328_109_59
private def pr47_14_1i : List AQInterval := [⟨2, 346, 2, 6121647, 6858605, 128479865533, 127090292673, 0⟩, ⟨1, 375, 2, 6858606, 8400000, 56738930766, 55266070146, 0⟩]
private theorem pr47_14_1ok : Graded 47 14 1 :=
  ⟨3, pr47_14_1, pr47_14_1i, by decide +kernel⟩

private def pr48_14_1 : Nat → Ticket 48 14 1
  | 0 => entry 498 c375_123_60 c327_109_59
  | 1 => entry 4312 c432_136_64 c384_122_63
  | _ => entry 1998 c375_123_60 c327_109_59
private def pr48_14_1i : List AQInterval := [⟨2, 350, 2, 6252718, 7128091, 113092050422, 111695634926, 0⟩, ⟨1, 393, 2, 7128092, 8400000, 229491649086, 227575190058, 0⟩]
private theorem pr48_14_1ok : Graded 48 14 1 :=
  ⟨3, pr48_14_1, pr48_14_1i, by decide +kernel⟩

private def pr49_14_1 : Nat → Ticket 49 14 1
  | 0 => entry 486 c363_123_60 c314_109_59
  | _ => entry 5900 c363_123_60 c314_109_59
private def pr49_14_1i : List AQInterval := [⟨0, 345, 2, 6383789, 7384479, 39649921593, 38335342873, 0⟩, ⟨1, 345, 2, 7384480, 8400000, 0, 0, 0⟩]
private theorem pr49_14_1ok : Graded 49 14 1 :=
  ⟨2, pr49_14_1, pr49_14_1i, by decide +kernel⟩

private def pr50_14_1 : Nat → Ticket 50 14 1
  | 0 => entry 514 c378_136_64 c328_122_63
  | 1 => entry 2055 c378_136_64 c328_122_63
  | _ => entry 8280 c378_136_64 c328_122_63
private def pr50_14_1i : List AQInterval := [⟨0, 350, 2, 6514860, 6978908, 200286167239, 198633843229, 0⟩, ⟨2, 340, 2, 6978909, 7207395, 84323195965, 82813151483, 0⟩, ⟨1, 358, 2, 7207396, 8400000, 0, 0, 0⟩]
private theorem pr50_14_1ok : Graded 50 14 1 :=
  ⟨3, pr50_14_1, pr50_14_1i, by decide +kernel⟩

private def pr51_14_1 : Nat → Ticket 51 14 1
  | 0 => entry 518 c395_123_60 c344_109_59
  | _ => entry 4761 c395_123_60 c344_109_59
private def pr51_14_1i : List AQInterval := [⟨1, 365, 2, 6645931, 7328897, 107597662787, 106133095787, 0⟩, ⟨1, 367, 2, 7328898, 8400000, 0, 0, 0⟩]
private theorem pr51_14_1ok : Graded 51 14 1 :=
  ⟨2, pr51_14_1, pr51_14_1i, by decide +kernel⟩

private def pr52_14_1 : Nat → Ticket 52 14 1
  | 0 => entry 518 c395_123_60 c343_109_59
  | _ => entry 3829 c395_123_60 c343_109_59
private def pr52_14_1i : List AQInterval := [⟨1, 369, 2, 6777002, 7532014, 119782382172, 118289210972, 0⟩, ⟨1, 371, 2, 7532015, 8400000, 0, 0, 0⟩]
private theorem pr52_14_1ok : Graded 52 14 1 :=
  ⟨2, pr52_14_1, pr52_14_1i, by decide +kernel⟩

private def pr53_14_1 : Nat → Ticket 53 14 1
  | 0 => entry 514 c378_136_64 c325_122_63
  | _ => entry 3579 c378_136_64 c325_122_63
private def pr53_14_1i : List AQInterval := [⟨0, 362, 2, 6908073, 8126450, 110767581256, 109116943136, 0⟩, ⟨1, 368, 2, 8126451, 8400000, 0, 0, 0⟩]
private theorem pr53_14_1ok : Graded 53 14 1 :=
  ⟨2, pr53_14_1, pr53_14_1i, by decide +kernel⟩

private def pr54_14_1 : Nat → Ticket 54 14 1
  | 0 => entry 514 c378_136_64 c324_122_63
  | _ => entry 3579 c378_136_64 c324_122_63
private def pr54_14_1i : List AQInterval := [⟨0, 362, 2, 7039144, 8273105, 40563717240, 38965698863, 0⟩, ⟨1, 370, 2, 8273106, 8400000, 0, 0, 0⟩]
private theorem pr54_14_1ok : Graded 54 14 1 :=
  ⟨2, pr54_14_1, pr54_14_1i, by decide +kernel⟩

private def pr55_14_1 : Nat → Ticket 55 14 1
  | _ => entry 514 c378_136_64 c323_122_63
private def pr55_14_1i : List AQInterval := [⟨0, 363, 2, 7170215, 8400000, 0, 0, 0⟩]
private theorem pr55_14_1ok : Graded 55 14 1 :=
  ⟨1, pr55_14_1, pr55_14_1i, by decide +kernel⟩

private def pr56_14_1 : Nat → Ticket 56 14 1
  | _ => entry 530 c394_136_64 c338_122_63
private def pr56_14_1i : List AQInterval := [⟨0, 375, 2, 7301286, 8400000, 66533460920, 64841663913, 0⟩]
private theorem pr56_14_1ok : Graded 56 14 1 :=
  ⟨1, pr56_14_1, pr56_14_1i, by decide +kernel⟩

private def pr57_14_1 : Nat → Ticket 57 14 1
  | 0 => entry 551 c415_136_64 c358_122_63
  | _ => entry 1051 c415_136_64 c358_122_63
private def pr57_14_1i : List AQInterval := [⟨1, 391, 2, 7432357, 8400000, 178917339200, 177050127336, 0⟩]
private theorem pr57_14_1ok : Graded 57 14 1 :=
  ⟨2, pr57_14_1, pr57_14_1i, by decide +kernel⟩

private def pr58_14_1 : Nat → Ticket 58 14 1
  | _ => entry 571 c427_144_69 c369_130_68
private def pr58_14_1i : List AQInterval := [⟨0, 399, 2, 7563428, 8400000, 247069394225, 244943325537, 0⟩]
private theorem pr58_14_1ok : Graded 58 14 1 :=
  ⟨1, pr58_14_1, pr58_14_1i, by decide +kernel⟩

private def pr59_14_1 : Nat → Ticket 59 14 1
  | _ => entry 571 c427_144_69 c368_130_68
private def pr59_14_1i : List AQInterval := [⟨0, 400, 2, 7694499, 8400000, 251120783905, 208935997007, 0⟩]
private theorem pr59_14_1ok : Graded 59 14 1 :=
  ⟨1, pr59_14_1, pr59_14_1i, by decide +kernel⟩

private def pr60_14_1 : Nat → Ticket 60 14 1
  | _ => entry 571 c427_144_69 c367_130_68
private def pr60_14_1i : List AQInterval := [⟨0, 402, 2, 7825570, 8400000, 259989663329, 257834515835, 0⟩]
private theorem pr60_14_1ok : Graded 60 14 1 :=
  ⟨1, pr60_14_1, pr60_14_1i, by decide +kernel⟩

theorem group_14_1 (d : Nat) (h1 : 13 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 14 1) : Graded d 14 1 := by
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
  | 13 => exact pr13_14_1ok
  | 14 => exact pr14_14_1ok
  | 15 => exact pr15_14_1ok
  | 16 => exact pr16_14_1ok
  | 17 => exact pr17_14_1ok
  | 18 => exact pr18_14_1ok
  | 19 => exact pr19_14_1ok
  | 20 => exact pr20_14_1ok
  | 21 => exact pr21_14_1ok
  | 22 => exact pr22_14_1ok
  | 23 => exact pr23_14_1ok
  | 24 => exact pr24_14_1ok
  | 25 => exact pr25_14_1ok
  | 26 => exact pr26_14_1ok
  | 27 => exact pr27_14_1ok
  | 28 => exact pr28_14_1ok
  | 29 => exact pr29_14_1ok
  | 30 => exact pr30_14_1ok
  | 31 => exact pr31_14_1ok
  | 32 => exact pr32_14_1ok
  | 33 => exact pr33_14_1ok
  | 34 => exact pr34_14_1ok
  | 35 => exact pr35_14_1ok
  | 36 => exact pr36_14_1ok
  | 37 => exact pr37_14_1ok
  | 38 => exact pr38_14_1ok
  | 39 => exact pr39_14_1ok
  | 40 => exact pr40_14_1ok
  | 41 => exact pr41_14_1ok
  | 42 => exact pr42_14_1ok
  | 43 => exact pr43_14_1ok
  | 44 => exact pr44_14_1ok
  | 45 => exact pr45_14_1ok
  | 46 => exact pr46_14_1ok
  | 47 => exact pr47_14_1ok
  | 48 => exact pr48_14_1ok
  | 49 => exact pr49_14_1ok
  | 50 => exact pr50_14_1ok
  | 51 => exact pr51_14_1ok
  | 52 => exact pr52_14_1ok
  | 53 => exact pr53_14_1ok
  | 54 => exact pr54_14_1ok
  | 55 => exact pr55_14_1ok
  | 56 => exact pr56_14_1ok
  | 57 => exact pr57_14_1ok
  | 58 => exact pr58_14_1ok
  | 59 => exact pr59_14_1ok
  | 60 => exact pr60_14_1ok
  | _ + 61 => omega

end
end Koala7049
