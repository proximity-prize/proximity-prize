import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr13_18_5 : Nat → Ticket 13 18 5
  | 0 => entry 586 c450_136_64 c437_118_59
  | 1 => entry 5463 c450_144_69 c437_126_64
  | 2 => entry 8294 c395_123_60 c382_105_55
  | _ => entry 12394 c450_136_64 c437_118_59
private def pr13_18_5i : List AQInterval := [⟨0, 364, 3, 1651165, 2546116, 0, 0, 0⟩, ⟨1, 369, 3, 2546117, 3395641, 0, 0, 0⟩, ⟨2, 324, 2, 3395642, 5970765, 54678144705, 53336972868, 0⟩, ⟨3, 331, 0, 5970766, 8400000, 0, 0, 0⟩]
private theorem pr13_18_5ok : Graded 13 18 5 :=
  ⟨4, pr13_18_5, pr13_18_5i, by decide +kernel⟩

private def pr14_18_5 : Nat → Ticket 14 18 5
  | 0 => entry 586 c450_136_64 c436_118_59
  | 1 => entry 5463 c450_144_69 c436_126_64
  | 2 => entry 8294 c395_123_60 c381_105_55
  | _ => entry 12394 c450_136_64 c436_118_59
private def pr14_18_5i : List AQInterval := [⟨0, 366, 3, 1782236, 2636939, 0, 0, 0⟩, ⟨1, 371, 3, 2636940, 3476627, 0, 0, 0⟩, ⟨2, 325, 2, 3476628, 6037369, 32670402513, 31342951104, 0⟩, ⟨3, 331, 0, 6037370, 8400000, 0, 0, 0⟩]
private theorem pr14_18_5ok : Graded 14 18 5 :=
  ⟨4, pr14_18_5, pr14_18_5i, by decide +kernel⟩

private def pr15_18_5 : Nat → Ticket 15 18 5
  | 0 => entry 586 c450_136_64 c435_118_59
  | 1 => entry 6351 c435_123_60 c420_105_55
  | 2 => entry 10005 c450_136_64 c435_118_59
  | 3 => entry 21829 c432_136_64 c417_118_59
  | 4 => entry 6851 c435_123_60 c420_105_55
  | _ => entry 10505 c450_136_64 c435_118_59
private def pr15_18_5i : List AQInterval := [⟨0, 369, 3, 1913307, 2765452, 0, 0, 0⟩, ⟨4, 344, 2, 2765453, 4284713, 305744798001, 304081196105, 0⟩, ⟨5, 376, 2, 4284714, 7774928, 247814532254, 245838445454, 0⟩, ⟨3, 317, 0, 7774929, 8400000, 0, 0, 0⟩]
private theorem pr15_18_5ok : Graded 15 18 5 :=
  ⟨6, pr15_18_5, pr15_18_5i, by decide +kernel⟩

private def pr16_18_5 : Nat → Ticket 16 18 5
  | 0 => entry 594 c450_144_69 c434_126_64
  | 1 => entry 4139 c450_144_69 c434_126_64
  | 2 => entry 8294 c395_123_60 c379_105_55
  | _ => entry 12394 c450_136_64 c434_118_59
private def pr16_18_5i : List AQInterval := [⟨0, 371, 3, 2044378, 2863603, 0, 0, 0⟩, ⟨1, 377, 3, 2863604, 3569372, 0, 0, 0⟩, ⟨2, 325, 2, 3569373, 5980968, 32670402512, 31342951103, 0⟩, ⟨3, 331, 0, 5980969, 8400000, 0, 0, 0⟩]
private theorem pr16_18_5ok : Graded 16 18 5 :=
  ⟨4, pr16_18_5, pr16_18_5i, by decide +kernel⟩

private def pr17_18_5 : Nat → Ticket 17 18 5
  | 0 => entry 594 c450_144_69 c433_126_64
  | 1 => entry 4761 c395_123_60 c378_105_55
  | 2 => entry 8294 c395_123_60 c378_105_55
  | _ => entry 12394 c450_136_64 c433_118_59
private def pr17_18_5i : List AQInterval := [⟨0, 373, 3, 2175449, 2969933, 0, 0, 0⟩, ⟨2, 317, 2, 2969934, 3984653, 257015409086, 255537032969, 0⟩, ⟨2, 331, 2, 3984654, 6461306, 0, 0, 0⟩, ⟨3, 331, 0, 6461307, 8400000, 0, 0, 0⟩]
private theorem pr17_18_5ok : Graded 17 18 5 :=
  ⟨4, pr17_18_5, pr17_18_5i, by decide +kernel⟩

private def pr18_18_5 : Nat → Ticket 18 18 5
  | 0 => entry 594 c450_144_69 c432_126_64
  | 1 => entry 4761 c395_123_60 c377_105_55
  | 2 => entry 8294 c395_123_60 c377_105_55
  | _ => entry 12394 c450_136_64 c432_118_59
private def pr18_18_5i : List AQInterval := [⟨0, 375, 3, 2306520, 3070466, 0, 0, 0⟩, ⟨2, 320, 2, 3070467, 4220342, 238819351343, 237340975226, 0⟩, ⟨2, 335, 2, 4220343, 6740521, 0, 0, 0⟩, ⟨3, 331, 0, 6740522, 8400000, 0, 0, 0⟩]
private theorem pr18_18_5ok : Graded 18 18 5 :=
  ⟨4, pr18_18_5, pr18_18_5i, by decide +kernel⟩

private def pr19_18_5 : Nat → Ticket 19 18 5
  | 0 => entry 594 c450_144_69 c431_126_64
  | 1 => entry 4761 c395_123_60 c376_105_55
  | 2 => entry 9390 c450_136_64 c431_118_59
  | _ => entry 12394 c450_136_64 c431_118_59
private def pr19_18_5i : List AQInterval := [⟨0, 377, 3, 2437591, 3165819, 0, 0, 0⟩, ⟨1, 323, 2, 3165820, 4350810, 220646793611, 219168417494, 0⟩, ⟨3, 374, 2, 4350811, 7284442, 399824206539, 397735940139, 0⟩, ⟨3, 331, 0, 7284443, 8400000, 0, 0, 0⟩]
private theorem pr19_18_5ok : Graded 19 18 5 :=
  ⟨4, pr19_18_5, pr19_18_5i, by decide +kernel⟩

private def pr20_18_5 : Nat → Ticket 20 18 5
  | 0 => entry 594 c450_144_69 c430_126_64
  | 1 => entry 4761 c395_123_60 c375_105_55
  | 2 => entry 9390 c450_136_64 c430_118_59
  | _ => entry 12394 c450_136_64 c430_118_59
private def pr20_18_5i : List AQInterval := [⟨0, 380, 3, 2568662, 3299570, 0, 0, 0⟩, ⟨1, 323, 2, 3299571, 4509410, 172406024598, 170968809765, 0⟩, ⟨3, 376, 2, 4509411, 7505745, 374444206539, 372364569339, 0⟩, ⟨3, 331, 0, 7505746, 8400000, 0, 0, 0⟩]
private theorem pr20_18_5ok : Graded 20 18 5 :=
  ⟨4, pr20_18_5, pr20_18_5i, by decide +kernel⟩

private def pr21_18_5 : Nat → Ticket 21 18 5
  | 0 => entry 594 c450_144_69 c429_126_64
  | 1 => entry 6088 c412_123_60 c391_105_55
  | _ => entry 10005 c450_136_64 c429_118_59
private def pr21_18_5i : List AQInterval := [⟨0, 382, 3, 2699733, 3381960, 0, 0, 0⟩, ⟨1, 336, 2, 3381961, 4974748, 148125754165, 146640517834, 0⟩, ⟨2, 386, 2, 4974749, 8400000, 152498513295, 150539684895, 0⟩]
private theorem pr21_18_5ok : Graded 21 18 5 :=
  ⟨3, pr21_18_5, pr21_18_5i, by decide +kernel⟩

private def pr22_18_5 : Nat → Ticket 22 18 5
  | 0 => entry 594 c450_144_69 c428_126_64
  | 1 => entry 4761 c395_123_60 c373_105_55
  | 2 => entry 7114 c450_136_64 c428_118_59
  | _ => entry 12394 c450_136_64 c428_118_59
private def pr22_18_5i : List AQInterval := [⟨0, 384, 3, 2830804, 3459079, 0, 0, 0⟩, ⟨1, 325, 2, 3459080, 4677518, 152228924598, 150798569979, 0⟩, ⟨3, 381, 2, 4677519, 7195302, 358760278265, 356663382665, 0⟩, ⟨3, 331, 0, 7195303, 8400000, 0, 0, 0⟩]
private theorem pr22_18_5ok : Graded 22 18 5 :=
  ⟨4, pr22_18_5, pr22_18_5i, by decide +kernel⟩

private def pr23_18_5 : Nat → Ticket 23 18 5
  | 0 => entry 594 c450_144_69 c427_126_64
  | 1 => entry 4761 c395_123_60 c372_105_55
  | 2 => entry 7114 c450_136_64 c427_118_59
  | _ => entry 12394 c450_136_64 c427_118_59
private def pr23_18_5i : List AQInterval := [⟨0, 386, 3, 2961875, 3530047, 0, 0, 0⟩, ⟨1, 325, 2, 3530048, 4656811, 128223690142, 126813916165, 0⟩, ⟨3, 380, 2, 4656812, 7062006, 355505537680, 353417271280, 0⟩, ⟨3, 332, 0, 7062007, 8400000, 1979640000000, 1978966922400, 0⟩]
private theorem pr23_18_5ok : Graded 23 18 5 :=
  ⟨4, pr23_18_5, pr23_18_5i, by decide +kernel⟩

private def pr24_18_5 : Nat → Ticket 24 18 5
  | 0 => entry 594 c450_144_69 c426_126_64
  | 1 => entry 3607 c395_123_60 c371_105_55
  | 2 => entry 7114 c450_136_64 c426_118_59
  | _ => entry 9390 c450_136_64 c426_118_59
private def pr24_18_5i : List AQInterval := [⟨0, 388, 3, 3092946, 3594344, 0, 0, 0⟩, ⟨1, 327, 2, 3594345, 4557516, 132051824598, 130628330193, 0⟩, ⟨3, 377, 2, 4557517, 6729525, 377654297105, 375566030705, 0⟩, ⟨3, 369, 1, 6729526, 8400000, 1041749047698, 1040394263298, 0⟩]
private theorem pr24_18_5ok : Graded 24 18 5 :=
  ⟨4, pr24_18_5, pr24_18_5i, by decide +kernel⟩

private def pr25_18_5 : Nat → Ticket 25 18 5
  | 0 => entry 535 c412_123_60 c387_105_55
  | 1 => entry 6088 c412_123_60 c387_105_55
  | 2 => entry 9702 c432_136_64 c407_118_59
  | _ => entry 569 c425_144_69 c400_126_64
private def pr25_18_5i : List AQInterval := [⟨3, 377, 3, 3224017, 3399488, 0, 0, 0⟩, ⟨0, 341, 2, 3399489, 3932781, 205428084103, 203867385418, 0⟩, ⟨1, 342, 2, 3932782, 5582600, 63751369776, 62307294729, 0⟩, ⟨2, 378, 2, 5582601, 8400000, 0, 0, 0⟩]
private theorem pr25_18_5ok : Graded 25 18 5 :=
  ⟨4, pr25_18_5, pr25_18_5i, by decide +kernel⟩

private def pr26_18_5 : Nat → Ticket 26 18 5
  | 0 => entry 540 c417_123_60 c391_105_55
  | 1 => entry 6548 c417_123_60 c391_105_55
  | _ => entry 11408 c417_123_60 c391_105_55
private def pr26_18_5i : List AQInterval := [⟨1, 348, 2, 3355088, 4292208, 266835848699, 265186034348, 0⟩, ⟨1, 349, 2, 4292209, 6034043, 0, 0, 0⟩, ⟨2, 369, 2, 6034044, 8400000, 0, 0, 0⟩]
private theorem pr26_18_5ok : Graded 26 18 5 :=
  ⟨3, pr26_18_5, pr26_18_5i, by decide +kernel⟩

private def pr27_18_5 : Nat → Ticket 27 18 5
  | 0 => entry 518 c395_123_60 c368_105_55
  | 1 => entry 6284 c395_123_60 c368_105_55
  | _ => entry 7114 c450_136_64 c423_118_59
private def pr27_18_5i : List AQInterval := [⟨0, 336, 2, 3486159, 4360863, 198754124557, 197228017778, 0⟩, ⟨1, 334, 2, 4360864, 5900863, 0, 0, 0⟩, ⟨2, 396, 2, 5900864, 8400000, 0, 0, 0⟩]
private theorem pr27_18_5ok : Graded 27 18 5 :=
  ⟨3, pr27_18_5, pr27_18_5i, by decide +kernel⟩

private def pr28_18_5 : Nat → Ticket 28 18 5
  | 0 => entry 558 c435_123_60 c407_105_55
  | 1 => entry 6351 c435_123_60 c407_105_55
  | _ => entry 9702 c432_136_64 c404_118_59
private def pr28_18_5i : List AQInterval := [⟨1, 365, 2, 3617230, 4710504, 249429296766, 247703956141, 0⟩, ⟨1, 369, 2, 4710505, 6571331, 0, 0, 0⟩, ⟨2, 390, 2, 6571332, 8400000, 0, 0, 0⟩]
private theorem pr28_18_5ok : Graded 28 18 5 :=
  ⟨3, pr28_18_5, pr28_18_5i, by decide +kernel⟩

private def pr29_18_5 : Nat → Ticket 29 18 5
  | 0 => entry 518 c395_123_60 c366_105_55
  | 1 => entry 6284 c395_123_60 c366_105_55
  | _ => entry 7114 c450_136_64 c421_118_59
private def pr29_18_5i : List AQInterval := [⟨0, 337, 2, 3748301, 4717236, 127904012787, 126432541628, 0⟩, ⟨1, 338, 2, 4717237, 6154128, 0, 0, 0⟩, ⟨2, 399, 2, 6154129, 8400000, 0, 0, 0⟩]
private theorem pr29_18_5ok : Graded 29 18 5 :=
  ⟨3, pr29_18_5, pr29_18_5i, by decide +kernel⟩

private def pr30_18_5 : Nat → Ticket 30 18 5
  | 0 => entry 535 c412_123_60 c382_105_55
  | 1 => entry 6670 c450_136_64 c420_118_59
  | 2 => entry 9702 c432_136_64 c402_118_59
  | _ => entry 6870 c450_136_64 c420_118_59
private def pr30_18_5i : List AQInterval := [⟨0, 352, 2, 3879372, 5020702, 106502476351, 104969218522, 0⟩, ⟨3, 383, 2, 5020703, 7062993, 206374603821, 204389887821, 0⟩, ⟨2, 395, 2, 7062994, 8400000, 0, 0, 0⟩]
private theorem pr30_18_5ok : Graded 30 18 5 :=
  ⟨4, pr30_18_5, pr30_18_5i, by decide +kernel⟩

private def pr31_18_5 : Nat → Ticket 31 18 5
  | 0 => entry 535 c412_123_60 c381_105_55
  | 1 => entry 6670 c450_136_64 c419_118_59
  | _ => entry 9702 c432_136_64 c401_118_59
private def pr31_18_5i : List AQInterval := [⟨0, 353, 2, 4010443, 5131095, 84365484103, 82845946702, 0⟩, ⟨1, 387, 2, 5131096, 7182312, 250754297106, 248709176705, 0⟩, ⟨2, 397, 2, 7182313, 8400000, 0, 0, 0⟩]
private theorem pr31_18_5ok : Graded 31 18 5 :=
  ⟨3, pr31_18_5, pr31_18_5i, by decide +kernel⟩

private def pr32_18_5 : Nat → Ticket 32 18 5
  | 0 => entry 518 c395_123_60 c363_105_55
  | 1 => entry 5390 c450_136_64 c418_118_59
  | _ => entry 7114 c450_136_64 c418_118_59
private def pr32_18_5i : List AQInterval := [⟨0, 342, 2, 4141514, 5193066, 65311770475, 63867723393, 0⟩, ⟨1, 387, 2, 5193067, 6938310, 218972915982, 216953683182, 0⟩, ⟨2, 408, 2, 6938311, 8400000, 0, 0, 0⟩]
private theorem pr32_18_5ok : Graded 32 18 5 :=
  ⟨3, pr32_18_5, pr32_18_5i, by decide +kernel⟩

private def pr33_18_5 : Nat → Ticket 33 18 5
  | 0 => entry 535 c412_123_60 c379_105_55
  | 1 => entry 6670 c450_136_64 c417_118_59
  | _ => entry 14553 c432_136_64 c399_118_59
private def pr33_18_5i : List AQInterval := [⟨0, 356, 2, 4272585, 5402468, 42070191863, 40571235104, 0⟩, ⟨1, 388, 2, 5402469, 7506145, 127118513294, 125168314094, 0⟩, ⟨2, 353, 1, 7506146, 8400000, 858430342490, 857213625290, 0⟩]
private theorem pr33_18_5ok : Graded 33 18 5 :=
  ⟨3, pr33_18_5, pr33_18_5i, by decide +kernel⟩

private def pr34_18_5 : Nat → Ticket 34 18 5
  | 0 => entry 535 c412_123_60 c378_105_55
  | 1 => entry 6670 c450_136_64 c416_118_59
  | _ => entry 14553 c432_136_64 c398_118_59
private def pr34_18_5i : List AQInterval := [⟨0, 358, 2, 4403656, 5566474, 45971176350, 44458499163, 0⟩, ⟨1, 391, 2, 5566475, 7708960, 104854603821, 102904404621, 0⟩, ⟨2, 355, 1, 7708961, 8400000, 824590342490, 823385130890, 0⟩]
private theorem pr34_18_5ok : Graded 34 18 5 :=
  ⟨3, pr34_18_5, pr34_18_5i, by decide +kernel⟩

private def pr35_18_5 : Nat → Ticket 35 18 5
  | 0 => entry 535 c412_123_60 c377_105_55
  | 1 => entry 6670 c450_136_64 c415_118_59
  | _ => entry 9702 c432_136_64 c397_118_59
private def pr35_18_5i : List AQInterval := [⟨0, 359, 2, 4534727, 5649711, 23834184102, 22335227343, 0⟩, ⟨1, 390, 2, 5649712, 7720676, 70154532254, 68238849854, 0⟩, ⟨2, 403, 2, 7720677, 8400000, 0, 0, 0⟩]
private theorem pr35_18_5ok : Graded 35 18 5 :=
  ⟨3, pr35_18_5, pr35_18_5i, by decide +kernel⟩

private def pr36_18_5 : Nat → Ticket 36 18 5
  | 0 => entry 535 c412_123_60 c376_105_55
  | 1 => entry 6670 c450_136_64 c414_118_59
  | _ => entry 9702 c432_136_64 c396_118_59
private def pr36_18_5i : List AQInterval := [⟨0, 361, 2, 4665798, 5787930, 0, 0, 0⟩, ⟨1, 392, 2, 5787931, 7892606, 44774532254, 42867479054, 0⟩, ⟨2, 405, 2, 7892607, 8400000, 0, 0, 0⟩]
private theorem pr36_18_5ok : Graded 36 18 5 :=
  ⟨3, pr36_18_5, pr36_18_5i, by decide +kernel⟩

private def pr37_18_5 : Nat → Ticket 37 18 5
  | 0 => entry 535 c412_123_60 c375_105_55
  | 1 => entry 6670 c450_136_64 c413_118_59
  | _ => entry 9702 c432_136_64 c395_118_59
private def pr37_18_5i : List AQInterval := [⟨0, 362, 2, 4796869, 5850807, 0, 0, 0⟩, ⟨1, 393, 2, 5850808, 7874062, 47871822773, 45956140373, 0⟩, ⟨2, 404, 2, 7874063, 8400000, 0, 0, 0⟩]
private theorem pr37_18_5ok : Graded 37 18 5 :=
  ⟨3, pr37_18_5, pr37_18_5i, by decide +kernel⟩

private def pr38_18_5 : Nat → Ticket 38 18 5
  | 0 => entry 562 c434_128_63 c396_110_58
  | 1 => entry 6815 c434_128_63 c396_110_58
  | _ => entry 10846 c385_128_63 c347_110_58
private def pr38_18_5i : List AQInterval := [⟨0, 381, 2, 4927940, 6068925, 104239133498, 102472656358, 0⟩, ⟨1, 382, 2, 6068926, 7529067, 0, 0, 0⟩, ⟨2, 363, 2, 7529068, 8400000, 0, 0, 0⟩]
private theorem pr38_18_5ok : Graded 38 18 5 :=
  ⟨3, pr38_18_5, pr38_18_5i, by decide +kernel⟩

private def pr39_18_5 : Nat → Ticket 39 18 5
  | 0 => entry 535 c412_123_60 c373_105_55
  | 1 => entry 6763 c450_144_69 c411_126_64
  | _ => entry 10144 c450_144_69 c411_126_64
private def pr39_18_5i : List AQInterval := [⟨0, 365, 2, 5059011, 6025244, 0, 0, 0⟩, ⟨1, 394, 2, 6025245, 8014435, 136313816936, 134163650408, 0⟩, ⟨2, 420, 2, 8014436, 8400000, 0, 0, 0⟩]
private theorem pr39_18_5ok : Graded 39 18 5 :=
  ⟨3, pr39_18_5, pr39_18_5i, by decide +kernel⟩

private def pr40_18_5 : Nat → Ticket 40 18 5
  | 0 => entry 535 c412_123_60 c372_105_55
  | 1 => entry 6763 c450_144_69 c410_126_64
  | _ => entry 10144 c450_144_69 c410_126_64
private def pr40_18_5i : List AQInterval := [⟨0, 367, 2, 5190082, 6129227, 0, 0, 0⟩, ⟨1, 395, 2, 6129228, 8112163, 103411477511, 101280947207, 0⟩, ⟨2, 421, 2, 8112164, 8400000, 0, 0, 0⟩]
private theorem pr40_18_5ok : Graded 40 18 5 :=
  ⟨3, pr40_18_5, pr40_18_5i, by decide +kernel⟩

private def pr41_18_5 : Nat → Ticket 41 18 5
  | 0 => entry 562 c427_135_66 c386_117_61
  | 1 => entry 5386 c450_135_66 c409_117_61
  | 2 => entry 8180 c375_135_66 c334_117_61
  | _ => entry 8230 c375_135_66 c334_117_61
private def pr41_18_5i : List AQInterval := [⟨0, 380, 2, 5321153, 6331776, 169531357062, 167601707343, 0⟩, ⟨1, 398, 2, 6331777, 7864807, 0, 0, 0⟩, ⟨3, 361, 2, 7864808, 8400000, 0, 0, 0⟩]
private theorem pr41_18_5ok : Graded 41 18 5 :=
  ⟨4, pr41_18_5, pr41_18_5i, by decide +kernel⟩

private def pr42_18_5 : Nat → Ticket 42 18 5
  | 0 => entry 578 c450_128_63 c408_110_58
  | 1 => entry 6815 c434_128_63 c392_110_58
  | _ => entry 8995 c434_128_63 c392_110_58
private def pr42_18_5i : List AQInterval := [⟨0, 397, 2, 5452224, 6514375, 33041115550, 31244554462, 0⟩, ⟨1, 387, 2, 6514376, 7676888, 0, 0, 0⟩, ⟨2, 401, 2, 7676889, 8400000, 0, 0, 0⟩]
private theorem pr42_18_5ok : Graded 42 18 5 :=
  ⟨3, pr42_18_5, pr42_18_5i, by decide +kernel⟩

private def pr43_18_5 : Nat → Ticket 43 18 5
  | 0 => entry 568 c432_136_64 c389_118_59
  | _ => entry 6763 c450_144_69 c407_126_64
private def pr43_18_5i : List AQInterval := [⟨0, 387, 2, 5583295, 6559053, 189334737100, 187342454570, 0⟩, ⟨1, 399, 2, 6559054, 8400000, 0, 0, 0⟩]
private theorem pr43_18_5ok : Graded 43 18 5 :=
  ⟨2, pr43_18_5, pr43_18_5i, by decide +kernel⟩

private def pr44_18_5 : Nat → Ticket 44 18 5
  | 0 => entry 568 c432_136_64 c388_118_59
  | _ => entry 4509 c450_144_69 c406_126_64
private def pr44_18_5i : List AQInterval := [⟨0, 386, 2, 5714366, 6698010, 122785133505, 120852556250, 0⟩, ⟨1, 404, 2, 6698011, 8400000, 0, 0, 0⟩]
private theorem pr44_18_5ok : Graded 44 18 5 :=
  ⟨2, pr44_18_5, pr44_18_5i, by decide +kernel⟩

private def pr45_18_5 : Nat → Ticket 45 18 5
  | 0 => entry 586 c450_136_64 c405_118_59
  | 1 => entry 4139 c450_144_69 c405_126_64
  | _ => entry 1086 c450_136_64 c405_118_59
private def pr45_18_5i : List AQInterval := [⟨2, 401, 2, 5845437, 6892596, 168323290714, 166261140428, 0⟩, ⟨1, 406, 2, 6892597, 8400000, 0, 0, 0⟩]
private theorem pr45_18_5ok : Graded 45 18 5 :=
  ⟨3, pr45_18_5, pr45_18_5i, by decide +kernel⟩

private def pr46_18_5 : Nat → Ticket 46 18 5
  | 0 => entry 578 c442_136_64 c396_118_59
  | _ => entry 5390 c450_136_64 c404_118_59
private def pr46_18_5i : List AQInterval := [⟨0, 397, 2, 5976508, 7040710, 93090466635, 91114555615, 0⟩, ⟨1, 406, 2, 7040711, 8400000, 0, 0, 0⟩]
private theorem pr46_18_5ok : Graded 46 18 5 :=
  ⟨2, pr46_18_5, pr46_18_5i, by decide +kernel⟩

private def pr47_18_5 : Nat → Ticket 47 18 5
  | 0 => entry 578 c442_136_64 c395_118_59
  | _ => entry 6878 c430_136_64 c383_118_59
private def pr47_18_5i : List AQInterval := [⟨0, 399, 2, 6107579, 7213253, 67710466635, 65743184815, 0⟩, ⟨1, 391, 2, 7213254, 8400000, 0, 0, 0⟩]
private theorem pr47_18_5ok : Graded 47 18 5 :=
  ⟨2, pr47_18_5, pr47_18_5i, by decide +kernel⟩

private def pr48_18_5 : Nat → Ticket 48 18 5
  | 0 => entry 586 c450_136_64 c402_118_59
  | _ => entry 4084 c450_136_64 c402_118_59
private def pr48_18_5i : List AQInterval := [⟨0, 407, 2, 6238650, 7317817, 92183290714, 90147028028, 0⟩, ⟨1, 411, 2, 7317818, 8400000, 0, 0, 0⟩]
private theorem pr48_18_5ok : Graded 48 18 5 :=
  ⟨2, pr48_18_5, pr48_18_5i, by decide +kernel⟩

private def pr49_18_5 : Nat → Ticket 49 18 5
  | 0 => entry 586 c450_136_64 c401_118_59
  | _ => entry 3094 c450_136_64 c401_118_59
private def pr49_18_5i : List AQInterval := [⟨0, 409, 2, 6369721, 7481221, 66803290715, 64775657228, 0⟩, ⟨1, 415, 2, 7481222, 8400000, 0, 0, 0⟩]
private theorem pr49_18_5ok : Graded 49 18 5 :=
  ⟨2, pr49_18_5, pr49_18_5i, by decide +kernel⟩

private def pr50_18_5 : Nat → Ticket 50 18 5
  | 0 => entry 594 c450_144_69 c400_126_64
  | _ => entry 4312 c432_136_64 c382_118_59
private def pr50_18_5i : List AQInterval := [⟨1, 403, 2, 6500792, 7586742, 79827032025, 77827977171, 0⟩, ⟨1, 401, 2, 7586743, 8400000, 0, 0, 0⟩]
private theorem pr50_18_5ok : Graded 50 18 5 :=
  ⟨2, pr50_18_5, pr50_18_5i, by decide +kernel⟩

private def pr51_18_5 : Nat → Ticket 51 18 5
  | 0 => entry 586 c450_136_64 c399_118_59
  | _ => entry 3094 c450_136_64 c399_118_59
private def pr51_18_5i : List AQInterval := [⟨0, 411, 2, 6631863, 7701001, 9634859466, 7641646101, 0⟩, ⟨1, 417, 2, 7701002, 8400000, 0, 0, 0⟩]
private theorem pr51_18_5ok : Graded 51 18 5 :=
  ⟨2, pr51_18_5, pr51_18_5i, by decide +kernel⟩

private def pr52_18_5 : Nat → Ticket 52 18 5
  | 0 => entry 586 c450_136_64 c398_118_59
  | _ => entry 3094 c450_136_64 c398_118_59
private def pr52_18_5i : List AQInterval := [⟨0, 412, 2, 6762934, 7758193, 0, 0, 0⟩, ⟨1, 417, 2, 7758194, 8400000, 0, 0, 0⟩]
private theorem pr52_18_5ok : Graded 52 18 5 :=
  ⟨2, pr52_18_5, pr52_18_5i, by decide +kernel⟩

private def pr53_18_5 : Nat → Ticket 53 18 5
  | 0 => entry 586 c450_136_64 c397_118_59
  | _ => entry 3094 c450_136_64 c397_118_59
private def pr53_18_5i : List AQInterval := [⟨0, 414, 2, 6894005, 7865749, 0, 0, 0⟩, ⟨1, 418, 2, 7865750, 8400000, 0, 0, 0⟩]
private theorem pr53_18_5ok : Graded 53 18 5 :=
  ⟨2, pr53_18_5, pr53_18_5i, by decide +kernel⟩

private def pr54_18_5 : Nat → Ticket 54 18 5
  | 0 => entry 586 c450_136_64 c396_118_59
  | _ => entry 3094 c450_136_64 c396_118_59
private def pr54_18_5i : List AQInterval := [⟨0, 415, 2, 7025076, 7914797, 0, 0, 0⟩, ⟨1, 418, 2, 7914798, 8400000, 0, 0, 0⟩]
private theorem pr54_18_5ok : Graded 54 18 5 :=
  ⟨2, pr54_18_5, pr54_18_5i, by decide +kernel⟩

private def pr55_18_5 : Nat → Ticket 55 18 5
  | 0 => entry 586 c450_136_64 c395_118_59
  | _ => entry 3094 c450_136_64 c395_118_59
private def pr55_18_5i : List AQInterval := [⟨0, 416, 2, 7156147, 7961071, 0, 0, 0⟩, ⟨1, 419, 2, 7961072, 8400000, 0, 0, 0⟩]
private theorem pr55_18_5ok : Graded 55 18 5 :=
  ⟨2, pr55_18_5, pr55_18_5i, by decide +kernel⟩

private def pr56_18_5 : Nat → Ticket 56 18 5
  | 0 => entry 586 c450_136_64 c394_118_59
  | _ => entry 4084 c450_136_64 c394_118_59
private def pr56_18_5i : List AQInterval := [⟨0, 418, 2, 7287218, 8044683, 0, 0, 0⟩, ⟨1, 417, 2, 8044684, 8400000, 0, 0, 0⟩]
private theorem pr56_18_5ok : Graded 56 18 5 :=
  ⟨2, pr56_18_5, pr56_18_5i, by decide +kernel⟩

private def pr57_18_5 : Nat → Ticket 57 18 5
  | _ => entry 594 c450_144_69 c393_126_64
private def pr57_18_5i : List AQInterval := [⟨0, 418, 2, 7418289, 8400000, 0, 0, 0⟩]
private theorem pr57_18_5ok : Graded 57 18 5 :=
  ⟨1, pr57_18_5, pr57_18_5i, by decide +kernel⟩

private def pr58_18_5 : Nat → Ticket 58 18 5
  | _ => entry 594 c450_144_69 c392_126_64
private def pr58_18_5i : List AQInterval := [⟨0, 419, 2, 7549360, 8400000, 0, 0, 0⟩]
private theorem pr58_18_5ok : Graded 58 18 5 :=
  ⟨1, pr58_18_5, pr58_18_5i, by decide +kernel⟩

private def pr59_18_5 : Nat → Ticket 59 18 5
  | _ => entry 594 c450_144_69 c391_126_64
private def pr59_18_5i : List AQInterval := [⟨0, 419, 2, 7680431, 8400000, 0, 0, 0⟩]
private theorem pr59_18_5ok : Graded 59 18 5 :=
  ⟨1, pr59_18_5, pr59_18_5i, by decide +kernel⟩

private def pr60_18_5 : Nat → Ticket 60 18 5
  | _ => entry 594 c450_144_69 c390_126_64
private def pr60_18_5i : List AQInterval := [⟨0, 419, 2, 7811502, 8400000, 0, 0, 0⟩]
private theorem pr60_18_5ok : Graded 60 18 5 :=
  ⟨1, pr60_18_5, pr60_18_5i, by decide +kernel⟩

theorem group_18_5 (d : Nat) (h1 : 13 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 18 5) : Graded d 18 5 := by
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
  | 13 => exact pr13_18_5ok
  | 14 => exact pr14_18_5ok
  | 15 => exact pr15_18_5ok
  | 16 => exact pr16_18_5ok
  | 17 => exact pr17_18_5ok
  | 18 => exact pr18_18_5ok
  | 19 => exact pr19_18_5ok
  | 20 => exact pr20_18_5ok
  | 21 => exact pr21_18_5ok
  | 22 => exact pr22_18_5ok
  | 23 => exact pr23_18_5ok
  | 24 => exact pr24_18_5ok
  | 25 => exact pr25_18_5ok
  | 26 => exact pr26_18_5ok
  | 27 => exact pr27_18_5ok
  | 28 => exact pr28_18_5ok
  | 29 => exact pr29_18_5ok
  | 30 => exact pr30_18_5ok
  | 31 => exact pr31_18_5ok
  | 32 => exact pr32_18_5ok
  | 33 => exact pr33_18_5ok
  | 34 => exact pr34_18_5ok
  | 35 => exact pr35_18_5ok
  | 36 => exact pr36_18_5ok
  | 37 => exact pr37_18_5ok
  | 38 => exact pr38_18_5ok
  | 39 => exact pr39_18_5ok
  | 40 => exact pr40_18_5ok
  | 41 => exact pr41_18_5ok
  | 42 => exact pr42_18_5ok
  | 43 => exact pr43_18_5ok
  | 44 => exact pr44_18_5ok
  | 45 => exact pr45_18_5ok
  | 46 => exact pr46_18_5ok
  | 47 => exact pr47_18_5ok
  | 48 => exact pr48_18_5ok
  | 49 => exact pr49_18_5ok
  | 50 => exact pr50_18_5ok
  | 51 => exact pr51_18_5ok
  | 52 => exact pr52_18_5ok
  | 53 => exact pr53_18_5ok
  | 54 => exact pr54_18_5ok
  | 55 => exact pr55_18_5ok
  | 56 => exact pr56_18_5ok
  | 57 => exact pr57_18_5ok
  | 58 => exact pr58_18_5ok
  | 59 => exact pr59_18_5ok
  | 60 => exact pr60_18_5ok
  | _ + 61 => omega

end
end Koala7049
