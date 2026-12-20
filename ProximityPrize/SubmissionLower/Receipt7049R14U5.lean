import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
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
private def pr9_14_5 : Nat → Ticket 9 14 5
  | 0 => entry 586 c450_136_64 c441_122_59
  | 1 => entry 4234 c435_123_60 c426_109_55
  | _ => entry 9702 c432_136_64 c423_122_59
private def pr9_14_5i : List AQInterval := [⟨0, 361, 4, 1141026, 1796514, 0, 0, 0⟩, ⟨1, 346, 3, 1796515, 2747288, 124615147793, 120558560452, 0⟩, ⟨2, 358, 3, 2747289, 4728644, 106928481096, 102494814046, 0⟩, ⟨2, 317, 0, 4728645, 8400000, 0, 0, 0⟩]
private theorem pr9_14_5ok : Graded 9 14 5 :=
  ⟨3, pr9_14_5, pr9_14_5i, by decide +kernel⟩

private def pr10_14_5 : Nat → Ticket 10 14 5
  | 0 => entry 586 c450_136_64 c440_122_59
  | 1 => entry 4234 c435_123_60 c425_109_55
  | _ => entry 9702 c432_136_64 c422_122_59
private def pr10_14_5i : List AQInterval := [⟨0, 364, 4, 1272097, 1918768, 0, 0, 0⟩, ⟨1, 348, 3, 1918769, 2871233, 94897280695, 91088634733, 0⟩, ⟨2, 360, 3, 2871234, 4856130, 67377620730, 63189616029, 0⟩, ⟨2, 317, 0, 4856131, 8400000, 0, 0, 0⟩]
private theorem pr10_14_5ok : Graded 10 14 5 :=
  ⟨3, pr10_14_5, pr10_14_5i, by decide +kernel⟩

private def pr11_14_5 : Nat → Ticket 11 14 5
  | 0 => entry 558 c435_123_60 c424_109_55
  | 1 => entry 6088 c412_123_60 c401_109_55
  | 2 => entry 9702 c432_136_64 c421_122_59
  | _ => entry 14553 c432_136_64 c421_122_59
private def pr11_14_5i : List AQInterval := [⟨0, 348, 3, 1403168, 2076761, 311428735207, 299515361215, 0⟩, ⟨1, 332, 3, 2076762, 3171660, 45493653415, 41871586897, 0⟩, ⟨2, 366, 3, 3171661, 5241670, 0, 0, 0⟩, ⟨3, 317, 0, 5241671, 8400000, 0, 0, 0⟩]
private theorem pr11_14_5ok : Graded 11 14 5 :=
  ⟨4, pr11_14_5, pr11_14_5i, by decide +kernel⟩

private def pr12_14_5 : Nat → Ticket 12 14 5
  | 0 => entry 558 c435_123_60 c423_109_55
  | 1 => entry 4234 c435_123_60 c423_109_55
  | 2 => entry 10144 c450_144_69 c438_130_64
  | _ => entry 14553 c432_136_64 c420_122_59
private def pr12_14_5i : List AQInterval := [⟨0, 350, 3, 1534239, 2277003, 251292430985, 244485464286, 0⟩, ⟨1, 355, 3, 2277004, 3315174, 15984089279, 12380681575, 0⟩, ⟨2, 381, 3, 3315175, 5466356, 112691583032, 107489326963, 0⟩, ⟨3, 317, 0, 5466357, 8400000, 0, 0, 0⟩]
private theorem pr12_14_5ok : Graded 12 14 5 :=
  ⟨4, pr12_14_5, pr12_14_5i, by decide +kernel⟩

private def pr13_14_5 : Nat → Ticket 13 14 5
  | 0 => entry 558 c435_123_60 c422_109_55
  | 1 => entry 6351 c435_123_60 c422_109_55
  | 2 => entry 9132 c412_123_60 c399_109_55
  | _ => entry 14553 c432_136_64 c419_122_59
private def pr13_14_5i : List AQInterval := [⟨0, 352, 3, 1665310, 2437195, 205757976595, 199719718344, 0⟩, ⟨1, 355, 3, 2437196, 3647860, 0, 0, 0⟩, ⟨2, 338, 2, 3647861, 6525798, 433195942713, 429868001227, 0⟩, ⟨3, 317, 0, 6525799, 8400000, 0, 0, 0⟩]
private theorem pr13_14_5ok : Graded 13 14 5 :=
  ⟨4, pr13_14_5, pr13_14_5i, by decide +kernel⟩

private def pr14_14_5 : Nat → Ticket 14 14 5
  | 0 => entry 535 c412_123_60 c398_109_55
  | 1 => entry 6088 c412_123_60 c398_109_55
  | _ => entry 10144 c450_144_69 c436_130_64
private def pr14_14_5i : List AQInterval := [⟨0, 338, 3, 1796381, 2545368, 169523933551, 164439255261, 0⟩, ⟨1, 340, 3, 2545369, 3626567, 0, 0, 0⟩, ⟨2, 386, 3, 3626568, 5794719, 0, 0, 0⟩, ⟨2, 331, 0, 5794720, 8400000, 0, 0, 0⟩]
private theorem pr14_14_5ok : Graded 14 14 5 :=
  ⟨3, pr14_14_5, pr14_14_5i, by decide +kernel⟩

private def pr15_14_5 : Nat → Ticket 15 14 5
  | 0 => entry 518 c395_123_60 c380_109_55
  | 1 => entry 4761 c395_123_60 c380_109_55
  | 2 => entry 7114 c450_136_64 c435_122_59
  | _ => entry 9390 c450_136_64 c435_122_59
private def pr15_14_5i : List AQInterval := [⟨0, 327, 3, 1927452, 2561101, 141476995102, 136270512878, 0⟩, ⟨1, 328, 3, 2561102, 3352870, 0, 0, 0⟩, ⟨2, 382, 3, 3352871, 4908110, 0, 0, 0⟩, ⟨3, 331, 0, 4908111, 8400000, 2099369294526, 2098481745451, 0⟩]
private theorem pr15_14_5ok : Graded 15 14 5 :=
  ⟨4, pr15_14_5, pr15_14_5i, by decide +kernel⟩

private def pr16_14_5 : Nat → Ticket 16 14 5
  | 0 => entry 535 c412_123_60 c396_109_55
  | 1 => entry 6088 c412_123_60 c396_109_55
  | _ => entry 10144 c450_144_69 c434_130_64
private def pr16_14_5i : List AQInterval := [⟨0, 342, 3, 2058523, 2822281, 95938779984, 91722395322, 0⟩, ⟨1, 345, 3, 2822282, 3863502, 0, 0, 0⟩, ⟨2, 390, 3, 3863503, 5969638, 0, 0, 0⟩, ⟨2, 331, 0, 5969639, 8400000, 0, 0, 0⟩]
private theorem pr16_14_5ok : Graded 16 14 5 :=
  ⟨3, pr16_14_5, pr16_14_5i, by decide +kernel⟩

private def pr17_14_5 : Nat → Ticket 17 14 5
  | 0 => entry 578 c450_128_63 c433_114_58
  | 1 => entry 5311 c450_128_63 c433_114_58
  | 2 => entry 7010 c450_128_63 c433_114_58
  | _ => entry 7751 c356_128_63 c339_114_58
private def pr17_14_5i : List AQInterval := [⟨0, 372, 3, 2189594, 2912890, 254178677931, 246500190898, 0⟩, ⟨1, 374, 3, 2912891, 3942290, 0, 0, 0⟩, ⟨2, 394, 3, 3942291, 5284267, 0, 0, 0⟩, ⟨3, 262, 0, 5284268, 8400000, 1023161273446, 1022780829877, 0⟩]
private theorem pr17_14_5ok : Graded 17 14 5 :=
  ⟨4, pr17_14_5, pr17_14_5i, by decide +kernel⟩

private def pr18_14_5 : Nat → Ticket 18 14 5
  | 0 => entry 518 c395_123_60 c377_109_55
  | 1 => entry 4084 c450_136_64 c432_122_59
  | 2 => entry 7211 c450_144_69 c432_130_64
  | _ => entry 12394 c450_136_64 c432_122_59
private def pr18_14_5i : List AQInterval := [⟨0, 333, 3, 2320665, 2962337, 43713845605, 38303475411, 0⟩, ⟨1, 376, 3, 2962338, 3716638, 246136106535, 239055204369, 0⟩, ⟨2, 388, 3, 3716639, 5258924, 44827378233, 39870397231, 0⟩, ⟨3, 326, 0, 5258925, 8400000, 2102359733891, 2101547536000, 0⟩]
private theorem pr18_14_5ok : Graded 18 14 5 :=
  ⟨4, pr18_14_5, pr18_14_5i, by decide +kernel⟩

private def pr19_14_5 : Nat → Ticket 19 14 5
  | 0 => entry 518 c395_123_60 c376_109_55
  | 1 => entry 4084 c450_136_64 c431_122_59
  | 2 => entry 7211 c450_144_69 c431_130_64
  | _ => entry 9390 c450_136_64 c431_122_59
private def pr19_14_5i : List AQInterval := [⟨0, 336, 3, 2451736, 3142643, 14761807294, 11493750880, 0⟩, ⟨1, 380, 3, 3142644, 4020323, 174781121779, 169244032611, 0⟩, ⟨2, 394, 3, 4020324, 5623179, 0, 0, 0⟩, ⟨3, 331, 0, 5623180, 8400000, 1959687019258, 1958847925108, 0⟩]
private theorem pr19_14_5ok : Graded 19 14 5 :=
  ⟨4, pr19_14_5, pr19_14_5i, by decide +kernel⟩

private def pr20_14_5 : Nat → Ticket 20 14 5
  | 0 => entry 558 c435_123_60 c415_109_55
  | 1 => entry 6468 c432_136_64 c412_122_59
  | 2 => entry 9132 c412_123_60 c392_109_55
  | _ => entry 14553 c432_136_64 c412_122_59
private def pr20_14_5i : List AQInterval := [⟨0, 368, 3, 2582807, 3420409, 0, 0, 0⟩, ⟨1, 369, 3, 3420410, 4593690, 15964398478, 11793477321, 0⟩, ⟨2, 349, 2, 4593691, 7488483, 284504604796, 281263592771, 0⟩, ⟨3, 317, 0, 7488484, 8400000, 0, 0, 0⟩]
private theorem pr20_14_5ok : Graded 20 14 5 :=
  ⟨4, pr20_14_5, pr20_14_5i, by decide +kernel⟩

private def pr21_14_5 : Nat → Ticket 21 14 5
  | 0 => entry 578 c450_128_63 c429_114_58
  | 1 => entry 5311 c450_128_63 c429_114_58
  | 2 => entry 7751 c356_128_63 c335_114_58
  | _ => entry 10231 c356_128_63 c335_114_58
private def pr21_14_5i : List AQInterval := [⟨0, 381, 3, 2713878, 3524207, 96906527077, 92005164926, 0⟩, ⟨1, 385, 3, 3524208, 4493395, 0, 0, 0⟩, ⟨2, 307, 2, 4493396, 6702790, 267495709742, 263146649697, 0⟩, ⟨3, 262, 0, 6702791, 8400000, 0, 0, 0⟩]
private theorem pr21_14_5ok : Graded 21 14 5 :=
  ⟨4, pr21_14_5, pr21_14_5i, by decide +kernel⟩

private def pr22_14_5 : Nat → Ticket 22 14 5
  | 0 => entry 558 c435_123_60 c413_109_55
  | 1 => entry 6468 c432_136_64 c410_122_59
  | 2 => entry 8776 c391_123_60 c369_109_55
  | _ => entry 14553 c432_136_64 c410_122_59
private def pr22_14_5i : List AQInterval := [⟨0, 372, 3, 2844949, 3630490, 0, 0, 0⟩, ⟨1, 372, 3, 3630491, 4727409, 0, 0, 0⟩, ⟨2, 335, 2, 4727410, 7494979, 198273899230, 195544084548, 0⟩, ⟨3, 317, 0, 7494980, 8400000, 0, 0, 0⟩]
private theorem pr22_14_5ok : Graded 22 14 5 :=
  ⟨4, pr22_14_5, pr22_14_5i, by decide +kernel⟩

private def pr23_14_5 : Nat → Ticket 23 14 5
  | 0 => entry 573 c450_123_60 c427_109_55
  | 1 => entry 5270 c450_123_60 c427_109_55
  | 2 => entry 7619 c353_123_60 c330_109_55
  | _ => entry 9820 c342_123_60 c319_109_55
private def pr23_14_5i : List AQInterval := [⟨0, 385, 3, 2976020, 3747215, 0, 0, 0⟩, ⟨1, 388, 3, 3747216, 4435308, 0, 0, 0⟩, ⟨2, 303, 2, 4435309, 6459708, 204799423155, 201351925447, 0⟩, ⟨3, 251, 0, 6459709, 8400000, 0, 0, 0⟩]
private theorem pr23_14_5ok : Graded 23 14 5 :=
  ⟨4, pr23_14_5, pr23_14_5i, by decide +kernel⟩

private def pr24_14_5 : Nat → Ticket 24 14 5
  | 0 => entry 573 c450_123_60 c426_109_55
  | 1 => entry 5270 c450_123_60 c426_109_55
  | 2 => entry 7619 c353_123_60 c329_109_55
  | _ => entry 9820 c342_123_60 c318_109_55
private def pr24_14_5i : List AQInterval := [⟨0, 388, 3, 3107091, 3882916, 0, 0, 0⟩, ⟨1, 391, 3, 3882917, 4529700, 0, 0, 0⟩, ⟨2, 304, 2, 4529701, 6588904, 178666848924, 175717190738, 0⟩, ⟨3, 251, 0, 6588905, 8400000, 0, 0, 0⟩]
private theorem pr24_14_5ok : Graded 24 14 5 :=
  ⟨4, pr24_14_5, pr24_14_5i, by decide +kernel⟩

private def pr25_14_5 : Nat → Ticket 25 14 5
  | 0 => entry 586 c450_136_64 c425_122_59
  | 1 => entry 4084 c450_136_64 c425_122_59
  | _ => entry 7114 c450_136_64 c425_122_59
private def pr25_14_5i : List AQInterval := [⟨0, 390, 3, 3238162, 3897214, 243251941550, 235123270548, 0⟩, ⟨1, 392, 3, 3897215, 4738425, 0, 0, 0⟩, ⟨2, 406, 3, 4738426, 5925476, 0, 0, 0⟩, ⟨2, 397, 2, 5925477, 8400000, 430249061926, 426184119278, 0⟩]
private theorem pr25_14_5ok : Graded 25 14 5 :=
  ⟨3, pr25_14_5, pr25_14_5i, by decide +kernel⟩

private def pr26_14_5 : Nat → Ticket 26 14 5
  | 0 => entry 586 c450_136_64 c424_122_59
  | 1 => entry 4084 c450_136_64 c424_122_59
  | _ => entry 7114 c450_136_64 c424_122_59
private def pr26_14_5i : List AQInterval := [⟨0, 392, 3, 3369233, 4065073, 184364382146, 177324100424, 0⟩, ⟨1, 395, 3, 4065074, 4896418, 0, 0, 0⟩, ⟨2, 409, 3, 4896419, 6029723, 0, 0, 0⟩, ⟨2, 398, 2, 6029724, 8400000, 419577818247, 415655339113, 0⟩]
private theorem pr26_14_5ok : Graded 26 14 5 :=
  ⟨3, pr26_14_5, pr26_14_5i, by decide +kernel⟩

private def pr27_14_5 : Nat → Ticket 27 14 5
  | 0 => entry 586 c450_136_64 c423_122_59
  | 1 => entry 5390 c450_136_64 c423_122_59
  | _ => entry 7114 c450_136_64 c423_122_59
private def pr27_14_5i : List AQInterval := [⟨0, 394, 3, 3500304, 4213971, 133913372276, 127728801341, 0⟩, ⟨1, 396, 3, 4213972, 5122065, 0, 0, 0⟩, ⟨2, 413, 3, 5122066, 6167252, 0, 0, 0⟩, ⟨2, 399, 2, 6167253, 8400000, 357964763621, 354524583457, 0⟩]
private theorem pr27_14_5ok : Graded 27 14 5 :=
  ⟨3, pr27_14_5, pr27_14_5i, by decide +kernel⟩

private def pr28_14_5 : Nat → Ticket 28 14 5
  | 0 => entry 586 c450_136_64 c422_122_59
  | 1 => entry 5390 c450_136_64 c422_122_59
  | _ => entry 7114 c450_136_64 c422_122_59
private def pr28_14_5i : List AQInterval := [⟨0, 396, 3, 3631375, 4349606, 89395064597, 84027974298, 0⟩, ⟨1, 398, 3, 4349607, 5203237, 0, 0, 0⟩, ⟨2, 414, 3, 5203238, 6172872, 0, 0, 0⟩, ⟨2, 399, 2, 6172873, 8400000, 426778006141, 421858364722, 0⟩]
private theorem pr28_14_5ok : Graded 28 14 5 :=
  ⟨3, pr28_14_5, pr28_14_5i, by decide +kernel⟩

private def pr29_14_5 : Nat → Ticket 29 14 5
  | 0 => entry 586 c450_136_64 c421_122_59
  | 1 => entry 5541 c345_112_54 c316_98_49
  | _ => entry 8294 c395_123_60 c366_109_55
private def pr29_14_5i : List AQInterval := [⟨0, 399, 3, 3762446, 4526295, 56744852091, 51362821514, 0⟩, ⟨1, 298, 2, 4526296, 5826979, 76990998374, 75029517075, 0⟩, ⟨2, 352, 2, 5826980, 8400000, 1066560141, 0, 0⟩]
private theorem pr29_14_5ok : Graded 29 14 5 :=
  ⟨3, pr29_14_5, pr29_14_5i, by decide +kernel⟩

private def pr30_14_5 : Nat → Ticket 30 14 5
  | 0 => entry 586 c450_136_64 c420_122_59
  | 1 => entry 5541 c345_112_54 c315_98_49
  | _ => entry 9390 c450_136_64 c420_122_59
private def pr30_14_5i : List AQInterval := [⟨0, 401, 3, 3893517, 4645950, 19937847972, 15072804771, 0⟩, ⟨1, 300, 2, 4645951, 6020134, 60525309806, 58760404912, 0⟩, ⟨2, 393, 2, 6020135, 8400000, 434942230001, 428914482819, 0⟩]
private theorem pr30_14_5ok : Graded 30 14 5 :=
  ⟨3, pr30_14_5, pr30_14_5i, by decide +kernel⟩

private def pr31_14_5 : Nat → Ticket 31 14 5
  | 0 => entry 586 c450_136_64 c419_122_59
  | 1 => entry 5541 c345_112_54 c314_98_49
  | _ => entry 9390 c450_136_64 c419_122_59
private def pr31_14_5i : List AQInterval := [⟨0, 403, 3, 4024588, 4754809, 0, 0, 0⟩, ⟨1, 301, 2, 4754810, 6126538, 41401611946, 39685361486, 0⟩, ⟨2, 394, 2, 6126539, 8400000, 395339423053, 389788527519, 0⟩]
private theorem pr31_14_5ok : Graded 31 14 5 :=
  ⟨3, pr31_14_5, pr31_14_5i, by decide +kernel⟩

private def pr32_14_5 : Nat → Ticket 32 14 5
  | 0 => entry 586 c450_136_64 c418_122_59
  | 1 => entry 5541 c345_112_54 c313_98_49
  | _ => entry 9390 c450_136_64 c418_122_59
private def pr32_14_5i : List AQInterval := [⟨0, 405, 3, 4155659, 4853671, 0, 0, 0⟩, ⟨1, 302, 2, 4853672, 6216109, 27238853835, 25471876937, 0⟩, ⟨2, 395, 2, 6216110, 8400000, 379832026728, 374428105217, 0⟩]
private theorem pr32_14_5ok : Graded 32 14 5 :=
  ⟨3, pr32_14_5, pr32_14_5i, by decide +kernel⟩

private def pr33_14_5 : Nat → Ticket 33 14 5
  | 0 => entry 594 c450_144_69 c417_130_64
  | 1 => entry 4509 c450_144_69 c417_130_64
  | _ => entry 8776 c391_123_60 c358_109_55
private def pr33_14_5i : List AQInterval := [⟨0, 407, 3, 4286730, 4967367, 70116578948, 64637677030, 0⟩, ⟨1, 410, 3, 4967368, 5719430, 0, 0, 0⟩, ⟨2, 346, 2, 5719431, 8400000, 44170257000, 42069144583, 0⟩]
private theorem pr33_14_5ok : Graded 33 14 5 :=
  ⟨3, pr33_14_5, pr33_14_5i, by decide +kernel⟩

private def pr34_14_5 : Nat → Ticket 34 14 5
  | 0 => entry 594 c450_144_69 c416_130_64
  | 1 => entry 4509 c450_144_69 c416_130_64
  | _ => entry 8776 c391_123_60 c357_109_55
private def pr34_14_5i : List AQInterval := [⟨0, 410, 3, 4417801, 5150408, 29286185424, 24323671840, 0⟩, ⟨1, 414, 3, 5150409, 5892170, 0, 0, 0⟩, ⟨2, 348, 2, 5892171, 8400000, 8255011458, 6265531826, 0⟩]
private theorem pr34_14_5ok : Graded 34 14 5 :=
  ⟨3, pr34_14_5, pr34_14_5i, by decide +kernel⟩

private def pr35_14_5 : Nat → Ticket 35 14 5
  | 0 => entry 594 c450_144_69 c415_130_64
  | 1 => entry 4509 c450_144_69 c415_130_64
  | _ => entry 8776 c391_123_60 c356_109_55
private def pr35_14_5i : List AQInterval := [⟨0, 412, 3, 4548872, 5267634, 0, 0, 0⟩, ⟨1, 416, 3, 5267635, 5955051, 0, 0, 0⟩, ⟨2, 348, 2, 5955052, 8400000, 0, 0, 0⟩]
private theorem pr35_14_5ok : Graded 35 14 5 :=
  ⟨3, pr35_14_5, pr35_14_5i, by decide +kernel⟩

private def pr36_14_5 : Nat → Ticket 36 14 5
  | 0 => entry 594 c450_144_69 c414_130_64
  | 1 => entry 4509 c450_144_69 c414_130_64
  | _ => entry 8776 c391_123_60 c355_109_55
private def pr36_14_5i : List AQInterval := [⟨0, 414, 3, 4679943, 5368192, 0, 0, 0⟩, ⟨1, 417, 3, 5368193, 5968529, 0, 0, 0⟩, ⟨2, 348, 2, 5968530, 8400000, 2821766992, 839854102, 0⟩]
private theorem pr36_14_5ok : Graded 36 14 5 :=
  ⟨3, pr36_14_5, pr36_14_5i, by decide +kernel⟩

private def pr37_14_5 : Nat → Ticket 37 14 5
  | 0 => entry 594 c450_144_69 c413_130_64
  | 1 => entry 4198 c345_112_54 c308_98_49
  | _ => entry 4761 c395_123_60 c358_109_55
private def pr37_14_5i : List AQInterval := [⟨0, 416, 3, 4811014, 5458769, 0, 0, 0⟩, ⟨1, 310, 2, 5458770, 6486931, 0, 0, 0⟩, ⟨2, 362, 2, 6486932, 8400000, 0, 0, 0⟩]
private theorem pr37_14_5ok : Graded 37 14 5 :=
  ⟨3, pr37_14_5, pr37_14_5i, by decide +kernel⟩

private def pr38_14_5 : Nat → Ticket 38 14 5
  | 0 => entry 594 c450_144_69 c412_130_64
  | 1 => entry 5541 c345_112_54 c307_98_49
  | _ => entry 7114 c450_136_64 c412_122_59
private def pr38_14_5i : List AQInterval := [⟨0, 418, 3, 4942085, 5543569, 0, 0, 0⟩, ⟨1, 309, 2, 5543570, 6639405, 0, 0, 0⟩, ⟨2, 400, 2, 6639406, 8400000, 348461028619, 341263601669, 0⟩]
private theorem pr38_14_5ok : Graded 38 14 5 :=
  ⟨3, pr38_14_5, pr38_14_5i, by decide +kernel⟩

private def pr39_14_5 : Nat → Ticket 39 14 5
  | 0 => entry 594 c450_144_69 c411_130_64
  | 1 => entry 4198 c345_112_54 c306_98_49
  | _ => entry 4761 c395_123_60 c356_109_55
private def pr39_14_5i : List AQInterval := [⟨0, 421, 3, 5073156, 5659080, 0, 0, 0⟩, ⟨1, 312, 2, 5659081, 6571830, 0, 0, 0⟩, ⟨2, 363, 2, 6571831, 8400000, 0, 0, 0⟩]
private theorem pr39_14_5ok : Graded 39 14 5 :=
  ⟨3, pr39_14_5, pr39_14_5i, by decide +kernel⟩

private def pr40_14_5 : Nat → Ticket 40 14 5
  | 0 => entry 457 c345_112_54 c305_98_49
  | 1 => entry 4761 c395_123_60 c355_109_55
  | _ => entry 5390 c450_136_64 c410_122_59
private def pr40_14_5i : List AQInterval := [⟨0, 316, 2, 5204227, 5856078, 71058997565, 67883111122, 0⟩, ⟨1, 351, 2, 5856079, 7050916, 168638505883, 163487159832, 0⟩, ⟨2, 408, 2, 7050917, 8400000, 343366731722, 328122533994, 0⟩]
private theorem pr40_14_5ok : Graded 40 14 5 :=
  ⟨3, pr40_14_5, pr40_14_5i, by decide +kernel⟩

private def pr41_14_5 : Nat → Ticket 41 14 5
  | 0 => entry 468 c356_112_54 c315_98_49
  | 1 => entry 5851 c391_123_60 c350_109_55
  | _ => entry 6468 c432_136_64 c391_122_59
private def pr41_14_5i : List AQInterval := [⟨0, 325, 2, 5335298, 5957901, 77452601563, 74540556576, 0⟩, ⟨1, 348, 2, 5957902, 7454968, 94704274162, 91959037589, 0⟩, ⟨2, 400, 2, 7454969, 8400000, 20361681039, 17598426998, 0⟩]
private theorem pr41_14_5ok : Graded 41 14 5 :=
  ⟨3, pr41_14_5, pr41_14_5i, by decide +kernel⟩

private def pr42_14_5 : Nat → Ticket 42 14 5
  | 0 => entry 468 c356_112_54 c314_98_49
  | 1 => entry 5851 c391_123_60 c349_109_55
  | _ => entry 6468 c432_136_64 c390_122_59
private def pr42_14_5i : List AQInterval := [⟨0, 328, 2, 5466369, 6173324, 65770138359, 63406923941, 0⟩, ⟨1, 351, 2, 6173325, 7814491, 40975923505, 38586812892, 0⟩, ⟨2, 404, 2, 7814492, 8400000, 0, 0, 0⟩]
private theorem pr42_14_5ok : Graded 42 14 5 :=
  ⟨3, pr42_14_5, pr42_14_5i, by decide +kernel⟩

private def pr43_14_5 : Nat → Ticket 43 14 5
  | 0 => entry 594 c450_144_69 c407_130_64
  | 1 => entry 3645 c357_123_60 c314_109_55
  | _ => entry 6468 c432_136_64 c389_122_59
private def pr43_14_5i : List AQInterval := [⟨0, 429, 3, 5597440, 5829353, 0, 0, 0⟩, ⟨1, 323, 2, 5829354, 6705803, 56474981709, 53865229521, 0⟩, ⟨2, 387, 2, 6705804, 8400000, 269558463559, 263827009924, 0⟩]
private theorem pr43_14_5ok : Graded 43 14 5 :=
  ⟨3, pr43_14_5, pr43_14_5i, by decide +kernel⟩

private def pr44_14_5 : Nat → Ticket 44 14 5
  | 0 => entry 465 c342_123_60 c298_109_55
  | 1 => entry 4623 c380_123_60 c336_109_55
  | _ => entry 5637 c342_123_60 c298_109_55
private def pr44_14_5i : List AQInterval := [⟨0, 318, 2, 5728511, 6314182, 85676714907, 82210385357, 0⟩, ⟨1, 345, 2, 6314183, 7653701, 0, 0, 0⟩, ⟨2, 336, 2, 7653702, 8400000, 0, 0, 0⟩]
private theorem pr44_14_5ok : Graded 44 14 5 :=
  ⟨3, pr44_14_5, pr44_14_5i, by decide +kernel⟩

private def pr45_14_5 : Nat → Ticket 45 14 5
  | 0 => entry 480 c357_123_60 c312_109_55
  | _ => entry 6034 c394_136_64 c349_122_59
private def pr45_14_5i : List AQInterval := [⟨0, 332, 2, 5859582, 6606784, 108269751282, 104906730296, 0⟩, ⟨1, 358, 2, 6606785, 8400000, 80022619944, 77258472771, 0⟩]
private theorem pr45_14_5ok : Graded 45 14 5 :=
  ⟨2, pr45_14_5, pr45_14_5i, by decide +kernel⟩

private def pr46_14_5 : Nat → Ticket 46 14 5
  | 0 => entry 484 c356_128_63 c310_114_58
  | 1 => entry 4815 c396_128_63 c350_114_58
  | _ => entry 5872 c356_128_63 c310_114_58
private def pr46_14_5i : List AQInterval := [⟨0, 331, 2, 5990653, 6585920, 137407739261, 130610385303, 0⟩, ⟨1, 359, 2, 6585921, 8004765, 25122346595, 22767214653, 0⟩, ⟨2, 351, 2, 8004766, 8400000, 0, 0, 0⟩]
private theorem pr46_14_5ok : Graded 46 14 5 :=
  ⟨3, pr46_14_5, pr46_14_5i, by decide +kernel⟩

private def pr47_14_5 : Nat → Ticket 47 14 5
  | 0 => entry 498 c375_123_60 c328_109_55
  | _ => entry 6088 c412_123_60 c365_109_55
private def pr47_14_5i : List AQInterval := [⟨0, 347, 2, 6121724, 6858605, 106919126261, 102299315275, 0⟩, ⟨1, 374, 2, 6858606, 8400000, 5347483723, 3190700831, 0⟩]
private theorem pr47_14_5ok : Graded 47 14 5 :=
  ⟨2, pr47_14_5, pr47_14_5i, by decide +kernel⟩

private def pr48_14_5 : Nat → Ticket 48 14 5
  | 0 => entry 484 c356_128_63 c308_114_58
  | _ => entry 5872 c356_128_63 c308_114_58
private def pr48_14_5i : List AQInterval := [⟨0, 336, 2, 6252795, 7225899, 43698829837, 41083508270, 0⟩, ⟨1, 337, 2, 7225900, 8400000, 0, 0, 0⟩]
private theorem pr48_14_5ok : Graded 48 14 5 :=
  ⟨2, pr48_14_5, pr48_14_5i, by decide +kernel⟩

private def pr49_14_5 : Nat → Ticket 49 14 5
  | 0 => entry 486 c363_123_60 c314_109_55
  | _ => entry 5900 c363_123_60 c314_109_55
private def pr49_14_5i : List AQInterval := [⟨0, 343, 2, 6383866, 7384479, 1342140021, 0, 0⟩, ⟨1, 344, 2, 7384480, 8400000, 0, 0, 0⟩]
private theorem pr49_14_5ok : Graded 49 14 5 :=
  ⟨2, pr49_14_5, pr49_14_5i, by decide +kernel⟩

private def pr50_14_5 : Nat → Ticket 50 14 5
  | 0 => entry 495 c367_128_63 c317_114_58
  | _ => entry 3371 c356_128_63 c306_114_58
private def pr50_14_5i : List AQInterval := [⟨0, 347, 2, 6514937, 7565781, 20327270058, 17975730338, 0⟩, ⟨1, 346, 2, 7565782, 8400000, 0, 0, 0⟩]
private theorem pr50_14_5ok : Graded 50 14 5 :=
  ⟨2, pr50_14_5, pr50_14_5i, by decide +kernel⟩

private def pr51_14_5 : Nat → Ticket 51 14 5
  | 0 => entry 493 c370_123_60 c319_109_55
  | _ => entry 5900 c363_123_60 c312_109_55
private def pr51_14_5i : List AQInterval := [⟨0, 351, 2, 6646008, 7608039, 0, 0, 0⟩, ⟨1, 347, 2, 7608040, 8400000, 0, 0, 0⟩]
private theorem pr51_14_5ok : Graded 51 14 5 :=
  ⟨2, pr51_14_5, pr51_14_5i, by decide +kernel⟩

private def pr52_14_5 : Nat → Ticket 52 14 5
  | 0 => entry 503 c380_123_60 c328_109_55
  | _ => entry 3435 c370_123_60 c318_109_55
private def pr52_14_5i : List AQInterval := [⟨0, 359, 2, 6777079, 7698610, 0, 0, 0⟩, ⟨1, 357, 2, 7698611, 8400000, 0, 0, 0⟩]
private theorem pr52_14_5ok : Graded 52 14 5 :=
  ⟨2, pr52_14_5, pr52_14_5i, by decide +kernel⟩

private def pr53_14_5 : Nat → Ticket 53 14 5
  | 0 => entry 514 c378_136_64 c325_122_59
  | _ => entry 3579 c378_136_64 c325_122_59
private def pr53_14_5i : List AQInterval := [⟨0, 360, 2, 6908150, 8127646, 52170254868, 49563083082, 0⟩, ⟨1, 368, 2, 8127647, 8400000, 0, 0, 0⟩]
private theorem pr53_14_5ok : Graded 53 14 5 :=
  ⟨2, pr53_14_5, pr53_14_5i, by decide +kernel⟩

private def pr54_14_5 : Nat → Ticket 54 14 5
  | 0 => entry 514 c378_136_64 c324_122_59
  | _ => entry 3579 c378_136_64 c324_122_59
private def pr54_14_5i : List AQInterval := [⟨0, 361, 2, 7039221, 8272497, 8941645845, 6572334273, 0⟩, ⟨1, 370, 2, 8272498, 8400000, 0, 0, 0⟩]
private theorem pr54_14_5ok : Graded 54 14 5 :=
  ⟨2, pr54_14_5, pr54_14_5i, by decide +kernel⟩

private def pr55_14_5 : Nat → Ticket 55 14 5
  | _ => entry 514 c378_136_64 c323_122_59
private def pr55_14_5i : List AQInterval := [⟨0, 363, 2, 7170292, 8400000, 0, 0, 0⟩]
private theorem pr55_14_5ok : Graded 55 14 5 :=
  ⟨1, pr55_14_5, pr55_14_5i, by decide +kernel⟩

private def pr56_14_5 : Nat → Ticket 56 14 5
  | _ => entry 530 c394_136_64 c338_122_59
private def pr56_14_5i : List AQInterval := [⟨0, 374, 2, 7301363, 8400000, 11900830940, 9396291541, 0⟩]
private theorem pr56_14_5ok : Graded 56 14 5 :=
  ⟨1, pr56_14_5, pr56_14_5i, by decide +kernel⟩

private def pr57_14_5 : Nat → Ticket 57 14 5
  | _ => entry 524 c396_128_63 c339_114_58
private def pr57_14_5i : List AQInterval := [⟨0, 379, 2, 7432434, 8400000, 0, 0, 0⟩]
private theorem pr57_14_5ok : Graded 57 14 5 :=
  ⟨1, pr57_14_5, pr57_14_5i, by decide +kernel⟩

private def pr58_14_5 : Nat → Ticket 58 14 5
  | _ => entry 571 c427_144_69 c369_130_64
private def pr58_14_5i : List AQInterval := [⟨0, 398, 2, 7563505, 8400000, 197683727899, 193160973726, 0⟩]
private theorem pr58_14_5ok : Graded 58 14 5 :=
  ⟨1, pr58_14_5, pr58_14_5i, by decide +kernel⟩

private def pr59_14_5 : Nat → Ticket 59 14 5
  | _ => entry 510 c375_135_66 c316_121_61
private def pr59_14_5i : List AQInterval := [⟨0, 362, 2, 7694576, 8400000, 0, 0, 0⟩]
private theorem pr59_14_5ok : Graded 59 14 5 :=
  ⟨1, pr59_14_5, pr59_14_5i, by decide +kernel⟩

private def pr60_14_5 : Nat → Ticket 60 14 5
  | _ => entry 506 c378_128_63 c318_114_58
private def pr60_14_5i : List AQInterval := [⟨0, 368, 2, 7825647, 8400000, 0, 0, 0⟩]
private theorem pr60_14_5ok : Graded 60 14 5 :=
  ⟨1, pr60_14_5, pr60_14_5i, by decide +kernel⟩

theorem group_14_5 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 14 5) : Graded d 14 5 := by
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
  | 9 => exact pr9_14_5ok
  | 10 => exact pr10_14_5ok
  | 11 => exact pr11_14_5ok
  | 12 => exact pr12_14_5ok
  | 13 => exact pr13_14_5ok
  | 14 => exact pr14_14_5ok
  | 15 => exact pr15_14_5ok
  | 16 => exact pr16_14_5ok
  | 17 => exact pr17_14_5ok
  | 18 => exact pr18_14_5ok
  | 19 => exact pr19_14_5ok
  | 20 => exact pr20_14_5ok
  | 21 => exact pr21_14_5ok
  | 22 => exact pr22_14_5ok
  | 23 => exact pr23_14_5ok
  | 24 => exact pr24_14_5ok
  | 25 => exact pr25_14_5ok
  | 26 => exact pr26_14_5ok
  | 27 => exact pr27_14_5ok
  | 28 => exact pr28_14_5ok
  | 29 => exact pr29_14_5ok
  | 30 => exact pr30_14_5ok
  | 31 => exact pr31_14_5ok
  | 32 => exact pr32_14_5ok
  | 33 => exact pr33_14_5ok
  | 34 => exact pr34_14_5ok
  | 35 => exact pr35_14_5ok
  | 36 => exact pr36_14_5ok
  | 37 => exact pr37_14_5ok
  | 38 => exact pr38_14_5ok
  | 39 => exact pr39_14_5ok
  | 40 => exact pr40_14_5ok
  | 41 => exact pr41_14_5ok
  | 42 => exact pr42_14_5ok
  | 43 => exact pr43_14_5ok
  | 44 => exact pr44_14_5ok
  | 45 => exact pr45_14_5ok
  | 46 => exact pr46_14_5ok
  | 47 => exact pr47_14_5ok
  | 48 => exact pr48_14_5ok
  | 49 => exact pr49_14_5ok
  | 50 => exact pr50_14_5ok
  | 51 => exact pr51_14_5ok
  | 52 => exact pr52_14_5ok
  | 53 => exact pr53_14_5ok
  | 54 => exact pr54_14_5ok
  | 55 => exact pr55_14_5ok
  | 56 => exact pr56_14_5ok
  | 57 => exact pr57_14_5ok
  | 58 => exact pr58_14_5ok
  | 59 => exact pr59_14_5ok
  | 60 => exact pr60_14_5ok
  | _ + 61 => omega

end
end Koala7049
