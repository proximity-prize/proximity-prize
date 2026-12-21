import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr7_12_5 : Nat → Ticket 7 12 5
  | 0 => entry 578 c450_128_63 c443_116_58
  | 1 => entry 4024 c450_128_63 c443_116_58
  | 2 => entry 7010 c450_128_63 c443_116_58
  | _ => entry 7751 c356_128_63 c349_116_58
private def pr7_12_5i : List AQInterval := [⟨0, 356, 4, 885841, 1477291, 252721614839, 249091993544, 0⟩, ⟨1, 361, 4, 1477292, 2156873, 75867850656, 26830078845, 0⟩, ⟨2, 375, 4, 2156874, 3149096, 0, 0, 0⟩, ⟨3, 258, 0, 3149097, 8400000, 1496912400000, 1496403449784, 0⟩]
private theorem pr7_12_5ok : Graded 7 12 5 :=
  ⟨4, pr7_12_5, pr7_12_5i, by decide +kernel⟩

private def pr8_12_5 : Nat → Ticket 8 12 5
  | 0 => entry 578 c450_128_63 c442_116_58
  | 1 => entry 4024 c450_128_63 c442_116_58
  | 2 => entry 7010 c450_128_63 c442_116_58
  | _ => entry 7751 c356_128_63 c348_116_58
private def pr8_12_5i : List AQInterval := [⟨0, 359, 4, 1016912, 1627757, 210583781717, 206981973612, 0⟩, ⟨1, 364, 4, 1627758, 2290055, 33769967552, 30376758372, 0⟩, ⟨2, 378, 4, 2290056, 3244500, 0, 0, 0⟩, ⟨3, 277, 1, 3244501, 8400000, 1054225628135, 1053210521007, 0⟩]
private theorem pr8_12_5ok : Graded 8 12 5 :=
  ⟨4, pr8_12_5, pr8_12_5i, by decide +kernel⟩

private def pr9_12_5 : Nat → Ticket 9 12 5
  | 0 => entry 573 c450_123_60 c441_111_55
  | 1 => entry 5270 c450_123_60 c441_111_55
  | 2 => entry 6956 c450_123_60 c441_111_55
  | 3 => entry 7440 c342_123_60 c333_111_55
  | _ => entry 7156 c450_123_60 c441_111_55
private def pr9_12_5i : List AQInterval := [⟨0, 362, 4, 1147983, 1828103, 40594555456, 37349161276, 0⟩, ⟨1, 367, 4, 1828104, 2525102, 0, 0, 0⟩, ⟨4, 368, 3, 2525103, 3955641, 323958584161, 321438781057, 0⟩, ⟨3, 251, 0, 3955642, 8400000, 0, 0, 0⟩]
private theorem pr9_12_5ok : Graded 9 12 5 :=
  ⟨5, pr9_12_5, pr9_12_5i, by decide +kernel⟩

private def pr10_12_5 : Nat → Ticket 10 12 5
  | 0 => entry 573 c450_123_60 c440_111_55
  | 1 => entry 5270 c450_123_60 c440_111_55
  | 2 => entry 8054 c380_123_60 c370_111_55
  | _ => entry 7440 c342_123_60 c332_111_55
private def pr10_12_5i : List AQInterval := [⟨0, 365, 4, 1279054, 1955941, 43019708608, 39736058308, 0⟩, ⟨1, 370, 4, 1955942, 2623069, 0, 0, 0⟩, ⟨2, 318, 3, 2623070, 4142994, 162817355061, 160848440085, 0⟩, ⟨3, 251, 0, 4142995, 8400000, 0, 0, 0⟩]
private theorem pr10_12_5ok : Graded 10 12 5 :=
  ⟨4, pr10_12_5, pr10_12_5i, by decide +kernel⟩

private def pr11_12_5 : Nat → Ticket 11 12 5
  | 0 => entry 573 c450_123_60 c439_111_55
  | 1 => entry 3993 c450_123_60 c439_111_55
  | 2 => entry 6548 c417_123_60 c406_111_55
  | 3 => entry 7440 c342_123_60 c331_111_55
  | _ => entry 7048 c417_123_60 c406_111_55
private def pr11_12_5i : List AQInterval := [⟨0, 368, 4, 1410125, 2082817, 4705324224, 1447178004, 0⟩, ⟨1, 375, 4, 2082818, 2668845, 0, 0, 0⟩, ⟨4, 347, 3, 2668846, 3997297, 271892230133, 269586661301, 0⟩, ⟨3, 252, 0, 3997298, 8400000, 1308790200000, 1308345211332, 0⟩]
private theorem pr11_12_5ok : Graded 11 12 5 :=
  ⟨5, pr11_12_5, pr11_12_5i, by decide +kernel⟩

private def pr12_12_5 : Nat → Ticket 12 12 5
  | 0 => entry 578 c450_128_63 c438_116_58
  | 1 => entry 5311 c450_128_63 c438_116_58
  | 2 => entry 6815 c434_128_63 c422_116_58
  | 3 => entry 7751 c356_128_63 c344_116_58
  | _ => entry 7015 c434_128_63 c422_116_58
private def pr12_12_5i : List AQInterval := [⟨0, 371, 4, 1541196, 2184400, 42142899280, 38652343935, 0⟩, ⟨1, 375, 4, 2184401, 2855192, 0, 0, 0⟩, ⟨4, 361, 3, 2855193, 4136825, 344563295371, 341965543425, 0⟩, ⟨3, 263, 0, 4136826, 8400000, 1488541700000, 1488035595822, 0⟩]
private theorem pr12_12_5ok : Graded 12 12 5 :=
  ⟨5, pr12_12_5, pr12_12_5i, by decide +kernel⟩

private def pr13_12_5 : Nat → Ticket 13 12 5
  | 0 => entry 573 c450_123_60 c437_111_55
  | 1 => entry 3993 c450_123_60 c437_111_55
  | 2 => entry 6548 c417_123_60 c404_111_55
  | 3 => entry 9820 c342_123_60 c329_111_55
  | _ => entry 6748 c417_123_60 c404_111_55
private def pr13_12_5i : List AQInterval := [⟨0, 374, 4, 1672267, 2312360, 0, 0, 0⟩, ⟨1, 380, 4, 2312361, 2801426, 0, 0, 0⟩, ⟨4, 348, 3, 2801427, 4065781, 199427688673, 197193531265, 0⟩, ⟨3, 246, 0, 4065782, 8400000, 1263909900000, 1263480170634, 0⟩]
private theorem pr13_12_5ok : Graded 13 12 5 :=
  ⟨5, pr13_12_5, pr13_12_5i, by decide +kernel⟩

private def pr14_12_5 : Nat → Ticket 14 12 5
  | 0 => entry 578 c450_128_63 c436_116_58
  | 1 => entry 5163 c434_128_63 c420_116_58
  | 2 => entry 6607 c416_128_63 c402_116_58
  | 3 => entry 7751 c356_128_63 c342_116_58
  | _ => entry 6807 c416_128_63 c402_116_58
private def pr14_12_5i : List AQInterval := [⟨0, 377, 4, 1803338, 2442104, 3642815492, 138353552, 0⟩, ⟨1, 369, 4, 2442105, 2980799, 0, 0, 0⟩, ⟨4, 350, 3, 2980800, 4202666, 270825172853, 268394300047, 0⟩, ⟨3, 283, 1, 4202667, 8400000, 979098474087, 978105675838, 0⟩]
private theorem pr14_12_5ok : Graded 14 12 5 :=
  ⟨5, pr14_12_5, pr14_12_5i, by decide +kernel⟩

private def pr15_12_5 : Nat → Ticket 15 12 5
  | 0 => entry 578 c450_128_63 c435_116_58
  | 1 => entry 4024 c450_128_63 c435_116_58
  | 2 => entry 6461 c404_128_63 c389_116_58
  | 3 => entry 10231 c356_128_63 c341_116_58
  | _ => entry 6961 c404_128_63 c389_116_58
private def pr15_12_5i : List AQInterval := [⟨0, 380, 4, 1934409, 2561217, 0, 0, 0⟩, ⟨1, 385, 4, 2561218, 3050599, 0, 0, 0⟩, ⟨4, 343, 3, 3050600, 4251988, 250887861837, 248534865963, 0⟩, ⟨3, 280, 1, 4251989, 8400000, 958801536263, 957825367601, 0⟩]
private theorem pr15_12_5ok : Graded 15 12 5 :=
  ⟨5, pr15_12_5, pr15_12_5i, by decide +kernel⟩

private def pr16_12_5 : Nat → Ticket 16 12 5
  | 0 => entry 578 c450_128_63 c434_116_58
  | 1 => entry 5163 c434_128_63 c418_116_58
  | 2 => entry 6355 c396_128_63 c380_116_58
  | 3 => entry 10231 c356_128_63 c340_116_58
  | 4 => entry 17825 c356_128_63 c340_116_58
  | _ => entry 6855 c396_128_63 c380_116_58
private def pr16_12_5i : List AQInterval := [⟨0, 383, 4, 2065480, 2671944, 0, 0, 0⟩, ⟨1, 374, 4, 2671945, 3106567, 0, 0, 0⟩, ⟨5, 338, 3, 3106568, 4251607, 236917175513, 234619806818, 0⟩, ⟨4, 304, 2, 4251608, 7854947, 484580118457, 483111757805, 0⟩, ⟨4, 262, 0, 7854948, 8400000, 0, 0, 0⟩]
private theorem pr16_12_5ok : Graded 16 12 5 :=
  ⟨6, pr16_12_5, pr16_12_5i, by decide +kernel⟩

private def pr17_12_5 : Nat → Ticket 17 12 5
  | 0 => entry 573 c450_123_60 c433_111_55
  | 1 => entry 3993 c450_123_60 c433_111_55
  | 2 => entry 4810 c400_123_60 c383_111_55
  | 3 => entry 6801 c437_123_60 c420_111_55
  | 4 => entry 9820 c342_123_60 c325_111_55
  | _ => entry 6310 c400_123_60 c383_111_55
private def pr17_12_5i : List AQInterval := [⟨0, 386, 4, 2196551, 2681261, 0, 0, 0⟩, ⟨1, 387, 4, 2681262, 2899668, 0, 0, 0⟩, ⟨5, 336, 3, 2899669, 3594735, 245064759164, 242871408284, 0⟩, ⟨3, 378, 3, 3594736, 5101540, 49177948129, 46882580929, 0⟩, ⟨4, 251, 0, 5101541, 8400000, 0, 0, 0⟩]
private theorem pr17_12_5ok : Graded 17 12 5 :=
  ⟨6, pr17_12_5, pr17_12_5i, by decide +kernel⟩

private def pr18_12_5 : Nat → Ticket 18 12 5
  | 0 => entry 492 c380_112_54 c362_100_49
  | 1 => entry 4695 c398_112_54 c380_100_49
  | 2 => entry 6592 c431_112_54 c413_100_49
  | _ => entry 8931 c311_112_54 c293_100_49
private def pr18_12_5i : List AQInterval := [⟨1, 331, 3, 2327622, 2874516, 184026212310, 182135778310, 0⟩, ⟨1, 336, 3, 2874517, 3665234, 16988338831, 15255787231, 0⟩, ⟨2, 375, 3, 3665235, 4855436, 0, 0, 0⟩, ⟨3, 224, 0, 4855437, 8400000, 898155900000, 897850526994, 0⟩]
private theorem pr18_12_5ok : Graded 18 12 5 :=
  ⟨4, pr18_12_5, pr18_12_5i, by decide +kernel⟩

private def pr19_12_5 : Nat → Ticket 19 12 5
  | 0 => entry 492 c380_112_54 c361_100_49
  | 1 => entry 4695 c398_112_54 c379_100_49
  | 2 => entry 6592 c431_112_54 c412_100_49
  | _ => entry 8931 c311_112_54 c292_100_49
private def pr19_12_5i : List AQInterval := [⟨0, 327, 3, 2458693, 3058006, 150031181236, 148207377444, 0⟩, ⟨1, 340, 3, 3058007, 3893551, 0, 0, 0⟩, ⟨2, 379, 3, 3893552, 5015925, 0, 0, 0⟩, ⟨3, 224, 0, 5015926, 8400000, 892045900000, 891742604394, 0⟩]
private theorem pr19_12_5ok : Graded 19 12 5 :=
  ⟨4, pr19_12_5, pr19_12_5i, by decide +kernel⟩

private def pr20_12_5 : Nat → Ticket 20 12 5
  | 0 => entry 510 c398_112_54 c378_100_49
  | 1 => entry 4994 c431_112_54 c411_100_49
  | 2 => entry 6766 c311_112_54 c291_100_49
  | _ => entry 8931 c311_112_54 c291_100_49
private def pr20_12_5i : List AQInterval := [⟨0, 342, 3, 2589764, 3199483, 143371163820, 141455809010, 0⟩, ⟨1, 366, 3, 3199484, 4047993, 34742325985, 32793724785, 0⟩, ⟨3, 268, 2, 4047994, 5894892, 217000264761, 216059378341, 0⟩, ⟨3, 228, 0, 5894893, 8400000, 0, 0, 0⟩]
private theorem pr20_12_5ok : Graded 20 12 5 :=
  ⟨4, pr20_12_5, pr20_12_5i, by decide +kernel⟩

private def pr21_12_5 : Nat → Ticket 21 12 5
  | 0 => entry 510 c398_112_54 c377_100_49
  | 1 => entry 4994 c431_112_54 c410_100_49
  | 2 => entry 6766 c311_112_54 c290_100_49
  | _ => entry 8931 c311_112_54 c290_100_49
private def pr21_12_5i : List AQInterval := [⟨0, 344, 3, 2720835, 3331233, 117253273500, 115354533096, 0⟩, ⟨1, 368, 3, 3331234, 4137077, 8739585720, 6807603720, 0⟩, ⟨3, 269, 2, 4137078, 6013118, 195232221043, 194303755078, 0⟩, ⟨3, 228, 0, 6013119, 8400000, 0, 0, 0⟩]
private theorem pr21_12_5ok : Graded 21 12 5 :=
  ⟨4, pr21_12_5, pr21_12_5i, by decide +kernel⟩

private def pr22_12_5 : Nat → Ticket 22 12 5
  | 0 => entry 510 c398_112_54 c376_100_49
  | 1 => entry 4994 c431_112_54 c409_100_49
  | 2 => entry 6766 c311_112_54 c289_100_49
  | _ => entry 8931 c311_112_54 c289_100_49
private def pr22_12_5i : List AQInterval := [⟨0, 345, 3, 2851906, 3454470, 60228222031, 58387645631, 0⟩, ⟨1, 370, 3, 3454471, 4221188, 0, 0, 0⟩, ⟨3, 270, 2, 4221189, 6101908, 198515164761, 197580563275, 0⟩, ⟨3, 228, 0, 6101909, 8400000, 0, 0, 0⟩]
private theorem pr22_12_5ok : Graded 22 12 5 :=
  ⟨4, pr22_12_5, pr22_12_5i, by decide +kernel⟩

private def pr23_12_5 : Nat → Ticket 23 12 5
  | 0 => entry 510 c398_112_54 c375_100_49
  | 1 => entry 4994 c431_112_54 c408_100_49
  | 2 => entry 6926 c321_112_54 c298_100_49
  | _ => entry 8931 c311_112_54 c288_100_49
private def pr23_12_5i : List AQInterval := [⟨0, 348, 3, 2982977, 3621470, 65066842889, 63201337689, 0⟩, ⟨1, 373, 3, 3621471, 4355060, 0, 0, 0⟩, ⟨3, 271, 2, 4355061, 6341432, 176772971043, 175850781223, 0⟩, ⟨3, 228, 0, 6341433, 8400000, 0, 0, 0⟩]
private theorem pr23_12_5ok : Graded 23 12 5 :=
  ⟨4, pr23_12_5, pr23_12_5i, by decide +kernel⟩

private def pr24_12_5 : Nat → Ticket 24 12 5
  | 0 => entry 510 c398_112_54 c374_100_49
  | 1 => entry 4994 c431_112_54 c407_100_49
  | 2 => entry 6926 c321_112_54 c297_100_49
  | _ => entry 8931 c311_112_54 c287_100_49
private def pr24_12_5i : List AQInterval := [⟨0, 350, 3, 3114048, 3733033, 38998302596, 37149416596, 0⟩, ⟨1, 375, 3, 3733034, 4426213, 0, 0, 0⟩, ⟨3, 272, 2, 4426214, 6397832, 180001864761, 179073557797, 0⟩, ⟨3, 228, 0, 6397833, 8400000, 0, 0, 0⟩]
private theorem pr24_12_5ok : Graded 24 12 5 :=
  ⟨4, pr24_12_5, pr24_12_5i, by decide +kernel⟩

private def pr25_12_5 : Nat → Ticket 25 12 5
  | 0 => entry 594 c450_144_69 c425_132_64
  | 1 => entry 5851 c391_123_60 c366_111_55
  | 2 => entry 6763 c450_144_69 c425_132_64
  | _ => entry 10144 c450_144_69 c425_132_64
private def pr25_12_5i : List AQInterval := [⟨0, 409, 4, 3245119, 3697983, 0, 0, 0⟩, ⟨1, 344, 3, 3697984, 4561649, 40090826229, 38060701461, 0⟩, ⟨3, 404, 3, 4561650, 6116957, 373211166264, 369821368015, 0⟩, ⟨3, 364, 1, 6116958, 8400000, 1614248878304, 1612604048115, 0⟩]
private theorem pr25_12_5ok : Graded 25 12 5 :=
  ⟨4, pr25_12_5, pr25_12_5i, by decide +kernel⟩

private def pr26_12_5 : Nat → Ticket 26 12 5
  | 0 => entry 510 c398_112_54 c372_100_49
  | 1 => entry 4695 c398_112_54 c372_100_49
  | 2 => entry 6592 c431_112_54 c405_100_49
  | 3 => entry 8931 c311_112_54 c285_100_49
  | _ => entry 11788 c311_112_54 c285_100_49
private def pr26_12_5i : List AQInterval := [⟨0, 354, 3, 3376190, 3920134, 0, 0, 0⟩, ⟨1, 354, 3, 3920135, 4402366, 0, 0, 0⟩, ⟨2, 386, 3, 4402367, 5045149, 0, 0, 0⟩, ⟨3, 280, 2, 5045150, 7648816, 0, 0, 0⟩, ⟨4, 228, 0, 7648817, 8400000, 0, 0, 0⟩]
private theorem pr26_12_5ok : Graded 26 12 5 :=
  ⟨5, pr26_12_5, pr26_12_5i, by decide +kernel⟩

private def pr27_12_5 : Nat → Ticket 27 12 5
  | 0 => entry 514 c391_123_60 c364_111_55
  | 1 => entry 4059 c412_123_60 c385_111_55
  | 2 => entry 6763 c450_144_69 c423_132_64
  | _ => entry 2014 c391_123_60 c364_111_55
private def pr27_12_5i : List AQInterval := [⟨3, 350, 3, 3507261, 3982297, 168544002984, 166331781322, 0⟩, ⟨1, 366, 3, 3982298, 4687960, 19445888692, 17272941076, 0⟩, ⟨2, 407, 3, 4687961, 6179308, 216562610817, 213301620157, 0⟩, ⟨2, 400, 2, 6179309, 8400000, 820217740981, 817734409830, 0⟩]
private theorem pr27_12_5ok : Graded 27 12 5 :=
  ⟨4, pr27_12_5, pr27_12_5i, by decide +kernel⟩

private def pr28_12_5 : Nat → Ticket 28 12 5
  | 0 => entry 514 c391_123_60 c363_111_55
  | 1 => entry 4059 c412_123_60 c384_111_55
  | 2 => entry 6763 c450_144_69 c422_132_64
  | _ => entry 10144 c450_144_69 c422_132_64
private def pr28_12_5i : List AQInterval := [⟨0, 353, 3, 3638332, 4147212, 101296437292, 99134491106, 0⟩, ⟨1, 369, 3, 4147213, 4840362, 0, 0, 0⟩, ⟨2, 409, 3, 4840363, 6376169, 112593974205, 109418979915, 0⟩, ⟨3, 403, 2, 6376170, 8400000, 795718980584, 793235671805, 0⟩]
private theorem pr28_12_5ok : Graded 28 12 5 :=
  ⟨4, pr28_12_5, pr28_12_5i, by decide +kernel⟩

private def pr29_12_5 : Nat → Ticket 29 12 5
  | 0 => entry 523 c400_123_60 c371_111_55
  | 1 => entry 4961 c417_123_60 c388_111_55
  | 2 => entry 7440 c342_123_60 c313_111_55
  | _ => entry 9820 c342_123_60 c313_111_55
private def pr29_12_5i : List AQInterval := [⟨1, 366, 3, 3769403, 4356294, 131980233384, 129684882963, 0⟩, ⟨1, 375, 3, 4356295, 5091178, 0, 0, 0⟩, ⟨3, 302, 2, 5091179, 7301225, 261967165632, 260732036276, 0⟩, ⟨3, 251, 0, 7301226, 8400000, 0, 0, 0⟩]
private theorem pr29_12_5ok : Graded 29 12 5 :=
  ⟨4, pr29_12_5, pr29_12_5i, by decide +kernel⟩

private def pr30_12_5 : Nat → Ticket 30 12 5
  | 0 => entry 523 c400_123_60 c370_111_55
  | 1 => entry 3993 c450_123_60 c420_111_55
  | 2 => entry 7440 c342_123_60 c312_111_55
  | _ => entry 9820 c342_123_60 c312_111_55
private def pr30_12_5i : List AQInterval := [⟨0, 365, 3, 3900474, 4489911, 55755716389, 53552602528, 0⟩, ⟨1, 403, 3, 4489912, 5167348, 36318525600, 33849730656, 0⟩, ⟨3, 303, 2, 5167349, 7374685, 266056158085, 264813608416, 0⟩, ⟨3, 251, 0, 7374686, 8400000, 0, 0, 0⟩]
private theorem pr30_12_5ok : Graded 30 12 5 :=
  ⟨4, pr30_12_5, pr30_12_5i, by decide +kernel⟩

private def pr31_12_5 : Nat → Ticket 31 12 5
  | 0 => entry 532 c404_128_63 c373_116_58
  | 1 => entry 5006 c416_128_63 c385_116_58
  | 2 => entry 5872 c356_128_63 c325_116_58
  | _ => entry 10231 c356_128_63 c325_116_58
private def pr31_12_5i : List AQInterval := [⟨1, 370, 3, 4031545, 4582048, 163853072072, 161378046526, 0⟩, ⟨1, 378, 3, 4582049, 5337308, 0, 0, 0⟩, ⟨3, 316, 2, 5337309, 7118494, 334725318457, 333307908437, 0⟩, ⟨3, 261, 0, 7118495, 8400000, 1341224900000, 1340768883534, 0⟩]
private theorem pr31_12_5ok : Graded 31 12 5 :=
  ⟨4, pr31_12_5, pr31_12_5i, by decide +kernel⟩

private def pr32_12_5 : Nat → Ticket 32 12 5
  | 0 => entry 532 c404_128_63 c372_116_58
  | 1 => entry 4024 c450_128_63 c418_116_58
  | 2 => entry 5872 c356_128_63 c324_116_58
  | _ => entry 10231 c356_128_63 c324_116_58
private def pr32_12_5i : List AQInterval := [⟨0, 373, 3, 4162616, 4737158, 90613012009, 88194796961, 0⟩, ⟨1, 407, 3, 4737159, 5455882, 22852830625, 20232828127, 0⟩, ⟨3, 317, 2, 5455883, 7349853, 305237526605, 303836652689, 0⟩, ⟨3, 263, 0, 7349854, 8400000, 1341142650000, 1340686661499, 0⟩]
private theorem pr32_12_5ok : Graded 32 12 5 :=
  ⟨4, pr32_12_5, pr32_12_5i, by decide +kernel⟩

private def pr33_12_5 : Nat → Ticket 33 12 5
  | 0 => entry 535 c412_123_60 c379_111_55
  | 1 => entry 4423 c439_144_69 c406_132_64
  | 2 => entry 6763 c450_144_69 c417_132_64
  | _ => entry 10144 c450_144_69 c417_132_64
private def pr33_12_5i : List AQInterval := [⟨0, 380, 3, 4293687, 4826846, 17490560520, 15215868244, 0⟩, ⟨1, 400, 3, 4826847, 5684784, 184426473261, 181266251681, 0⟩, ⟨2, 424, 3, 5684785, 7138480, 0, 0, 0⟩, ⟨3, 411, 2, 7138481, 8400000, 669157380584, 666717102749, 0⟩]
private theorem pr33_12_5ok : Graded 33 12 5 :=
  ⟨4, pr33_12_5, pr33_12_5i, by decide +kernel⟩

private def pr34_12_5 : Nat → Ticket 34 12 5
  | 0 => entry 540 c417_123_60 c383_111_55
  | 1 => entry 3993 c450_123_60 c416_111_55
  | 2 => entry 5637 c342_123_60 c308_111_55
  | _ => entry 7440 c342_123_60 c308_111_55
private def pr34_12_5i : List AQInterval := [⟨0, 386, 3, 4424758, 4928153, 0, 0, 0⟩, ⟨1, 410, 3, 4928154, 5392791, 0, 0, 0⟩, ⟨3, 306, 2, 5392792, 7049981, 215878965632, 214659506264, 0⟩, ⟨3, 289, 1, 7049982, 8400000, 599474865911, 598684507096, 0⟩]
private theorem pr34_12_5ok : Graded 34 12 5 :=
  ⟨4, pr34_12_5, pr34_12_5i, by decide +kernel⟩

private def pr35_12_5 : Nat → Ticket 35 12 5
  | 0 => entry 540 c417_123_60 c382_111_55
  | 1 => entry 3993 c450_123_60 c415_111_55
  | 2 => entry 5637 c342_123_60 c307_111_55
  | _ => entry 7440 c342_123_60 c307_111_55
private def pr35_12_5i : List AQInterval := [⟨0, 388, 3, 4555829, 5001044, 0, 0, 0⟩, ⟨1, 411, 3, 5001045, 5392452, 0, 0, 0⟩, ⟨3, 306, 2, 5392453, 6879662, 215432465632, 214213158074, 0⟩, ⟨3, 327, 2, 6879663, 8400000, 0, 0, 0⟩]
private theorem pr35_12_5ok : Graded 35 12 5 :=
  ⟨4, pr35_12_5, pr35_12_5i, by decide +kernel⟩

private def pr36_12_5 : Nat → Ticket 36 12 5
  | 0 => entry 544 c416_128_63 c380_116_58
  | 1 => entry 5163 c434_128_63 c398_116_58
  | 2 => entry 5872 c356_128_63 c320_116_58
  | _ => entry 10231 c356_128_63 c320_116_58
private def pr36_12_5i : List AQInterval := [⟨0, 390, 3, 4686900, 5241400, 0, 0, 0⟩, ⟨1, 402, 3, 5241401, 5809288, 0, 0, 0⟩, ⟨3, 322, 2, 5809289, 7800937, 260065818457, 258673792667, 0⟩, ⟨3, 259, 0, 7800938, 8400000, 1292213300000, 1291773947478, 0⟩]
private theorem pr36_12_5ok : Graded 36 12 5 :=
  ⟨4, pr36_12_5, pr36_12_5i, by decide +kernel⟩

private def pr37_12_5 : Nat → Ticket 37 12 5
  | 0 => entry 562 c427_135_66 c390_123_61
  | 1 => entry 4081 c450_135_66 c413_123_61
  | _ => entry 6197 c375_135_66 c338_123_61
private def pr37_12_5i : List AQInterval := [⟨0, 400, 3, 4817971, 5435854, 78620469976, 75813197858, 0⟩, ⟨1, 419, 3, 5435855, 6159261, 0, 0, 0⟩, ⟨2, 341, 2, 6159262, 8400000, 230037285684, 228469483889, 0⟩]
private theorem pr37_12_5ok : Graded 37 12 5 :=
  ⟨3, pr37_12_5, pr37_12_5i, by decide +kernel⟩

private def pr38_12_5 : Nat → Ticket 38 12 5
  | 0 => entry 571 c427_144_69 c389_132_64
  | 1 => entry 4017 c345_112_54 c307_100_49
  | 2 => entry 6325 c345_112_54 c307_100_49
  | _ => entry 1071 c427_144_69 c389_132_64
private def pr38_12_5i : List AQInterval := [⟨3, 401, 3, 4949042, 5556801, 185796512306, 182627071865, 0⟩, ⟨2, 310, 2, 5556802, 6633140, 122692257575, 121657844210, 0⟩, ⟨2, 323, 2, 6633141, 8400000, 0, 0, 0⟩]
private theorem pr38_12_5ok : Graded 38 12 5 :=
  ⟨4, pr38_12_5, pr38_12_5i, by decide +kernel⟩

private def pr39_12_5 : Nat → Ticket 39 12 5
  | 0 => entry 569 c425_144_69 c386_132_64
  | 1 => entry 5415 c445_144_69 c406_132_64
  | _ => entry 5006 c400_144_69 c361_132_64
private def pr39_12_5i : List AQInterval := [⟨0, 404, 3, 5080113, 5765856, 143205113531, 140051132941, 0⟩, ⟨1, 419, 3, 5765857, 6678807, 0, 0, 0⟩, ⟨2, 367, 2, 6678808, 8400000, 468702809730, 466673574249, 0⟩]
private theorem pr39_12_5ok : Graded 39 12 5 :=
  ⟨3, pr39_12_5, pr39_12_5i, by decide +kernel⟩

private def pr40_12_5 : Nat → Ticket 40 12 5
  | 0 => entry 594 c450_144_69 c410_132_64
  | 1 => entry 4139 c450_144_69 c410_132_64
  | _ => entry 6284 c395_123_60 c355_111_55
private def pr40_12_5i : List AQInterval := [⟨1, 421, 3, 5211184, 5792517, 222550238094, 219149206704, 0⟩, ⟨1, 424, 3, 5792518, 6557124, 0, 0, 0⟩, ⟨2, 361, 2, 6557125, 8400000, 226846093611, 225365609732, 0⟩]
private theorem pr40_12_5ok : Graded 40 12 5 :=
  ⟨3, pr40_12_5, pr40_12_5i, by decide +kernel⟩

private def pr41_12_5 : Nat → Ticket 41 12 5
  | 0 => entry 594 c450_144_69 c409_132_64
  | 1 => entry 4139 c450_144_69 c409_132_64
  | _ => entry 4761 c395_123_60 c354_111_55
private def pr41_12_5i : List AQInterval := [⟨1, 425, 3, 5342255, 6013435, 238791026056, 235334904415, 0⟩, ⟨1, 429, 3, 6013436, 6796543, 0, 0, 0⟩, ⟨2, 365, 2, 6796544, 8400000, 212962278176, 211474182224, 0⟩]
private theorem pr41_12_5ok : Graded 41 12 5 :=
  ⟨3, pr41_12_5, pr41_12_5i, by decide +kernel⟩

private def pr42_12_5 : Nat → Ticket 42 12 5
  | 0 => entry 594 c450_144_69 c408_132_64
  | 1 => entry 4139 c450_144_69 c408_132_64
  | _ => entry 4761 c395_123_60 c353_111_55
private def pr42_12_5i : List AQInterval := [⟨0, 430, 3, 5473326, 6165559, 151570791521, 148156680501, 0⟩, ⟨1, 431, 3, 6165560, 6871066, 0, 0, 0⟩, ⟨2, 366, 2, 6871067, 8400000, 217180520475, 215684838018, 0⟩]
private theorem pr42_12_5ok : Graded 42 12 5 :=
  ⟨3, pr42_12_5, pr42_12_5i, by decide +kernel⟩

private def pr43_12_5 : Nat → Ticket 43 12 5
  | 0 => entry 594 c450_144_69 c407_132_64
  | 1 => entry 4139 c450_144_69 c407_132_64
  | _ => entry 3607 c395_123_60 c352_111_55
private def pr43_12_5i : List AQInterval := [⟨0, 430, 3, 5604397, 6303564, 41250134921, 37948159556, 0⟩, ⟨1, 434, 3, 6303565, 6988983, 0, 0, 0⟩, ⟨2, 368, 2, 6988984, 8400000, 163640485888, 162175321236, 0⟩]
private theorem pr43_12_5ok : Graded 43 12 5 :=
  ⟨3, pr43_12_5, pr43_12_5i, by decide +kernel⟩

private def pr44_12_5 : Nat → Ticket 44 12 5
  | 0 => entry 594 c450_144_69 c406_132_64
  | 1 => entry 4139 c450_144_69 c406_132_64
  | _ => entry 4761 c395_123_60 c351_111_55
private def pr44_12_5i : List AQInterval := [⟨0, 434, 3, 5735468, 6461271, 58379222540, 55021581644, 0⟩, ⟨1, 436, 3, 6461272, 7050371, 0, 0, 0⟩, ⟨2, 369, 2, 7050372, 8400000, 198829362787, 197333777009, 0⟩]
private theorem pr44_12_5ok : Graded 44 12 5 :=
  ⟨3, pr44_12_5, pr44_12_5i, by decide +kernel⟩

private def pr45_12_5 : Nat → Ticket 45 12 5
  | 0 => entry 594 c450_144_69 c405_132_64
  | 1 => entry 5463 c450_144_69 c405_132_64
  | _ => entry 3607 c395_123_60 c350_111_55
private def pr45_12_5i : List AQInterval := [⟨0, 435, 3, 5866539, 6553409, 0, 0, 0⟩, ⟨1, 436, 3, 6553410, 7176038, 0, 0, 0⟩, ⟨2, 371, 2, 7176039, 8400000, 176325762787, 174837828233, 0⟩]
private theorem pr45_12_5ok : Graded 45 12 5 :=
  ⟨3, pr45_12_5, pr45_12_5i, by decide +kernel⟩

private def pr46_12_5 : Nat → Ticket 46 12 5
  | 0 => entry 433 c321_112_54 c275_100_49
  | _ => entry 5772 c364_112_54 c318_100_49
private def pr46_12_5i : List AQInterval := [⟨0, 309, 2, 5997610, 6964755, 18939818720, 17989536060, 0⟩, ⟨1, 340, 2, 6964756, 8400000, 0, 0, 0⟩]
private theorem pr46_12_5ok : Graded 46 12 5 :=
  ⟨2, pr46_12_5, pr46_12_5i, by decide +kernel⟩

private def pr47_12_5 : Nat → Ticket 47 12 5
  | 0 => entry 465 c342_123_60 c295_111_55
  | _ => entry 5637 c342_123_60 c295_111_55
private def pr47_12_5i : List AQInterval := [⟨1, 322, 2, 6128681, 6992151, 149768705826, 148523938932, 0⟩, ⟨1, 324, 2, 6992152, 8400000, 0, 0, 0⟩]
private theorem pr47_12_5ok : Graded 47 12 5 :=
  ⟨2, pr47_12_5, pr47_12_5i, by decide +kernel⟩

private def pr48_12_5 : Nat → Ticket 48 12 5
  | 0 => entry 457 c345_112_54 c297_100_49
  | 1 => entry 4529 c395_123_60 c347_111_55
  | _ => entry 1957 c345_112_54 c297_100_49
private def pr48_12_5i : List AQInterval := [⟨2, 327, 2, 6259752, 7031196, 74218750384, 73155121584, 0⟩, ⟨1, 364, 2, 7031197, 8400000, 115425582366, 114013947518, 0⟩]
private theorem pr48_12_5ok : Graded 48 12 5 :=
  ⟨3, pr48_12_5, pr48_12_5i, by decide +kernel⟩

private def pr49_12_5 : Nat → Ticket 49 12 5
  | 0 => entry 449 c337_112_54 c288_100_49
  | _ => entry 5559 c346_112_54 c297_100_49
private def pr49_12_5i : List AQInterval := [⟨1, 324, 2, 6390823, 7334581, 65342819177, 64297224606, 0⟩, ⟨1, 332, 2, 7334582, 8400000, 0, 0, 0⟩]
private theorem pr49_12_5ok : Graded 49 12 5 :=
  ⟨2, pr49_12_5, pr49_12_5i, by decide +kernel⟩

private def pr50_12_5 : Nat → Ticket 50 12 5
  | 0 => entry 3552 c356_112_54 c306_100_49
  | _ => entry 2601 c391_123_60 c341_111_55
private def pr50_12_5i : List AQInterval := [⟨0, 330, 2, 6521894, 7272652, 36411955459, 35365236695, 0⟩, ⟨1, 368, 2, 7272653, 8400000, 101473617120, 100054543582, 0⟩]
private theorem pr50_12_5ok : Graded 50 12 5 :=
  ⟨2, pr50_12_5, pr50_12_5i, by decide +kernel⟩

private def pr51_12_5 : Nat → Ticket 51 12 5
  | 0 => entry 2695 c375_135_66 c324_123_61
  | _ => entry 12851 c375_135_66 c324_123_61
private def pr51_12_5i : List AQInterval := [⟨0, 344, 2, 6652965, 7332536, 236990908385, 235398930448, 0⟩, ⟨1, 333, 2, 7332537, 7505970, 66369314970, 64960459843, 0⟩, ⟨0, 359, 2, 7505971, 8400000, 0, 0, 0⟩]
private theorem pr51_12_5ok : Graded 51 12 5 :=
  ⟨2, pr51_12_5, pr51_12_5i, by decide +kernel⟩

private def pr52_12_5 : Nat → Ticket 52 12 5
  | _ => entry 2695 c375_135_66 c323_123_61
private def pr52_12_5i : List AQInterval := [⟨0, 347, 2, 6784036, 7751841, 177975367465, 176410709735, 0⟩, ⟨0, 362, 2, 7751842, 8400000, 0, 0, 0⟩]
private theorem pr52_12_5ok : Graded 52 12 5 :=
  ⟨1, pr52_12_5, pr52_12_5i, by decide +kernel⟩

private def pr53_12_5 : Nat → Ticket 53 12 5
  | 0 => entry 510 c375_135_66 c322_123_61
  | _ => entry 3557 c375_135_66 c322_123_61
private def pr53_12_5i : List AQInterval := [⟨1, 357, 2, 6915107, 8096716, 260613009991, 258934383700, 0⟩, ⟨1, 366, 2, 8096717, 8400000, 0, 0, 0⟩]
private theorem pr53_12_5ok : Graded 53 12 5 :=
  ⟨2, pr53_12_5, pr53_12_5i, by decide +kernel⟩

private def pr54_12_5 : Nat → Ticket 54 12 5
  | 0 => entry 457 c345_112_54 c291_100_49
  | _ => entry 1666 c395_123_60 c341_111_55
private def pr54_12_5i : List AQInterval := [⟨0, 337, 2, 7046178, 7695606, 0, 0, 0⟩, ⟨1, 377, 2, 7695607, 8400000, 107209912787, 105745477622, 0⟩]
private theorem pr54_12_5ok : Graded 54 12 5 :=
  ⟨2, pr54_12_5, pr54_12_5i, by decide +kernel⟩

private def pr55_12_5 : Nat → Ticket 55 12 5
  | _ => entry 484 c356_128_63 c301_116_58
private def pr55_12_5i : List AQInterval := [⟨0, 346, 2, 7177249, 8400000, 0, 0, 0⟩]
private theorem pr55_12_5ok : Graded 55 12 5 :=
  ⟨1, pr55_12_5, pr55_12_5i, by decide +kernel⟩

private def pr56_12_5 : Nat → Ticket 56 12 5
  | _ => entry 486 c363_123_60 c307_111_55
private def pr56_12_5i : List AQInterval := [⟨0, 353, 2, 7308320, 8400000, 0, 0, 0⟩]
private theorem pr56_12_5ok : Graded 56 12 5 :=
  ⟨1, pr56_12_5, pr56_12_5i, by decide +kernel⟩

private def pr57_12_5 : Nat → Ticket 57 12 5
  | _ => entry 498 c375_123_60 c318_111_55
private def pr57_12_5i : List AQInterval := [⟨0, 361, 2, 7439391, 8400000, 0, 0, 0⟩]
private theorem pr57_12_5ok : Graded 57 12 5 :=
  ⟨1, pr57_12_5, pr57_12_5i, by decide +kernel⟩

private def pr58_12_5 : Nat → Ticket 58 12 5
  | _ => entry 476 c353_123_60 c295_111_55
private def pr58_12_5i : List AQInterval := [⟨0, 347, 2, 7570462, 8400000, 0, 0, 0⟩]
private theorem pr58_12_5ok : Graded 58 12 5 :=
  ⟨1, pr58_12_5, pr58_12_5i, by decide +kernel⟩

private def pr59_12_5 : Nat → Ticket 59 12 5
  | _ => entry 514 c391_123_60 c332_111_55
private def pr59_12_5i : List AQInterval := [⟨0, 375, 2, 7701533, 8400000, 66202444020, 64776905773, 0⟩]
private theorem pr59_12_5ok : Graded 59 12 5 :=
  ⟨1, pr59_12_5, pr59_12_5i, by decide +kernel⟩

private def pr60_12_5 : Nat → Ticket 60 12 5
  | _ => entry 514 c391_123_60 c331_111_55
private def pr60_12_5i : List AQInterval := [⟨0, 374, 2, 7832604, 8400000, 0, 0, 0⟩]
private theorem pr60_12_5ok : Graded 60 12 5 :=
  ⟨1, pr60_12_5, pr60_12_5i, by decide +kernel⟩

theorem group_12_5 (d : Nat) (h1 : 7 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 12 5) : Graded d 12 5 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact pr7_12_5ok
  | 8 => exact pr8_12_5ok
  | 9 => exact pr9_12_5ok
  | 10 => exact pr10_12_5ok
  | 11 => exact pr11_12_5ok
  | 12 => exact pr12_12_5ok
  | 13 => exact pr13_12_5ok
  | 14 => exact pr14_12_5ok
  | 15 => exact pr15_12_5ok
  | 16 => exact pr16_12_5ok
  | 17 => exact pr17_12_5ok
  | 18 => exact pr18_12_5ok
  | 19 => exact pr19_12_5ok
  | 20 => exact pr20_12_5ok
  | 21 => exact pr21_12_5ok
  | 22 => exact pr22_12_5ok
  | 23 => exact pr23_12_5ok
  | 24 => exact pr24_12_5ok
  | 25 => exact pr25_12_5ok
  | 26 => exact pr26_12_5ok
  | 27 => exact pr27_12_5ok
  | 28 => exact pr28_12_5ok
  | 29 => exact pr29_12_5ok
  | 30 => exact pr30_12_5ok
  | 31 => exact pr31_12_5ok
  | 32 => exact pr32_12_5ok
  | 33 => exact pr33_12_5ok
  | 34 => exact pr34_12_5ok
  | 35 => exact pr35_12_5ok
  | 36 => exact pr36_12_5ok
  | 37 => exact pr37_12_5ok
  | 38 => exact pr38_12_5ok
  | 39 => exact pr39_12_5ok
  | 40 => exact pr40_12_5ok
  | 41 => exact pr41_12_5ok
  | 42 => exact pr42_12_5ok
  | 43 => exact pr43_12_5ok
  | 44 => exact pr44_12_5ok
  | 45 => exact pr45_12_5ok
  | 46 => exact pr46_12_5ok
  | 47 => exact pr47_12_5ok
  | 48 => exact pr48_12_5ok
  | 49 => exact pr49_12_5ok
  | 50 => exact pr50_12_5ok
  | 51 => exact pr51_12_5ok
  | 52 => exact pr52_12_5ok
  | 53 => exact pr53_12_5ok
  | 54 => exact pr54_12_5ok
  | 55 => exact pr55_12_5ok
  | 56 => exact pr56_12_5ok
  | 57 => exact pr57_12_5ok
  | 58 => exact pr58_12_5ok
  | 59 => exact pr59_12_5ok
  | 60 => exact pr60_12_5ok
  | _ + 61 => omega

end
end Koala7049
