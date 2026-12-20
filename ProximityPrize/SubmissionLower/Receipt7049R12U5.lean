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
private def pr7_12_5i : List AQInterval := [⟨0, 355, 4, 885904, 1477291, 224172345498, 216302032043, 0⟩, ⟨1, 360, 4, 1477292, 2156873, 28984045712, 24697896721, 0⟩, ⟨2, 374, 4, 2156874, 3149096, 0, 0, 0⟩, ⟨3, 258, 0, 3149097, 8400000, 1415021238879, 1414561476856, 0⟩]
private theorem pr7_12_5ok : Graded 7 12 5 :=
  ⟨4, pr7_12_5, pr7_12_5i, by decide +kernel⟩

private def pr8_12_5 : Nat → Ticket 8 12 5
  | 0 => entry 578 c450_128_63 c442_116_58
  | 1 => entry 4024 c450_128_63 c442_116_58
  | 2 => entry 7010 c450_128_63 c442_116_58
  | _ => entry 7751 c356_128_63 c348_116_58
private def pr8_12_5i : List AQInterval := [⟨0, 358, 4, 1016975, 1627757, 172602660394, 165429270458, 0⟩, ⟨1, 363, 4, 1627758, 2290055, 31327379578, 29179087741, 0⟩, ⟨2, 377, 4, 2290056, 3244500, 0, 0, 0⟩, ⟨3, 277, 1, 3244501, 8400000, 1011615145044, 1010315369038, 0⟩]
private theorem pr8_12_5ok : Graded 8 12 5 :=
  ⟨4, pr8_12_5, pr8_12_5i, by decide +kernel⟩

private def pr9_12_5 : Nat → Ticket 9 12 5
  | 0 => entry 573 c450_123_60 c441_111_55
  | 1 => entry 5270 c450_123_60 c441_111_55
  | 2 => entry 6956 c450_123_60 c441_111_55
  | _ => entry 7440 c342_123_60 c333_111_55
private def pr9_12_5i : List AQInterval := [⟨0, 361, 4, 1148046, 1828103, 39785237011, 35330284280, 0⟩, ⟨1, 366, 4, 1828104, 2525102, 0, 0, 0⟩, ⟨2, 368, 3, 2525103, 3955641, 317839639941, 312697560957, 0⟩, ⟨3, 251, 0, 3955642, 8400000, 0, 0, 0⟩]
private theorem pr9_12_5ok : Graded 9 12 5 :=
  ⟨4, pr9_12_5, pr9_12_5i, by decide +kernel⟩

private def pr10_12_5 : Nat → Ticket 10 12 5
  | 0 => entry 573 c450_123_60 c440_111_55
  | 1 => entry 5270 c450_123_60 c440_111_55
  | 2 => entry 8054 c380_123_60 c370_111_55
  | _ => entry 7440 c342_123_60 c332_111_55
private def pr10_12_5i : List AQInterval := [⟨0, 364, 4, 1279117, 1955941, 42173044223, 30642177631, 0⟩, ⟨1, 369, 4, 1955942, 2623069, 0, 0, 0⟩, ⟨2, 317, 3, 2623070, 4142994, 124109618101, 120293611108, 0⟩, ⟨3, 251, 0, 4142995, 8400000, 0, 0, 0⟩]
private theorem pr10_12_5ok : Graded 10 12 5 :=
  ⟨4, pr10_12_5, pr10_12_5i, by decide +kernel⟩

private def pr11_12_5 : Nat → Ticket 11 12 5
  | 0 => entry 573 c450_123_60 c439_111_55
  | 1 => entry 3993 c450_123_60 c439_111_55
  | 2 => entry 6548 c417_123_60 c406_111_55
  | _ => entry 7440 c342_123_60 c331_111_55
private def pr11_12_5i : List AQInterval := [⟨0, 367, 4, 1410188, 2082817, 3896861710, 0, 0⟩, ⟨1, 374, 4, 2082818, 2668845, 0, 0, 0⟩, ⟨2, 347, 3, 2668846, 3997297, 244614664308, 238389551321, 0⟩, ⟨3, 251, 0, 3997298, 8400000, 427011010908, 426836269377, 0⟩]
private theorem pr11_12_5ok : Graded 11 12 5 :=
  ⟨4, pr11_12_5, pr11_12_5i, by decide +kernel⟩

private def pr12_12_5 : Nat → Ticket 12 12 5
  | 0 => entry 578 c450_128_63 c438_116_58
  | 1 => entry 5311 c450_128_63 c438_116_58
  | 2 => entry 6815 c434_128_63 c422_116_58
  | _ => entry 7751 c356_128_63 c344_116_58
private def pr12_12_5i : List AQInterval := [⟨0, 370, 4, 1541259, 2184400, 40945043337, 35919295650, 0⟩, ⟨1, 374, 4, 2184401, 2855192, 0, 0, 0⟩, ⟨2, 361, 3, 2855193, 4136825, 329136734586, 322070687619, 0⟩, ⟨3, 262, 0, 4136826, 8400000, 1035774901506, 1035367305317, 0⟩]
private theorem pr12_12_5ok : Graded 12 12 5 :=
  ⟨4, pr12_12_5, pr12_12_5i, by decide +kernel⟩

private def pr13_12_5 : Nat → Ticket 13 12 5
  | 0 => entry 573 c450_123_60 c437_111_55
  | 1 => entry 3993 c450_123_60 c437_111_55
  | 2 => entry 6548 c417_123_60 c404_111_55
  | _ => entry 9820 c342_123_60 c329_111_55
private def pr13_12_5i : List AQInterval := [⟨0, 373, 4, 1672330, 2312360, 0, 0, 0⟩, ⟨1, 379, 4, 2312361, 2801426, 0, 0, 0⟩, ⟨2, 348, 3, 2801427, 4065781, 195128256640, 190366595249, 0⟩, ⟨3, 246, 0, 4065782, 8400000, 1220419128270, 1220047367126, 0⟩]
private theorem pr13_12_5ok : Graded 13 12 5 :=
  ⟨4, pr13_12_5, pr13_12_5i, by decide +kernel⟩

private def pr14_12_5 : Nat → Ticket 14 12 5
  | 0 => entry 578 c450_128_63 c436_116_58
  | 1 => entry 5163 c434_128_63 c420_116_58
  | 2 => entry 6607 c416_128_63 c402_116_58
  | _ => entry 7751 c356_128_63 c342_116_58
private def pr14_12_5i : List AQInterval := [⟨0, 376, 4, 1803401, 2442104, 637614306, 0, 0⟩, ⟨1, 368, 4, 2442105, 2980799, 0, 0, 0⟩, ⟨2, 350, 3, 2980800, 4202666, 258044469985, 251772515299, 0⟩, ⟨3, 283, 1, 4202667, 8400000, 925667576460, 924388807101, 0⟩]
private theorem pr14_12_5ok : Graded 14 12 5 :=
  ⟨4, pr14_12_5, pr14_12_5i, by decide +kernel⟩

private def pr15_12_5 : Nat → Ticket 15 12 5
  | 0 => entry 578 c450_128_63 c435_116_58
  | 1 => entry 4024 c450_128_63 c435_116_58
  | 2 => entry 6461 c404_128_63 c389_116_58
  | _ => entry 10231 c356_128_63 c341_116_58
private def pr15_12_5i : List AQInterval := [⟨0, 379, 4, 1934472, 2561217, 0, 0, 0⟩, ⟨1, 384, 4, 2561218, 3050599, 0, 0, 0⟩, ⟨2, 343, 3, 3050600, 4251988, 227199714015, 220920599502, 0⟩, ⟨3, 280, 1, 4251989, 8400000, 880652630222, 879438072045, 0⟩]
private theorem pr15_12_5ok : Graded 15 12 5 :=
  ⟨4, pr15_12_5, pr15_12_5i, by decide +kernel⟩

private def pr16_12_5 : Nat → Ticket 16 12 5
  | 0 => entry 578 c450_128_63 c434_116_58
  | 1 => entry 5163 c434_128_63 c418_116_58
  | 2 => entry 6355 c396_128_63 c380_116_58
  | 3 => entry 10231 c356_128_63 c340_116_58
  | _ => entry 17825 c356_128_63 c340_116_58
private def pr16_12_5i : List AQInterval := [⟨0, 382, 4, 2065543, 2671944, 0, 0, 0⟩, ⟨1, 373, 4, 2671945, 3106567, 0, 0, 0⟩, ⟨2, 338, 3, 3106568, 4251607, 203681218324, 197239468936, 0⟩, ⟨3, 304, 2, 4251608, 7854947, 276131892527, 274193583556, 0⟩, ⟨4, 262, 0, 7854948, 8400000, 0, 0, 0⟩]
private theorem pr16_12_5ok : Graded 16 12 5 :=
  ⟨5, pr16_12_5, pr16_12_5i, by decide +kernel⟩

private def pr17_12_5 : Nat → Ticket 17 12 5
  | 0 => entry 573 c450_123_60 c433_111_55
  | 1 => entry 3993 c450_123_60 c433_111_55
  | 2 => entry 4810 c400_123_60 c383_111_55
  | 3 => entry 6801 c437_123_60 c420_111_55
  | _ => entry 9820 c342_123_60 c325_111_55
private def pr17_12_5i : List AQInterval := [⟨0, 385, 4, 2196614, 2681261, 0, 0, 0⟩, ⟨1, 386, 4, 2681262, 2899668, 0, 0, 0⟩, ⟨2, 337, 3, 2899669, 3594735, 231831893794, 221422827246, 0⟩, ⟨3, 377, 3, 3594736, 5101540, 17085550557, 13464134489, 0⟩, ⟨4, 251, 0, 5101541, 8400000, 0, 0, 0⟩]
private theorem pr17_12_5ok : Graded 17 12 5 :=
  ⟨5, pr17_12_5, pr17_12_5i, by decide +kernel⟩

private def pr18_12_5 : Nat → Ticket 18 12 5
  | 0 => entry 492 c380_112_54 c362_100_49
  | 1 => entry 4695 c398_112_54 c380_100_49
  | 2 => entry 6592 c431_112_54 c413_100_49
  | _ => entry 8931 c311_112_54 c293_100_49
private def pr18_12_5i : List AQInterval := [⟨0, 323, 3, 2327685, 2874516, 156710287057, 150130162370, 0⟩, ⟨1, 335, 3, 2874517, 3665234, 0, 0, 0⟩, ⟨2, 374, 3, 3665235, 4855436, 0, 0, 0⟩, ⟨3, 224, 0, 4855437, 8400000, 867400315234, 867136119520, 0⟩]
private theorem pr18_12_5ok : Graded 18 12 5 :=
  ⟨4, pr18_12_5, pr18_12_5i, by decide +kernel⟩

private def pr19_12_5 : Nat → Ticket 19 12 5
  | 0 => entry 492 c380_112_54 c361_100_49
  | 1 => entry 4695 c398_112_54 c379_100_49
  | 2 => entry 6592 c431_112_54 c412_100_49
  | _ => entry 8931 c311_112_54 c292_100_49
private def pr19_12_5i : List AQInterval := [⟨0, 325, 3, 2458756, 3058006, 112864137817, 109231933545, 0⟩, ⟨1, 339, 3, 3058007, 3893551, 0, 0, 0⟩, ⟨2, 378, 3, 3893552, 5015925, 0, 0, 0⟩, ⟨3, 224, 0, 5015926, 8400000, 859305058884, 859042576122, 0⟩]
private theorem pr19_12_5ok : Graded 19 12 5 :=
  ⟨4, pr19_12_5, pr19_12_5i, by decide +kernel⟩

private def pr20_12_5 : Nat → Ticket 20 12 5
  | 0 => entry 510 c398_112_54 c378_100_49
  | 1 => entry 4994 c431_112_54 c411_100_49
  | 2 => entry 6766 c311_112_54 c291_100_49
  | _ => entry 8931 c311_112_54 c291_100_49
private def pr20_12_5i : List AQInterval := [⟨0, 340, 3, 2589827, 3199483, 105680765985, 102004871119, 0⟩, ⟨1, 365, 3, 3199484, 4047993, 0, 0, 0⟩, ⟨2, 268, 2, 4047994, 5894892, 163107894784, 160902223101, 0⟩, ⟨3, 228, 0, 5894893, 8400000, 0, 0, 0⟩]
private theorem pr20_12_5ok : Graded 20 12 5 :=
  ⟨4, pr20_12_5, pr20_12_5i, by decide +kernel⟩

private def pr21_12_5 : Nat → Ticket 21 12 5
  | 0 => entry 510 c398_112_54 c377_100_49
  | 1 => entry 4994 c431_112_54 c410_100_49
  | 2 => entry 6766 c311_112_54 c290_100_49
  | _ => entry 8931 c311_112_54 c290_100_49
private def pr21_12_5i : List AQInterval := [⟨0, 342, 3, 2720898, 3331233, 76773472361, 73496786754, 0⟩, ⟨1, 367, 3, 3331234, 4137077, 0, 0, 0⟩, ⟨2, 269, 2, 4137078, 6013118, 144538654017, 142630402896, 0⟩, ⟨3, 228, 0, 6013119, 8400000, 0, 0, 0⟩]
private theorem pr21_12_5ok : Graded 21 12 5 :=
  ⟨4, pr21_12_5, pr21_12_5i, by decide +kernel⟩

private def pr22_12_5 : Nat → Ticket 22 12 5
  | 0 => entry 510 c398_112_54 c376_100_49
  | 1 => entry 4994 c431_112_54 c409_100_49
  | 2 => entry 6766 c311_112_54 c289_100_49
  | _ => entry 8931 c311_112_54 c289_100_49
private def pr22_12_5i : List AQInterval := [⟨0, 344, 3, 2851969, 3454470, 50648033938, 47649109647, 0⟩, ⟨1, 369, 3, 3454471, 4221188, 0, 0, 0⟩, ⟨2, 270, 2, 4221189, 6101908, 132941776307, 130908706152, 0⟩, ⟨3, 228, 0, 6101909, 8400000, 0, 0, 0⟩]
private theorem pr22_12_5ok : Graded 22 12 5 :=
  ⟨4, pr22_12_5, pr22_12_5i, by decide +kernel⟩

private def pr23_12_5 : Nat → Ticket 23 12 5
  | 0 => entry 510 c398_112_54 c375_100_49
  | 1 => entry 4994 c431_112_54 c408_100_49
  | 2 => entry 6926 c321_112_54 c298_100_49
  | _ => entry 8931 c311_112_54 c288_100_49
private def pr23_12_5i : List AQInterval := [⟨0, 347, 3, 2983040, 3621470, 31512225084, 28595503658, 0⟩, ⟨1, 372, 3, 3621471, 4355060, 0, 0, 0⟩, ⟨2, 279, 2, 4355061, 6341432, 135043755953, 132824748867, 0⟩, ⟨3, 228, 0, 6341433, 8400000, 0, 0, 0⟩]
private theorem pr23_12_5ok : Graded 23 12 5 :=
  ⟨4, pr23_12_5, pr23_12_5i, by decide +kernel⟩

private def pr24_12_5 : Nat → Ticket 24 12 5
  | 0 => entry 510 c398_112_54 c374_100_49
  | 1 => entry 4994 c431_112_54 c407_100_49
  | 2 => entry 6926 c321_112_54 c297_100_49
  | _ => entry 8931 c311_112_54 c287_100_49
private def pr24_12_5i : List AQInterval := [⟨0, 349, 3, 3114111, 3733033, 9329764549, 6354737793, 0⟩, ⟨1, 374, 3, 3733034, 4426213, 0, 0, 0⟩, ⟨2, 280, 2, 4426214, 6397832, 132424839079, 130041656252, 0⟩, ⟨3, 228, 0, 6397833, 8400000, 0, 0, 0⟩]
private theorem pr24_12_5ok : Graded 24 12 5 :=
  ⟨4, pr24_12_5, pr24_12_5i, by decide +kernel⟩

private def pr25_12_5 : Nat → Ticket 25 12 5
  | 0 => entry 594 c450_144_69 c425_132_64
  | 1 => entry 5851 c391_123_60 c366_111_55
  | 2 => entry 6763 c450_144_69 c425_132_64
  | _ => entry 10144 c450_144_69 c425_132_64
private def pr25_12_5i : List AQInterval := [⟨0, 408, 4, 3245182, 3697983, 0, 0, 0⟩, ⟨1, 343, 3, 3697984, 4561649, 0, 0, 0⟩, ⟨2, 404, 3, 4561650, 6116957, 190206871632, 184118630147, 0⟩, ⟨3, 364, 1, 6116958, 8400000, 1555530041633, 1552879396226, 0⟩]
private theorem pr25_12_5ok : Graded 25 12 5 :=
  ⟨4, pr25_12_5, pr25_12_5i, by decide +kernel⟩

private def pr26_12_5 : Nat → Ticket 26 12 5
  | 0 => entry 510 c398_112_54 c372_100_49
  | 1 => entry 4695 c398_112_54 c372_100_49
  | 2 => entry 6592 c431_112_54 c405_100_49
  | 3 => entry 8931 c311_112_54 c285_100_49
  | _ => entry 11788 c311_112_54 c285_100_49
private def pr26_12_5i : List AQInterval := [⟨0, 353, 3, 3376253, 3920134, 0, 0, 0⟩, ⟨1, 353, 3, 3920135, 4402366, 0, 0, 0⟩, ⟨2, 385, 3, 4402367, 5045149, 0, 0, 0⟩, ⟨3, 279, 2, 5045150, 7648816, 0, 0, 0⟩, ⟨4, 228, 0, 7648817, 8400000, 0, 0, 0⟩]
private theorem pr26_12_5ok : Graded 26 12 5 :=
  ⟨5, pr26_12_5, pr26_12_5i, by decide +kernel⟩

private def pr27_12_5 : Nat → Ticket 27 12 5
  | 0 => entry 514 c391_123_60 c364_111_55
  | 1 => entry 4059 c412_123_60 c385_111_55
  | _ => entry 6763 c450_144_69 c423_132_64
private def pr27_12_5i : List AQInterval := [⟨0, 350, 3, 3507324, 3982297, 127086336779, 121756043701, 0⟩, ⟨1, 365, 3, 3982298, 4687960, 0, 0, 0⟩, ⟨2, 405, 3, 4687961, 6179308, 128148736498, 122597350541, 0⟩, ⟨2, 400, 2, 6179309, 8400000, 687072111016, 682652839929, 0⟩]
private theorem pr27_12_5ok : Graded 27 12 5 :=
  ⟨3, pr27_12_5, pr27_12_5i, by decide +kernel⟩

private def pr28_12_5 : Nat → Ticket 28 12 5
  | 0 => entry 514 c391_123_60 c363_111_55
  | 1 => entry 4059 c412_123_60 c384_111_55
  | 2 => entry 6763 c450_144_69 c422_132_64
  | _ => entry 10144 c450_144_69 c422_132_64
private def pr28_12_5i : List AQInterval := [⟨0, 352, 3, 3638395, 4147212, 79999592123, 75611981480, 0⟩, ⟨1, 368, 3, 4147213, 4840362, 0, 0, 0⟩, ⟨2, 408, 3, 4840363, 6376169, 74369175243, 69219771901, 0⟩, ⟨3, 402, 2, 6376170, 8400000, 590561293283, 587087199248, 0⟩]
private theorem pr28_12_5ok : Graded 28 12 5 :=
  ⟨4, pr28_12_5, pr28_12_5i, by decide +kernel⟩

private def pr29_12_5 : Nat → Ticket 29 12 5
  | 0 => entry 523 c400_123_60 c371_111_55
  | 1 => entry 4961 c417_123_60 c388_111_55
  | 2 => entry 7440 c342_123_60 c313_111_55
  | _ => entry 9820 c342_123_60 c313_111_55
private def pr29_12_5i : List AQInterval := [⟨0, 362, 3, 3769466, 4356294, 71483572068, 67162971043, 0⟩, ⟨1, 374, 3, 4356295, 5091178, 0, 0, 0⟩, ⟨2, 302, 2, 5091179, 7301225, 159408266118, 157041022018, 0⟩, ⟨3, 251, 0, 7301226, 8400000, 0, 0, 0⟩]
private theorem pr29_12_5ok : Graded 29 12 5 :=
  ⟨4, pr29_12_5, pr29_12_5i, by decide +kernel⟩

private def pr30_12_5 : Nat → Ticket 30 12 5
  | 0 => entry 523 c400_123_60 c370_111_55
  | 1 => entry 3993 c450_123_60 c420_111_55
  | 2 => entry 7440 c342_123_60 c312_111_55
  | _ => entry 9820 c342_123_60 c312_111_55
private def pr30_12_5i : List AQInterval := [⟨0, 364, 3, 3900537, 4489911, 36040802261, 32319511323, 0⟩, ⟨1, 402, 3, 4489912, 5167348, 0, 0, 0⟩, ⟨2, 303, 2, 5167349, 7374685, 150533007141, 148066762317, 0⟩, ⟨3, 251, 0, 7374686, 8400000, 0, 0, 0⟩]
private theorem pr30_12_5ok : Graded 30 12 5 :=
  ⟨4, pr30_12_5, pr30_12_5i, by decide +kernel⟩

private def pr31_12_5 : Nat → Ticket 31 12 5
  | 0 => entry 532 c404_128_63 c373_116_58
  | 1 => entry 5006 c416_128_63 c385_116_58
  | 2 => entry 5872 c356_128_63 c325_116_58
  | _ => entry 10231 c356_128_63 c325_116_58
private def pr31_12_5i : List AQInterval := [⟨0, 369, 3, 4031608, 4582048, 103778230142, 98656530801, 0⟩, ⟨1, 377, 3, 4582049, 5337308, 0, 0, 0⟩, ⟨2, 316, 2, 5337309, 7118494, 266754075630, 262826727055, 0⟩, ⟨3, 261, 0, 7118495, 8400000, 1273141025772, 1272698262376, 0⟩]
private theorem pr31_12_5ok : Graded 31 12 5 :=
  ⟨4, pr31_12_5, pr31_12_5i, by decide +kernel⟩

private def pr32_12_5 : Nat → Ticket 32 12 5
  | 0 => entry 532 c404_128_63 c372_116_58
  | 1 => entry 4024 c450_128_63 c418_116_58
  | 2 => entry 5872 c356_128_63 c324_116_58
  | _ => entry 10231 c356_128_63 c324_116_58
private def pr32_12_5i : List AQInterval := [⟨0, 371, 3, 4162679, 4737158, 56435275579, 51845033051, 0⟩, ⟨1, 406, 3, 4737159, 5455882, 0, 0, 0⟩, ⟨2, 317, 2, 5455883, 7349853, 202091204458, 199378440391, 0⟩, ⟨3, 262, 0, 7349854, 8400000, 1216243338428, 1215814609311, 0⟩]
private theorem pr32_12_5ok : Graded 32 12 5 :=
  ⟨4, pr32_12_5, pr32_12_5i, by decide +kernel⟩

private def pr33_12_5 : Nat → Ticket 33 12 5
  | 0 => entry 535 c412_123_60 c379_111_55
  | 1 => entry 4423 c439_144_69 c406_132_64
  | 2 => entry 6763 c450_144_69 c417_132_64
  | _ => entry 10144 c450_144_69 c417_132_64
private def pr33_12_5i : List AQInterval := [⟨0, 379, 3, 4293750, 4826846, 0, 0, 0⟩, ⟨1, 399, 3, 4826847, 5684784, 136442830732, 129606256194, 0⟩, ⟨2, 423, 3, 5684785, 7138480, 0, 0, 0⟩, ⟨3, 410, 2, 7138481, 8400000, 362564187078, 359197885965, 0⟩]
private theorem pr33_12_5ok : Graded 33 12 5 :=
  ⟨4, pr33_12_5, pr33_12_5i, by decide +kernel⟩

private def pr34_12_5 : Nat → Ticket 34 12 5
  | 0 => entry 540 c417_123_60 c383_111_55
  | 1 => entry 3993 c450_123_60 c416_111_55
  | 2 => entry 5637 c342_123_60 c308_111_55
  | _ => entry 7440 c342_123_60 c308_111_55
private def pr34_12_5i : List AQInterval := [⟨0, 385, 3, 4424821, 4928153, 0, 0, 0⟩, ⟨1, 409, 3, 4928154, 5392791, 0, 0, 0⟩, ⟨2, 306, 2, 5392792, 7049981, 149870619624, 147489390579, 0⟩, ⟨3, 289, 1, 7049982, 8400000, 555092880653, 553643013011, 0⟩]
private theorem pr34_12_5ok : Graded 34 12 5 :=
  ⟨4, pr34_12_5, pr34_12_5i, by decide +kernel⟩

private def pr35_12_5 : Nat → Ticket 35 12 5
  | 0 => entry 540 c417_123_60 c382_111_55
  | 1 => entry 3993 c450_123_60 c415_111_55
  | 2 => entry 5637 c342_123_60 c307_111_55
  | _ => entry 7440 c342_123_60 c307_111_55
private def pr35_12_5i : List AQInterval := [⟨0, 387, 3, 4555892, 5001044, 0, 0, 0⟩, ⟨1, 410, 3, 5001045, 5392452, 0, 0, 0⟩, ⟨2, 306, 2, 5392453, 6879662, 192132044744, 186968351835, 0⟩, ⟨3, 327, 2, 6879663, 8400000, 0, 0, 0⟩]
private theorem pr35_12_5ok : Graded 35 12 5 :=
  ⟨4, pr35_12_5, pr35_12_5i, by decide +kernel⟩

private def pr36_12_5 : Nat → Ticket 36 12 5
  | 0 => entry 544 c416_128_63 c380_116_58
  | 1 => entry 5163 c434_128_63 c398_116_58
  | 2 => entry 5872 c356_128_63 c320_116_58
  | _ => entry 10231 c356_128_63 c320_116_58
private def pr36_12_5i : List AQInterval := [⟨0, 389, 3, 4686963, 5241400, 0, 0, 0⟩, ⟨1, 401, 3, 5241401, 5809288, 0, 0, 0⟩, ⟨2, 322, 2, 5809289, 7800937, 141721418415, 139167143700, 0⟩, ⟨3, 259, 0, 7800938, 8400000, 1249251361331, 1248828554466, 0⟩]
private theorem pr36_12_5ok : Graded 36 12 5 :=
  ⟨4, pr36_12_5, pr36_12_5i, by decide +kernel⟩

private def pr37_12_5 : Nat → Ticket 37 12 5
  | 0 => entry 562 c427_135_66 c390_123_61
  | 1 => entry 4081 c450_135_66 c413_123_61
  | _ => entry 6197 c375_135_66 c338_123_61
private def pr37_12_5i : List AQInterval := [⟨0, 399, 3, 4818034, 5435854, 55811346750, 50974660760, 0⟩, ⟨1, 418, 3, 5435855, 6159261, 0, 0, 0⟩, ⟨2, 341, 2, 6159262, 8400000, 216873253387, 213653648621, 0⟩]
private theorem pr37_12_5ok : Graded 37 12 5 :=
  ⟨3, pr37_12_5, pr37_12_5i, by decide +kernel⟩

private def pr38_12_5 : Nat → Ticket 38 12 5
  | 0 => entry 571 c427_144_69 c389_132_64
  | 1 => entry 4017 c345_112_54 c307_100_49
  | _ => entry 6325 c345_112_54 c307_100_49
private def pr38_12_5i : List AQInterval := [⟨0, 401, 3, 4949105, 5556801, 166054658920, 158033573298, 0⟩, ⟨1, 310, 2, 5556802, 6633140, 71887339860, 70110910145, 0⟩, ⟨2, 323, 2, 6633141, 8400000, 0, 0, 0⟩]
private theorem pr38_12_5ok : Graded 38 12 5 :=
  ⟨3, pr38_12_5, pr38_12_5i, by decide +kernel⟩

private def pr39_12_5 : Nat → Ticket 39 12 5
  | 0 => entry 569 c425_144_69 c386_132_64
  | 1 => entry 5415 c445_144_69 c406_132_64
  | _ => entry 5006 c400_144_69 c361_132_64
private def pr39_12_5i : List AQInterval := [⟨0, 402, 3, 5080176, 5765856, 81396854626, 75649414598, 0⟩, ⟨1, 418, 3, 5765857, 6678807, 0, 0, 0⟩, ⟨2, 368, 2, 6678808, 8400000, 464598216086, 449295902389, 0⟩]
private theorem pr39_12_5ok : Graded 39 12 5 :=
  ⟨3, pr39_12_5, pr39_12_5i, by decide +kernel⟩

private def pr40_12_5 : Nat → Ticket 40 12 5
  | 0 => entry 594 c450_144_69 c410_132_64
  | 1 => entry 4139 c450_144_69 c410_132_64
  | _ => entry 6284 c395_123_60 c355_111_55
private def pr40_12_5i : List AQInterval := [⟨0, 423, 3, 5211247, 5792517, 227204532506, 214926445981, 0⟩, ⟨1, 423, 3, 5792518, 6557124, 0, 0, 0⟩, ⟨2, 360, 2, 6557125, 8400000, 151031686570, 147977680888, 0⟩]
private theorem pr40_12_5ok : Graded 40 12 5 :=
  ⟨3, pr40_12_5, pr40_12_5i, by decide +kernel⟩

private def pr41_12_5 : Nat → Ticket 41 12 5
  | 0 => entry 594 c450_144_69 c409_132_64
  | 1 => entry 4139 c450_144_69 c409_132_64
  | _ => entry 4761 c395_123_60 c354_111_55
private def pr41_12_5i : List AQInterval := [⟨0, 425, 3, 5342318, 6013435, 131901026296, 124597973938, 0⟩, ⟨1, 428, 3, 6013436, 6796543, 0, 0, 0⟩, ⟨2, 365, 2, 6796544, 8400000, 145538945453, 142538126848, 0⟩]
private theorem pr41_12_5ok : Graded 41 12 5 :=
  ⟨3, pr41_12_5, pr41_12_5i, by decide +kernel⟩

private def pr42_12_5 : Nat → Ticket 42 12 5
  | 0 => entry 594 c450_144_69 c408_132_64
  | 1 => entry 4139 c450_144_69 c408_132_64
  | _ => entry 4761 c395_123_60 c353_111_55
private def pr42_12_5i : List AQInterval := [⟨0, 427, 3, 5473389, 6165559, 71237939475, 65574136898, 0⟩, ⟨1, 430, 3, 6165560, 6871066, 0, 0, 0⟩, ⟨2, 366, 2, 6871067, 8400000, 141008559774, 137811044183, 0⟩]
private theorem pr42_12_5ok : Graded 42 12 5 :=
  ⟨3, pr42_12_5, pr42_12_5i, by decide +kernel⟩

private def pr43_12_5 : Nat → Ticket 43 12 5
  | 0 => entry 594 c450_144_69 c407_132_64
  | 1 => entry 4139 c450_144_69 c407_132_64
  | _ => entry 3607 c395_123_60 c352_111_55
private def pr43_12_5i : List AQInterval := [⟨0, 429, 3, 5604460, 6303564, 18090406428, 13094688636, 0⟩, ⟨1, 433, 3, 6303565, 6988983, 0, 0, 0⟩, ⟨2, 368, 2, 6988984, 8400000, 136151034799, 132301468855, 0⟩]
private theorem pr43_12_5ok : Graded 43 12 5 :=
  ⟨3, pr43_12_5, pr43_12_5i, by decide +kernel⟩

private def pr44_12_5 : Nat → Ticket 44 12 5
  | 0 => entry 594 c450_144_69 c406_132_64
  | 1 => entry 4139 c450_144_69 c406_132_64
  | _ => entry 4761 c395_123_60 c351_111_55
private def pr44_12_5i : List AQInterval := [⟨0, 432, 3, 5735531, 6461271, 0, 0, 0⟩, ⟨1, 435, 3, 6461272, 7050371, 0, 0, 0⟩, ⟨2, 368, 2, 7050372, 8400000, 103811334431, 100671136564, 0⟩]
private theorem pr44_12_5ok : Graded 44 12 5 :=
  ⟨3, pr44_12_5, pr44_12_5i, by decide +kernel⟩

private def pr45_12_5 : Nat → Ticket 45 12 5
  | 0 => entry 594 c450_144_69 c405_132_64
  | 1 => entry 5463 c450_144_69 c405_132_64
  | _ => entry 3607 c395_123_60 c350_111_55
private def pr45_12_5i : List AQInterval := [⟨0, 434, 3, 5866602, 6553409, 0, 0, 0⟩, ⟨1, 435, 3, 6553410, 7176038, 0, 0, 0⟩, ⟨2, 370, 2, 7176039, 8400000, 93059493371, 90242768137, 0⟩]
private theorem pr45_12_5ok : Graded 45 12 5 :=
  ⟨3, pr45_12_5, pr45_12_5i, by decide +kernel⟩

private def pr46_12_5 : Nat → Ticket 46 12 5
  | 0 => entry 433 c321_112_54 c275_100_49
  | _ => entry 5772 c364_112_54 c318_100_49
private def pr46_12_5i : List AQInterval := [⟨0, 308, 2, 5997673, 6964755, 3898320757, 2501691244, 0⟩, ⟨1, 340, 2, 6964756, 8400000, 0, 0, 0⟩]
private theorem pr46_12_5ok : Graded 46 12 5 :=
  ⟨2, pr46_12_5, pr46_12_5i, by decide +kernel⟩

private def pr47_12_5 : Nat → Ticket 47 12 5
  | 0 => entry 465 c342_123_60 c295_111_55
  | _ => entry 5637 c342_123_60 c295_111_55
private def pr47_12_5i : List AQInterval := [⟨0, 323, 2, 6128744, 6992151, 132661016585, 127220221936, 0⟩, ⟨1, 324, 2, 6992152, 8400000, 0, 0, 0⟩]
private theorem pr47_12_5ok : Graded 47 12 5 :=
  ⟨2, pr47_12_5, pr47_12_5i, by decide +kernel⟩

private def pr48_12_5 : Nat → Ticket 48 12 5
  | 0 => entry 457 c345_112_54 c297_100_49
  | _ => entry 4529 c395_123_60 c347_111_55
private def pr48_12_5i : List AQInterval := [⟨0, 327, 2, 6259815, 7031196, 52695680299, 49729464854, 0⟩, ⟨1, 363, 2, 7031197, 8400000, 65448227674, 63051216536, 0⟩]
private theorem pr48_12_5ok : Graded 48 12 5 :=
  ⟨2, pr48_12_5, pr48_12_5i, by decide +kernel⟩

private def pr49_12_5 : Nat → Ticket 49 12 5
  | 0 => entry 449 c337_112_54 c288_100_49
  | _ => entry 5559 c346_112_54 c297_100_49
private def pr49_12_5i : List AQInterval := [⟨0, 324, 2, 6390886, 7334581, 0, 0, 0⟩, ⟨1, 332, 2, 7334582, 8400000, 0, 0, 0⟩]
private theorem pr49_12_5ok : Graded 49 12 5 :=
  ⟨2, pr49_12_5, pr49_12_5i, by decide +kernel⟩

private def pr50_12_5 : Nat → Ticket 50 12 5
  | 0 => entry 3552 c356_112_54 c306_100_49
  | _ => entry 2601 c391_123_60 c341_111_55
private def pr50_12_5i : List AQInterval := [⟨0, 329, 2, 6521957, 7272652, 12151514069, 10297513750, 0⟩, ⟨1, 368, 2, 7272653, 8400000, 92117860413, 89165470063, 0⟩]
private theorem pr50_12_5ok : Graded 50 12 5 :=
  ⟨2, pr50_12_5, pr50_12_5i, by decide +kernel⟩

private def pr51_12_5 : Nat → Ticket 51 12 5
  | _ => entry 2695 c375_135_66 c324_123_61
private def pr51_12_5i : List AQInterval := [⟨0, 345, 2, 6653028, 7505970, 218936129251, 211742465815, 0⟩, ⟨0, 359, 2, 7505971, 8400000, 0, 0, 0⟩]
private theorem pr51_12_5ok : Graded 51 12 5 :=
  ⟨1, pr51_12_5, pr51_12_5i, by decide +kernel⟩

private def pr52_12_5 : Nat → Ticket 52 12 5
  | _ => entry 2695 c375_135_66 c323_123_61
private def pr52_12_5i : List AQInterval := [⟨0, 346, 2, 6784099, 7751841, 138745243064, 135231814411, 0⟩, ⟨0, 362, 2, 7751842, 8400000, 0, 0, 0⟩]
private theorem pr52_12_5ok : Graded 52 12 5 :=
  ⟨1, pr52_12_5, pr52_12_5i, by decide +kernel⟩

private def pr53_12_5 : Nat → Ticket 53 12 5
  | 0 => entry 510 c375_135_66 c322_123_61
  | _ => entry 3557 c375_135_66 c322_123_61
private def pr53_12_5i : List AQInterval := [⟨0, 357, 2, 6915170, 8096716, 197468797121, 191888227906, 0⟩, ⟨1, 366, 2, 8096717, 8400000, 0, 0, 0⟩]
private theorem pr53_12_5ok : Graded 53 12 5 :=
  ⟨2, pr53_12_5, pr53_12_5i, by decide +kernel⟩

private def pr54_12_5 : Nat → Ticket 54 12 5
  | 0 => entry 457 c345_112_54 c291_100_49
  | _ => entry 1666 c395_123_60 c341_111_55
private def pr54_12_5i : List AQInterval := [⟨0, 336, 2, 7046241, 7695606, 0, 0, 0⟩, ⟨1, 376, 2, 7695607, 8400000, 37506974896, 35154415829, 0⟩]
private theorem pr54_12_5ok : Graded 54 12 5 :=
  ⟨2, pr54_12_5, pr54_12_5i, by decide +kernel⟩

private def pr55_12_5 : Nat → Ticket 55 12 5
  | _ => entry 484 c356_128_63 c301_116_58
private def pr55_12_5i : List AQInterval := [⟨0, 346, 2, 7177312, 8400000, 0, 0, 0⟩]
private theorem pr55_12_5ok : Graded 55 12 5 :=
  ⟨1, pr55_12_5, pr55_12_5i, by decide +kernel⟩

private def pr56_12_5 : Nat → Ticket 56 12 5
  | _ => entry 486 c363_123_60 c307_111_55
private def pr56_12_5i : List AQInterval := [⟨0, 353, 2, 7308383, 8400000, 0, 0, 0⟩]
private theorem pr56_12_5ok : Graded 56 12 5 :=
  ⟨1, pr56_12_5, pr56_12_5i, by decide +kernel⟩

private def pr57_12_5 : Nat → Ticket 57 12 5
  | _ => entry 498 c375_123_60 c318_111_55
private def pr57_12_5i : List AQInterval := [⟨0, 361, 2, 7439454, 8400000, 0, 0, 0⟩]
private theorem pr57_12_5ok : Graded 57 12 5 :=
  ⟨1, pr57_12_5, pr57_12_5i, by decide +kernel⟩

private def pr58_12_5 : Nat → Ticket 58 12 5
  | _ => entry 476 c353_123_60 c295_111_55
private def pr58_12_5i : List AQInterval := [⟨0, 347, 2, 7570525, 8400000, 0, 0, 0⟩]
private theorem pr58_12_5ok : Graded 58 12 5 :=
  ⟨1, pr58_12_5, pr58_12_5i, by decide +kernel⟩

private def pr59_12_5 : Nat → Ticket 59 12 5
  | _ => entry 514 c391_123_60 c332_111_55
private def pr59_12_5i : List AQInterval := [⟨0, 373, 2, 7701596, 8400000, 17840809542, 15734936183, 0⟩]
private theorem pr59_12_5ok : Graded 59 12 5 :=
  ⟨1, pr59_12_5, pr59_12_5i, by decide +kernel⟩

private def pr60_12_5 : Nat → Ticket 60 12 5
  | _ => entry 514 c391_123_60 c331_111_55
private def pr60_12_5i : List AQInterval := [⟨0, 374, 2, 7832667, 8400000, 0, 0, 0⟩]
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
