import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_12_3 : Nat → Ticket 9 12 3
  | 0 => entry 573 c450_123_60 c441_111_57
  | 1 => entry 5270 c450_123_60 c441_111_57
  | 2 => entry 6956 c450_123_60 c441_111_57
  | _ => entry 7440 c342_123_60 c333_111_57
private def pr9_12_3i : List AQInterval := [⟨0, 361, 4, 1148046, 1828103, 39785237011, 35330284280, 0⟩, ⟨1, 366, 4, 1828104, 2525102, 0, 0, 0⟩, ⟨2, 368, 3, 2525103, 3955641, 317839639941, 312697560957, 0⟩, ⟨3, 251, 0, 3955642, 8400000, 0, 0, 0⟩]
private theorem pr9_12_3ok : Graded 9 12 3 :=
  ⟨4, pr9_12_3, pr9_12_3i, by decide +kernel⟩

private def pr10_12_3 : Nat → Ticket 10 12 3
  | 0 => entry 573 c450_123_60 c440_111_57
  | 1 => entry 5270 c450_123_60 c440_111_57
  | 2 => entry 8054 c380_123_60 c370_111_57
  | _ => entry 7440 c342_123_60 c332_111_57
private def pr10_12_3i : List AQInterval := [⟨0, 364, 4, 1279117, 1955941, 42173044223, 30642177631, 0⟩, ⟨1, 369, 4, 1955942, 2623069, 0, 0, 0⟩, ⟨2, 317, 3, 2623070, 4142994, 124109618101, 120293611108, 0⟩, ⟨3, 251, 0, 4142995, 8400000, 0, 0, 0⟩]
private theorem pr10_12_3ok : Graded 10 12 3 :=
  ⟨4, pr10_12_3, pr10_12_3i, by decide +kernel⟩

private def pr11_12_3 : Nat → Ticket 11 12 3
  | 0 => entry 573 c450_123_60 c439_111_57
  | 1 => entry 3993 c450_123_60 c439_111_57
  | 2 => entry 6548 c417_123_60 c406_111_57
  | _ => entry 7440 c342_123_60 c331_111_57
private def pr11_12_3i : List AQInterval := [⟨0, 367, 4, 1410188, 2082817, 3896861710, 0, 0⟩, ⟨1, 374, 4, 2082818, 2668845, 0, 0, 0⟩, ⟨2, 347, 3, 2668846, 3997297, 244614664308, 238389551321, 0⟩, ⟨3, 251, 0, 3997298, 8400000, 427011010908, 426836269377, 0⟩]
private theorem pr11_12_3ok : Graded 11 12 3 :=
  ⟨4, pr11_12_3, pr11_12_3i, by decide +kernel⟩

private def pr12_12_3 : Nat → Ticket 12 12 3
  | 0 => entry 573 c450_123_60 c438_111_57
  | 1 => entry 5153 c437_123_60 c425_111_57
  | 2 => entry 6548 c417_123_60 c405_111_57
  | _ => entry 7440 c342_123_60 c330_111_57
private def pr12_12_3i : List AQInterval := [⟨0, 370, 4, 1541259, 2201203, 0, 0, 0⟩, ⟨1, 365, 4, 2201204, 2748523, 0, 0, 0⟩, ⟨2, 348, 3, 2748524, 4063949, 218672099800, 213097242514, 0⟩, ⟨3, 251, 0, 4063950, 8400000, 1170826886171, 1170413680945, 0⟩]
private theorem pr12_12_3ok : Graded 12 12 3 :=
  ⟨4, pr12_12_3, pr12_12_3i, by decide +kernel⟩

private def pr13_12_3 : Nat → Ticket 13 12 3
  | 0 => entry 573 c450_123_60 c437_111_57
  | 1 => entry 3993 c450_123_60 c437_111_57
  | 2 => entry 6548 c417_123_60 c404_111_57
  | _ => entry 9820 c342_123_60 c329_111_57
private def pr13_12_3i : List AQInterval := [⟨0, 373, 4, 1672330, 2312360, 0, 0, 0⟩, ⟨1, 379, 4, 2312361, 2801426, 0, 0, 0⟩, ⟨2, 348, 3, 2801427, 4065781, 195128256640, 190366595249, 0⟩, ⟨3, 246, 0, 4065782, 8400000, 1220419128270, 1220047367126, 0⟩]
private theorem pr13_12_3ok : Graded 13 12 3 :=
  ⟨4, pr13_12_3, pr13_12_3i, by decide +kernel⟩

private def pr14_12_3 : Nat → Ticket 14 12 3
  | 0 => entry 573 c450_123_60 c436_111_57
  | 1 => entry 3993 c450_123_60 c436_111_57
  | 2 => entry 6801 c437_123_60 c423_111_57
  | _ => entry 9820 c342_123_60 c328_111_57
private def pr14_12_3i : List AQInterval := [⟨0, 376, 4, 1803401, 2416365, 0, 0, 0⟩, ⟨1, 381, 4, 2416366, 2843071, 0, 0, 0⟩, ⟨2, 363, 3, 2843072, 4056253, 262230838989, 255285628540, 0⟩, ⟨3, 268, 1, 4056254, 8400000, 761383633567, 760328011479, 0⟩]
private theorem pr14_12_3ok : Graded 14 12 3 :=
  ⟨4, pr14_12_3, pr14_12_3i, by decide +kernel⟩

private def pr15_12_3 : Nat → Ticket 15 12 3
  | 0 => entry 585 c450_135_66 c435_123_63
  | 1 => entry 4081 c450_135_66 c435_123_63
  | 2 => entry 5386 c450_135_66 c435_123_63
  | 3 => entry 8995 c427_135_66 c412_123_63
  | _ => entry 10797 c375_135_66 c360_123_63
private def pr15_12_3i : List AQInterval := [⟨0, 379, 4, 1934472, 2517295, 88434434063, 81499971472, 0⟩, ⟨1, 383, 4, 2517296, 3105224, 0, 0, 0⟩, ⟨2, 397, 4, 3105225, 3785716, 0, 0, 0⟩, ⟨3, 372, 3, 3785717, 5820525, 38928934998, 35039576374, 0⟩, ⟨4, 276, 0, 5820526, 8400000, 0, 0, 0⟩]
private theorem pr15_12_3ok : Graded 15 12 3 :=
  ⟨5, pr15_12_3, pr15_12_3i, by decide +kernel⟩

private def pr16_12_3 : Nat → Ticket 16 12 3
  | 0 => entry 585 c450_135_66 c434_123_63
  | 1 => entry 4081 c450_135_66 c434_123_63
  | 2 => entry 6965 c439_135_66 c423_123_63
  | 3 => entry 8842 c417_135_66 c401_123_63
  | _ => entry 10797 c375_135_66 c359_123_63
private def pr16_12_3i : List AQInterval := [⟨0, 382, 4, 2065543, 2655479, 75519856201, 57975467520, 0⟩, ⟨1, 386, 4, 2655480, 3213858, 0, 0, 0⟩, ⟨2, 389, 4, 3213859, 3885797, 0, 0, 0⟩, ⟨3, 366, 3, 3885798, 5840191, 0, 0, 0⟩, ⟨4, 276, 0, 5840192, 8400000, 0, 0, 0⟩]
private theorem pr16_12_3ok : Graded 16 12 3 :=
  ⟨5, pr16_12_3, pr16_12_3i, by decide +kernel⟩

private def pr17_12_3 : Nat → Ticket 17 12 3
  | 0 => entry 585 c450_135_66 c433_123_63
  | 1 => entry 4081 c450_135_66 c433_123_63
  | 2 => entry 6464 c398_135_66 c381_123_63
  | 3 => entry 8842 c417_135_66 c400_123_63
  | _ => entry 14252 c375_135_66 c358_123_63
private def pr17_12_3i : List AQInterval := [⟨0, 385, 4, 2196614, 2789746, 27666415386, 21660084614, 0⟩, ⟨1, 389, 4, 2789747, 3315826, 0, 0, 0⟩, ⟨2, 342, 3, 3315827, 4298109, 340120415815, 320099915245, 0⟩, ⟨3, 349, 2, 4298110, 7359286, 734757963668, 730065493254, 0⟩, ⟨4, 276, 0, 7359287, 8400000, 0, 0, 0⟩]
private theorem pr17_12_3ok : Graded 17 12 3 :=
  ⟨5, pr17_12_3, pr17_12_3i, by decide +kernel⟩

private def pr18_12_3 : Nat → Ticket 18 12 3
  | 0 => entry 492 c380_112_54 c362_100_51
  | 1 => entry 4994 c431_112_54 c413_100_51
  | 2 => entry 8180 c398_112_54 c380_100_51
  | _ => entry 8931 c311_112_54 c293_100_51
private def pr18_12_3i : List AQInterval := [⟨0, 323, 3, 2327685, 2860350, 163864574838, 157282017498, 0⟩, ⟨1, 359, 3, 2860351, 3697853, 54249809947, 51242634858, 0⟩, ⟨2, 348, 3, 3697854, 4925103, 0, 0, 0⟩, ⟨3, 226, 0, 4925104, 8400000, 871202755974, 870924862934, 0⟩]
private theorem pr18_12_3ok : Graded 18 12 3 :=
  ⟨4, pr18_12_3, pr18_12_3i, by decide +kernel⟩

private def pr19_12_3 : Nat → Ticket 19 12 3
  | 0 => entry 492 c380_112_54 c361_100_51
  | 1 => entry 4521 c380_112_54 c361_100_51
  | 2 => entry 6592 c431_112_54 c412_100_51
  | _ => entry 8931 c311_112_54 c292_100_51
private def pr19_12_3i : List AQInterval := [⟨0, 325, 3, 2458756, 3053601, 117186008745, 113214963895, 0⟩, ⟨1, 326, 3, 3053602, 3841824, 0, 0, 0⟩, ⟨2, 377, 3, 3841825, 4976781, 0, 0, 0⟩, ⟨3, 223, 0, 4976782, 8400000, 862903732304, 862646402500, 0⟩]
private theorem pr19_12_3ok : Graded 19 12 3 :=
  ⟨4, pr19_12_3, pr19_12_3i, by decide +kernel⟩

private def pr20_12_3 : Nat → Ticket 20 12 3
  | 0 => entry 510 c398_112_54 c378_100_51
  | 1 => entry 4994 c431_112_54 c411_100_51
  | 2 => entry 6766 c311_112_54 c291_100_51
  | _ => entry 8931 c311_112_54 c291_100_51
private def pr20_12_3i : List AQInterval := [⟨0, 340, 3, 2589827, 3196517, 109725340644, 106048070537, 0⟩, ⟨1, 365, 3, 3196518, 4049717, 0, 0, 0⟩, ⟨2, 268, 2, 4049718, 5896547, 163984876790, 161775563222, 0⟩, ⟨3, 228, 0, 5896548, 8400000, 0, 0, 0⟩]
private theorem pr20_12_3ok : Graded 20 12 3 :=
  ⟨4, pr20_12_3, pr20_12_3i, by decide +kernel⟩

private def pr21_12_3 : Nat → Ticket 21 12 3
  | 0 => entry 510 c398_112_54 c377_100_51
  | 1 => entry 4994 c431_112_54 c410_100_51
  | 2 => entry 6766 c311_112_54 c290_100_51
  | _ => entry 8931 c311_112_54 c290_100_51
private def pr21_12_3i : List AQInterval := [⟨0, 342, 3, 2720898, 3329546, 80377333414, 77099422417, 0⟩, ⟨1, 367, 3, 3329547, 4139674, 0, 0, 0⟩, ⟨2, 269, 2, 4139675, 6017116, 144731798027, 142820790829, 0⟩, ⟨3, 228, 0, 6017117, 8400000, 0, 0, 0⟩]
private theorem pr21_12_3ok : Graded 21 12 3 :=
  ⟨4, pr21_12_3, pr21_12_3i, by decide +kernel⟩

private def pr22_12_3 : Nat → Ticket 22 12 3
  | 0 => entry 510 c398_112_54 c376_100_51
  | 1 => entry 4994 c431_112_54 c409_100_51
  | 2 => entry 6766 c311_112_54 c289_100_51
  | _ => entry 8931 c311_112_54 c289_100_51
private def pr22_12_3i : List AQInterval := [⟨0, 344, 3, 2851969, 3452954, 54187556597, 50974480862, 0⟩, ⟨1, 369, 3, 3452955, 4224614, 0, 0, 0⟩, ⟨2, 270, 2, 4224615, 6109603, 132245358759, 130191014007, 0⟩, ⟨3, 228, 0, 6109604, 8400000, 0, 0, 0⟩]
private theorem pr22_12_3ok : Graded 22 12 3 :=
  ⟨4, pr22_12_3, pr22_12_3i, by decide +kernel⟩

private def pr23_12_3 : Nat → Ticket 23 12 3
  | 0 => entry 510 c398_112_54 c375_100_51
  | 1 => entry 4994 c431_112_54 c408_100_51
  | 2 => entry 6926 c321_112_54 c298_100_51
  | _ => entry 8931 c311_112_54 c288_100_51
private def pr23_12_3i : List AQInterval := [⟨0, 347, 3, 2983040, 3620898, 34725404007, 31807590037, 0⟩, ⟨1, 372, 3, 3620899, 4359831, 0, 0, 0⟩, ⟨2, 279, 2, 4359832, 6351367, 133688017374, 131461449627, 0⟩, ⟨3, 228, 0, 6351368, 8400000, 0, 0, 0⟩]
private theorem pr23_12_3ok : Graded 23 12 3 :=
  ⟨4, pr23_12_3, pr23_12_3i, by decide +kernel⟩

private def pr24_12_3 : Nat → Ticket 24 12 3
  | 0 => entry 510 c398_112_54 c374_100_51
  | 1 => entry 4994 c431_112_54 c407_100_51
  | 2 => entry 6926 c321_112_54 c297_100_51
  | _ => entry 8931 c311_112_54 c287_100_51
private def pr24_12_3i : List AQInterval := [⟨0, 349, 3, 3114111, 3732305, 12594628147, 9609616884, 0⟩, ⟨1, 374, 3, 3732306, 4432163, 0, 0, 0⟩, ⟨2, 280, 2, 4432164, 6412829, 129833697423, 127892868134, 0⟩, ⟨3, 228, 0, 6412830, 8400000, 0, 0, 0⟩]
private theorem pr24_12_3ok : Graded 24 12 3 :=
  ⟨4, pr24_12_3, pr24_12_3i, by decide +kernel⟩

private def pr25_12_3 : Nat → Ticket 25 12 3
  | 0 => entry 510 c398_112_54 c373_100_51
  | 1 => entry 3784 c431_112_54 c406_100_51
  | 2 => entry 6766 c311_112_54 c286_100_51
  | _ => entry 8931 c311_112_54 c286_100_51
private def pr25_12_3i : List AQInterval := [⟨0, 351, 3, 3245182, 3832021, 0, 0, 0⟩, ⟨1, 377, 3, 3832022, 4377107, 0, 0, 0⟩, ⟨2, 271, 2, 4377108, 6084622, 129452994370, 126772621986, 0⟩, ⟨3, 227, 0, 6084623, 8400000, 826403716977, 826132768286, 0⟩]
private theorem pr25_12_3ok : Graded 25 12 3 :=
  ⟨4, pr25_12_3, pr25_12_3i, by decide +kernel⟩

private def pr26_12_3 : Nat → Ticket 26 12 3
  | 0 => entry 594 c450_144_69 c424_132_66
  | 1 => entry 4059 c412_123_60 c386_111_57
  | 2 => entry 6634 c439_144_69 c413_132_66
  | _ => entry 10144 c450_144_69 c424_132_66
private def pr26_12_3i : List AQInterval := [⟨0, 411, 4, 3376253, 3810453, 0, 0, 0⟩, ⟨1, 362, 3, 3810454, 4516904, 15567790962, 11957630292, 0⟩, ⟨2, 394, 3, 4516905, 5949291, 163355169908, 157968773103, 0⟩, ⟨3, 396, 2, 5949292, 8400000, 725297527829, 720996485868, 0⟩]
private theorem pr26_12_3ok : Graded 26 12 3 :=
  ⟨4, pr26_12_3, pr26_12_3i, by decide +kernel⟩

private def pr27_12_3 : Nat → Ticket 27 12 3
  | 0 => entry 514 c391_123_60 c364_111_57
  | 1 => entry 4059 c412_123_60 c385_111_57
  | _ => entry 6763 c450_144_69 c423_132_66
private def pr27_12_3i : List AQInterval := [⟨0, 350, 3, 3507324, 3982297, 127086336779, 121756043701, 0⟩, ⟨1, 365, 3, 3982298, 4687960, 0, 0, 0⟩, ⟨2, 405, 3, 4687961, 6177135, 142308130279, 136751923252, 0⟩, ⟨2, 400, 2, 6177136, 8400000, 703692192205, 699271970744, 0⟩]
private theorem pr27_12_3ok : Graded 27 12 3 :=
  ⟨3, pr27_12_3, pr27_12_3i, by decide +kernel⟩

private def pr28_12_3 : Nat → Ticket 28 12 3
  | 0 => entry 514 c391_123_60 c363_111_57
  | 1 => entry 4059 c412_123_60 c384_111_57
  | 2 => entry 6763 c450_144_69 c422_132_66
  | _ => entry 10144 c450_144_69 c422_132_66
private def pr28_12_3i : List AQInterval := [⟨0, 352, 3, 3638395, 4147212, 79999592123, 75611981480, 0⟩, ⟨1, 368, 3, 4147213, 4840362, 0, 0, 0⟩, ⟨2, 408, 3, 4840363, 6375028, 87832871833, 82335463301, 0⟩, ⟨3, 402, 2, 6375029, 8400000, 601094882163, 597617272349, 0⟩]
private theorem pr28_12_3ok : Graded 28 12 3 :=
  ⟨4, pr28_12_3, pr28_12_3i, by decide +kernel⟩

private def pr29_12_3 : Nat → Ticket 29 12 3
  | 0 => entry 523 c400_123_60 c371_111_57
  | 1 => entry 4961 c417_123_60 c388_111_57
  | 2 => entry 7440 c342_123_60 c313_111_57
  | _ => entry 9820 c342_123_60 c313_111_57
private def pr29_12_3i : List AQInterval := [⟨0, 362, 3, 3769466, 4356294, 71483572068, 67162971043, 0⟩, ⟨1, 374, 3, 4356295, 5091178, 0, 0, 0⟩, ⟨2, 302, 2, 5091179, 7301225, 159408266118, 157041022018, 0⟩, ⟨3, 251, 0, 7301226, 8400000, 0, 0, 0⟩]
private theorem pr29_12_3ok : Graded 29 12 3 :=
  ⟨4, pr29_12_3, pr29_12_3i, by decide +kernel⟩

private def pr30_12_3 : Nat → Ticket 30 12 3
  | 0 => entry 523 c400_123_60 c370_111_57
  | 1 => entry 3993 c450_123_60 c420_111_57
  | 2 => entry 7440 c342_123_60 c312_111_57
  | _ => entry 9820 c342_123_60 c312_111_57
private def pr30_12_3i : List AQInterval := [⟨0, 364, 3, 3900537, 4489911, 36040802261, 32319511323, 0⟩, ⟨1, 402, 3, 4489912, 5167348, 0, 0, 0⟩, ⟨2, 303, 2, 5167349, 7374685, 150533007141, 148066762317, 0⟩, ⟨3, 251, 0, 7374686, 8400000, 0, 0, 0⟩]
private theorem pr30_12_3ok : Graded 30 12 3 :=
  ⟨4, pr30_12_3, pr30_12_3i, by decide +kernel⟩

private def pr31_12_3 : Nat → Ticket 31 12 3
  | 0 => entry 523 c400_123_60 c369_111_57
  | 1 => entry 3993 c450_123_60 c419_111_57
  | 2 => entry 7440 c342_123_60 c311_111_57
  | _ => entry 9820 c342_123_60 c311_111_57
private def pr31_12_3i : List AQInterval := [⟨0, 366, 3, 4031608, 4612852, 4471233515, 1224382051, 0⟩, ⟨1, 404, 3, 4612853, 5249253, 0, 0, 0⟩, ⟨2, 304, 2, 5249254, 7461306, 136876513841, 134667470673, 0⟩, ⟨3, 251, 0, 7461307, 8400000, 0, 0, 0⟩]
private theorem pr31_12_3ok : Graded 31 12 3 :=
  ⟨4, pr31_12_3, pr31_12_3i, by decide +kernel⟩

private def pr32_12_3 : Nat → Ticket 32 12 3
  | 0 => entry 523 c400_123_60 c368_111_57
  | 1 => entry 5153 c437_123_60 c405_111_57
  | 2 => entry 7440 c342_123_60 c310_111_57
  | _ => entry 9820 c342_123_60 c310_111_57
private def pr32_12_3i : List AQInterval := [⟨0, 368, 3, 4162679, 4707856, 0, 0, 0⟩, ⟨1, 394, 3, 4707857, 5344583, 0, 0, 0⟩, ⟨2, 305, 2, 5344584, 7574493, 113568481881, 111551984704, 0⟩, ⟨3, 251, 0, 7574494, 8400000, 289810433828, 289702489037, 0⟩]
private theorem pr32_12_3ok : Graded 32 12 3 :=
  ⟨4, pr32_12_3, pr32_12_3i, by decide +kernel⟩

private def pr33_12_3 : Nat → Ticket 33 12 3
  | 0 => entry 535 c412_123_60 c379_111_57
  | 1 => entry 4423 c439_144_69 c406_132_66
  | 2 => entry 6763 c450_144_69 c417_132_66
  | _ => entry 10144 c450_144_69 c417_132_66
private def pr33_12_3i : List AQInterval := [⟨0, 379, 3, 4293750, 4826846, 0, 0, 0⟩, ⟨1, 399, 3, 4826847, 5677180, 153636589879, 146794161925, 0⟩, ⟨2, 423, 3, 5677181, 7151874, 0, 0, 0⟩, ⟨3, 365, 1, 7151875, 8400000, 1403823645000, 1400874753700, 0⟩]
private theorem pr33_12_3ok : Graded 33 12 3 :=
  ⟨4, pr33_12_3, pr33_12_3i, by decide +kernel⟩

private def pr34_12_3 : Nat → Ticket 34 12 3
  | 0 => entry 535 c412_123_60 c378_111_57
  | 1 => entry 4423 c439_144_69 c405_132_66
  | 2 => entry 6763 c450_144_69 c416_132_66
  | _ => entry 10144 c450_144_69 c416_132_66
private def pr34_12_3i : List AQInterval := [⟨0, 382, 3, 4424821, 4944544, 0, 0, 0⟩, ⟨1, 401, 3, 4944545, 5822126, 99412038578, 93507907809, 0⟩, ⟨2, 425, 3, 5822127, 7227988, 0, 0, 0⟩, ⟨3, 411, 2, 7227989, 8400000, 375471372955, 372114542926, 0⟩]
private theorem pr34_12_3ok : Graded 34 12 3 :=
  ⟨4, pr34_12_3, pr34_12_3i, by decide +kernel⟩

private def pr35_12_3 : Nat → Ticket 35 12 3
  | 0 => entry 540 c417_123_60 c382_111_57
  | 1 => entry 3993 c450_123_60 c415_111_57
  | 2 => entry 5637 c342_123_60 c307_111_57
  | _ => entry 7440 c342_123_60 c307_111_57
private def pr35_12_3i : List AQInterval := [⟨0, 387, 3, 4555892, 5001044, 0, 0, 0⟩, ⟨1, 410, 3, 5001045, 5392452, 0, 0, 0⟩, ⟨2, 306, 2, 5392453, 6879662, 192132044744, 186968351835, 0⟩, ⟨3, 327, 2, 6879663, 8400000, 0, 0, 0⟩]
private theorem pr35_12_3ok : Graded 35 12 3 :=
  ⟨4, pr35_12_3, pr35_12_3i, by decide +kernel⟩

private def pr36_12_3 : Nat → Ticket 36 12 3
  | 0 => entry 541 c406_135_66 c370_123_63
  | 1 => entry 5163 c427_135_66 c391_123_63
  | 2 => entry 6197 c375_135_66 c339_123_63
  | _ => entry 10797 c375_135_66 c339_123_63
private def pr36_12_3i : List AQInterval := [⟨0, 381, 3, 4686963, 5294382, 8084582690, 4187248303, 0⟩, ⟨1, 397, 3, 5294383, 6044424, 0, 0, 0⟩, ⟨2, 339, 2, 6044425, 8258477, 236252588257, 232731812449, 0⟩, ⟨3, 276, 0, 8258478, 8400000, 562994664819, 562761904258, 0⟩]
private theorem pr36_12_3ok : Graded 36 12 3 :=
  ⟨4, pr36_12_3, pr36_12_3i, by decide +kernel⟩

private def pr37_12_3 : Nat → Ticket 37 12 3
  | 0 => entry 562 c427_135_66 c390_123_63
  | 1 => entry 4081 c450_135_66 c413_123_63
  | _ => entry 6197 c375_135_66 c338_123_63
private def pr37_12_3i : List AQInterval := [⟨0, 399, 3, 4818034, 5435854, 55811346750, 50974660760, 0⟩, ⟨1, 418, 3, 5435855, 6159261, 0, 0, 0⟩, ⟨2, 341, 2, 6159262, 8400000, 216873253387, 213653648621, 0⟩]
private theorem pr37_12_3ok : Graded 37 12 3 :=
  ⟨3, pr37_12_3, pr37_12_3i, by decide +kernel⟩

private def pr38_12_3 : Nat → Ticket 38 12 3
  | 0 => entry 571 c427_144_69 c389_132_66
  | 1 => entry 4363 c345_112_54 c307_100_51
  | _ => entry 5890 c345_112_54 c307_100_51
private def pr38_12_3i : List AQInterval := [⟨0, 401, 3, 4949105, 5542310, 185994459082, 177966593194, 0⟩, ⟨1, 309, 2, 5542311, 6636148, 70003654134, 68251201983, 0⟩, ⟨2, 324, 2, 6636149, 8400000, 0, 0, 0⟩]
private theorem pr38_12_3ok : Graded 38 12 3 :=
  ⟨3, pr38_12_3, pr38_12_3i, by decide +kernel⟩

private def pr39_12_3 : Nat → Ticket 39 12 3
  | 0 => entry 562 c427_135_66 c388_123_63
  | 1 => entry 5277 c439_135_66 c400_123_63
  | _ => entry 6197 c375_135_66 c336_123_63
private def pr39_12_3i : List AQInterval := [⟨0, 404, 3, 5080176, 5721743, 0, 0, 0⟩, ⟨1, 413, 3, 5721744, 6370817, 0, 0, 0⟩, ⟨2, 343, 2, 6370818, 8400000, 136929477700, 134082219093, 0⟩]
private theorem pr39_12_3ok : Graded 39 12 3 :=
  ⟨3, pr39_12_3, pr39_12_3i, by decide +kernel⟩

private def pr40_12_3 : Nat → Ticket 40 12 3
  | 0 => entry 594 c450_144_69 c410_132_66
  | 1 => entry 4139 c450_144_69 c410_132_66
  | _ => entry 6284 c395_123_60 c355_111_57
private def pr40_12_3i : List AQInterval := [⟨0, 422, 3, 5211247, 5755659, 227526044778, 215259980218, 0⟩, ⟨1, 423, 3, 5755660, 6567589, 0, 0, 0⟩, ⟨2, 360, 2, 6567590, 8400000, 142644104063, 139576731118, 0⟩]
private theorem pr40_12_3ok : Graded 40 12 3 :=
  ⟨3, pr40_12_3, pr40_12_3i, by decide +kernel⟩

private def pr41_12_3 : Nat → Ticket 41 12 3
  | 0 => entry 594 c450_144_69 c409_132_66
  | 1 => entry 4139 c450_144_69 c409_132_66
  | _ => entry 4761 c395_123_60 c354_111_57
private def pr41_12_3i : List AQInterval := [⟨0, 425, 3, 5342318, 5994560, 154830888477, 145593445183, 0⟩, ⟨1, 427, 3, 5994561, 6759107, 0, 0, 0⟩, ⟨2, 365, 2, 6759108, 8400000, 189330306742, 183938037830, 0⟩]
private theorem pr41_12_3ok : Graded 41 12 3 :=
  ⟨3, pr41_12_3, pr41_12_3i, by decide +kernel⟩

private def pr42_12_3 : Nat → Ticket 42 12 3
  | 0 => entry 594 c450_144_69 c408_132_66
  | 1 => entry 4139 c450_144_69 c408_132_66
  | _ => entry 4761 c395_123_60 c353_111_57
private def pr42_12_3i : List AQInterval := [⟨0, 427, 3, 5473389, 6162776, 85488776420, 79820128091, 0⟩, ⟨1, 430, 3, 6162777, 6887940, 0, 0, 0⟩, ⟨2, 366, 2, 6887941, 8400000, 124543783479, 121667915259, 0⟩]
private theorem pr42_12_3ok : Graded 42 12 3 :=
  ⟨3, pr42_12_3, pr42_12_3i, by decide +kernel⟩

private def pr43_12_3 : Nat → Ticket 43 12 3
  | 0 => entry 594 c450_144_69 c407_132_66
  | 1 => entry 4139 c450_144_69 c407_132_66
  | _ => entry 4761 c395_123_60 c352_111_57
private def pr43_12_3i : List AQInterval := [⟨0, 429, 3, 5604460, 6303797, 30649204852, 25649216650, 0⟩, ⟨1, 433, 3, 6303798, 7006212, 0, 0, 0⟩, ⟨2, 368, 2, 7006213, 8400000, 122116532332, 119058201062, 0⟩]
private theorem pr43_12_3ok : Graded 43 12 3 :=
  ⟨3, pr43_12_3, pr43_12_3i, by decide +kernel⟩

private def pr44_12_3 : Nat → Ticket 44 12 3
  | 0 => entry 594 c450_144_69 c406_132_66
  | 1 => entry 4139 c450_144_69 c406_132_66
  | _ => entry 4761 c395_123_60 c351_111_57
private def pr44_12_3i : List AQInterval := [⟨0, 432, 3, 5735531, 6473040, 0, 0, 0⟩, ⟨1, 436, 3, 6473041, 7111923, 0, 0, 0⟩, ⟨2, 369, 2, 7111924, 8400000, 91463418855, 88735295005, 0⟩]
private theorem pr44_12_3ok : Graded 44 12 3 :=
  ⟨3, pr44_12_3, pr44_12_3i, by decide +kernel⟩

private def pr45_12_3 : Nat → Ticket 45 12 3
  | 0 => entry 594 c450_144_69 c405_132_66
  | 1 => entry 4139 c450_144_69 c405_132_66
  | _ => entry 3607 c395_123_60 c350_111_57
private def pr45_12_3i : List AQInterval := [⟨0, 434, 3, 5866602, 6562622, 0, 0, 0⟩, ⟨1, 437, 3, 6562623, 7124965, 0, 0, 0⟩, ⟨2, 369, 2, 7124966, 8400000, 97598030081, 94853440724, 0⟩]
private theorem pr45_12_3ok : Graded 45 12 3 :=
  ⟨3, pr45_12_3, pr45_12_3i, by decide +kernel⟩

private def pr46_12_3 : Nat → Ticket 46 12 3
  | 0 => entry 433 c321_112_54 c275_100_51
  | _ => entry 5772 c364_112_54 c318_100_51
private def pr46_12_3i : List AQInterval := [⟨0, 308, 2, 5997673, 6965314, 5359135809, 3962009583, 0⟩, ⟨1, 340, 2, 6965315, 8400000, 0, 0, 0⟩]
private theorem pr46_12_3ok : Graded 46 12 3 :=
  ⟨2, pr46_12_3, pr46_12_3i, by decide +kernel⟩

private def pr47_12_3 : Nat → Ticket 47 12 3
  | 0 => entry 465 c342_123_60 c295_111_57
  | _ => entry 5637 c342_123_60 c295_111_57
private def pr47_12_3i : List AQInterval := [⟨0, 323, 2, 6128744, 6992151, 132661016585, 127220221936, 0⟩, ⟨1, 324, 2, 6992152, 8400000, 0, 0, 0⟩]
private theorem pr47_12_3ok : Graded 47 12 3 :=
  ⟨2, pr47_12_3, pr47_12_3i, by decide +kernel⟩

private def pr48_12_3 : Nat → Ticket 48 12 3
  | 0 => entry 457 c345_112_54 c297_100_51
  | _ => entry 4473 c395_123_60 c347_111_57
private def pr48_12_3i : List AQInterval := [⟨0, 327, 2, 6259815, 7023824, 55810463779, 52803987726, 0⟩, ⟨1, 363, 2, 7023825, 8400000, 69554349757, 67159084276, 0⟩]
private theorem pr48_12_3ok : Graded 48 12 3 :=
  ⟨2, pr48_12_3, pr48_12_3i, by decide +kernel⟩

private def pr49_12_3 : Nat → Ticket 49 12 3
  | 0 => entry 449 c337_112_54 c288_100_51
  | _ => entry 5559 c346_112_54 c297_100_51
private def pr49_12_3i : List AQInterval := [⟨0, 324, 2, 6390886, 7339782, 1245624836, 0, 0⟩, ⟨1, 332, 2, 7339783, 8400000, 0, 0, 0⟩]
private theorem pr49_12_3ok : Graded 49 12 3 :=
  ⟨2, pr49_12_3, pr49_12_3i, by decide +kernel⟩

private def pr50_12_3 : Nat → Ticket 50 12 3
  | 0 => entry 3552 c356_112_54 c306_100_51
  | _ => entry 2601 c391_123_60 c341_111_57
private def pr50_12_3i : List AQInterval := [⟨0, 329, 2, 6521957, 7271949, 14061182185, 12206531463, 0⟩, ⟨1, 368, 2, 7271950, 8400000, 92600765344, 89649637220, 0⟩]
private theorem pr50_12_3ok : Graded 50 12 3 :=
  ⟨2, pr50_12_3, pr50_12_3i, by decide +kernel⟩

private def pr51_12_3 : Nat → Ticket 51 12 3
  | _ => entry 2695 c375_135_66 c324_123_63
private def pr51_12_3i : List AQInterval := [⟨0, 345, 2, 6653028, 7505970, 218936129251, 211742465815, 0⟩, ⟨0, 359, 2, 7505971, 8400000, 0, 0, 0⟩]
private theorem pr51_12_3ok : Graded 51 12 3 :=
  ⟨1, pr51_12_3, pr51_12_3i, by decide +kernel⟩

private def pr52_12_3 : Nat → Ticket 52 12 3
  | _ => entry 2695 c375_135_66 c323_123_63
private def pr52_12_3i : List AQInterval := [⟨0, 346, 2, 6784099, 7751841, 138745243064, 135231814411, 0⟩, ⟨0, 362, 2, 7751842, 8400000, 0, 0, 0⟩]
private theorem pr52_12_3ok : Graded 52 12 3 :=
  ⟨1, pr52_12_3, pr52_12_3i, by decide +kernel⟩

private def pr53_12_3 : Nat → Ticket 53 12 3
  | 0 => entry 457 c345_112_54 c292_100_51
  | _ => entry 2193 c395_123_60 c342_111_57
private def pr53_12_3i : List AQInterval := [⟨0, 335, 2, 6915170, 7660955, 0, 0, 0⟩, ⟨1, 375, 2, 7660956, 8400000, 24685042677, 22361736064, 0⟩]
private theorem pr53_12_3ok : Graded 53 12 3 :=
  ⟨2, pr53_12_3, pr53_12_3i, by decide +kernel⟩

private def pr54_12_3 : Nat → Ticket 54 12 3
  | 0 => entry 457 c345_112_54 c291_100_51
  | _ => entry 1714 c395_123_60 c341_111_57
private def pr54_12_3i : List AQInterval := [⟨0, 336, 2, 7046241, 7701852, 0, 0, 0⟩, ⟨1, 376, 2, 7701853, 8400000, 34367782466, 32013333704, 0⟩]
private theorem pr54_12_3ok : Graded 54 12 3 :=
  ⟨2, pr54_12_3, pr54_12_3i, by decide +kernel⟩

private def pr55_12_3 : Nat → Ticket 55 12 3
  | _ => entry 510 c375_135_66 c320_123_63
private def pr55_12_3i : List AQInterval := [⟨0, 358, 2, 7177312, 8400000, 65150260532, 62477437159, 0⟩]
private theorem pr55_12_3ok : Graded 55 12 3 :=
  ⟨1, pr55_12_3, pr55_12_3i, by decide +kernel⟩

private def pr56_12_3 : Nat → Ticket 56 12 3
  | _ => entry 486 c363_123_60 c307_111_57
private def pr56_12_3i : List AQInterval := [⟨0, 353, 2, 7308383, 8400000, 0, 0, 0⟩]
private theorem pr56_12_3ok : Graded 56 12 3 :=
  ⟨1, pr56_12_3, pr56_12_3i, by decide +kernel⟩

private def pr57_12_3 : Nat → Ticket 57 12 3
  | _ => entry 498 c375_123_60 c318_111_57
private def pr57_12_3i : List AQInterval := [⟨0, 361, 2, 7439454, 8400000, 0, 0, 0⟩]
private theorem pr57_12_3ok : Graded 57 12 3 :=
  ⟨1, pr57_12_3, pr57_12_3i, by decide +kernel⟩

private def pr58_12_3 : Nat → Ticket 58 12 3
  | _ => entry 476 c353_123_60 c295_111_57
private def pr58_12_3i : List AQInterval := [⟨0, 347, 2, 7570525, 8400000, 0, 0, 0⟩]
private theorem pr58_12_3ok : Graded 58 12 3 :=
  ⟨1, pr58_12_3, pr58_12_3i, by decide +kernel⟩

private def pr59_12_3 : Nat → Ticket 59 12 3
  | _ => entry 514 c391_123_60 c332_111_57
private def pr59_12_3i : List AQInterval := [⟨0, 373, 2, 7701596, 8400000, 17840809542, 15734936183, 0⟩]
private theorem pr59_12_3ok : Graded 59 12 3 :=
  ⟨1, pr59_12_3, pr59_12_3i, by decide +kernel⟩

private def pr60_12_3 : Nat → Ticket 60 12 3
  | _ => entry 514 c391_123_60 c331_111_57
private def pr60_12_3i : List AQInterval := [⟨0, 374, 2, 7832667, 8400000, 0, 0, 0⟩]
private theorem pr60_12_3ok : Graded 60 12 3 :=
  ⟨1, pr60_12_3, pr60_12_3i, by decide +kernel⟩

theorem group_12_3 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 12 3) : Graded d 12 3 := by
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
  | 9 => exact pr9_12_3ok
  | 10 => exact pr10_12_3ok
  | 11 => exact pr11_12_3ok
  | 12 => exact pr12_12_3ok
  | 13 => exact pr13_12_3ok
  | 14 => exact pr14_12_3ok
  | 15 => exact pr15_12_3ok
  | 16 => exact pr16_12_3ok
  | 17 => exact pr17_12_3ok
  | 18 => exact pr18_12_3ok
  | 19 => exact pr19_12_3ok
  | 20 => exact pr20_12_3ok
  | 21 => exact pr21_12_3ok
  | 22 => exact pr22_12_3ok
  | 23 => exact pr23_12_3ok
  | 24 => exact pr24_12_3ok
  | 25 => exact pr25_12_3ok
  | 26 => exact pr26_12_3ok
  | 27 => exact pr27_12_3ok
  | 28 => exact pr28_12_3ok
  | 29 => exact pr29_12_3ok
  | 30 => exact pr30_12_3ok
  | 31 => exact pr31_12_3ok
  | 32 => exact pr32_12_3ok
  | 33 => exact pr33_12_3ok
  | 34 => exact pr34_12_3ok
  | 35 => exact pr35_12_3ok
  | 36 => exact pr36_12_3ok
  | 37 => exact pr37_12_3ok
  | 38 => exact pr38_12_3ok
  | 39 => exact pr39_12_3ok
  | 40 => exact pr40_12_3ok
  | 41 => exact pr41_12_3ok
  | 42 => exact pr42_12_3ok
  | 43 => exact pr43_12_3ok
  | 44 => exact pr44_12_3ok
  | 45 => exact pr45_12_3ok
  | 46 => exact pr46_12_3ok
  | 47 => exact pr47_12_3ok
  | 48 => exact pr48_12_3ok
  | 49 => exact pr49_12_3ok
  | 50 => exact pr50_12_3ok
  | 51 => exact pr51_12_3ok
  | 52 => exact pr52_12_3ok
  | 53 => exact pr53_12_3ok
  | 54 => exact pr54_12_3ok
  | 55 => exact pr55_12_3ok
  | 56 => exact pr56_12_3ok
  | 57 => exact pr57_12_3ok
  | 58 => exact pr58_12_3ok
  | 59 => exact pr59_12_3ok
  | 60 => exact pr60_12_3ok
  | _ + 61 => omega

end
end Koala7049
