import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_12_4 : Nat → Ticket 8 12 4
  | 0 => entry 543 c431_112_54 c423_100_50
  | 1 => entry 4994 c431_112_54 c423_100_50
  | 2 => entry 6592 c431_112_54 c423_100_50
  | _ => entry 6766 c311_112_54 c303_100_50
private def pr8_12_4i : List AQInterval := [⟨0, 345, 4, 1016912, 1636411, 0, 0, 0⟩, ⟨1, 349, 4, 1636412, 2067572, 0, 0, 0⟩, ⟨2, 347, 3, 2067573, 3358306, 182070885721, 180079971079, 0⟩, ⟨3, 228, 0, 3358307, 8400000, 977912550000, 977580059733, 0⟩]
private theorem pr8_12_4ok : Graded 8 12 4 :=
  ⟨4, pr8_12_4, pr8_12_4i, by decide +kernel⟩

private def pr9_12_4 : Nat → Ticket 9 12 4
  | 0 => entry 573 c450_123_60 c441_111_56
  | 1 => entry 5270 c450_123_60 c441_111_56
  | 2 => entry 6956 c450_123_60 c441_111_56
  | 3 => entry 7440 c342_123_60 c333_111_56
  | _ => entry 7156 c450_123_60 c441_111_56
private def pr9_12_4i : List AQInterval := [⟨0, 362, 4, 1147983, 1828103, 40594555456, 37349161276, 0⟩, ⟨1, 367, 4, 1828104, 2525102, 0, 0, 0⟩, ⟨4, 368, 3, 2525103, 3955641, 323958584161, 321438781057, 0⟩, ⟨3, 251, 0, 3955642, 8400000, 0, 0, 0⟩]
private theorem pr9_12_4ok : Graded 9 12 4 :=
  ⟨5, pr9_12_4, pr9_12_4i, by decide +kernel⟩

private def pr10_12_4 : Nat → Ticket 10 12 4
  | 0 => entry 573 c450_123_60 c440_111_56
  | 1 => entry 5270 c450_123_60 c440_111_56
  | 2 => entry 8054 c380_123_60 c370_111_56
  | _ => entry 7440 c342_123_60 c332_111_56
private def pr10_12_4i : List AQInterval := [⟨0, 365, 4, 1279054, 1955941, 43019708608, 39736058308, 0⟩, ⟨1, 370, 4, 1955942, 2623069, 0, 0, 0⟩, ⟨2, 318, 3, 2623070, 4142994, 162817355061, 160848440085, 0⟩, ⟨3, 251, 0, 4142995, 8400000, 0, 0, 0⟩]
private theorem pr10_12_4ok : Graded 10 12 4 :=
  ⟨4, pr10_12_4, pr10_12_4i, by decide +kernel⟩

private def pr11_12_4 : Nat → Ticket 11 12 4
  | 0 => entry 573 c450_123_60 c439_111_56
  | 1 => entry 3993 c450_123_60 c439_111_56
  | 2 => entry 6548 c417_123_60 c406_111_56
  | 3 => entry 7440 c342_123_60 c331_111_56
  | _ => entry 7048 c417_123_60 c406_111_56
private def pr11_12_4i : List AQInterval := [⟨0, 368, 4, 1410125, 2082817, 4705324224, 1447178004, 0⟩, ⟨1, 375, 4, 2082818, 2668845, 0, 0, 0⟩, ⟨4, 347, 3, 2668846, 3997297, 271892230133, 269586661301, 0⟩, ⟨3, 252, 0, 3997298, 8400000, 1308790200000, 1308345211332, 0⟩]
private theorem pr11_12_4ok : Graded 11 12 4 :=
  ⟨5, pr11_12_4, pr11_12_4i, by decide +kernel⟩

private def pr12_12_4 : Nat → Ticket 12 12 4
  | 0 => entry 573 c450_123_60 c438_111_56
  | 1 => entry 5153 c437_123_60 c425_111_56
  | 2 => entry 6548 c417_123_60 c405_111_56
  | 3 => entry 7440 c342_123_60 c330_111_56
  | _ => entry 6748 c417_123_60 c405_111_56
private def pr12_12_4i : List AQInterval := [⟨0, 371, 4, 1541196, 2201203, 0, 0, 0⟩, ⟨1, 366, 4, 2201204, 2748523, 0, 0, 0⟩, ⟨4, 348, 3, 2748524, 4063949, 236886653540, 234611689604, 0⟩, ⟨3, 252, 0, 4063950, 8400000, 1308738500000, 1308293528910, 0⟩]
private theorem pr12_12_4ok : Graded 12 12 4 :=
  ⟨5, pr12_12_4, pr12_12_4i, by decide +kernel⟩

private def pr13_12_4 : Nat → Ticket 13 12 4
  | 0 => entry 573 c450_123_60 c437_111_56
  | 1 => entry 3993 c450_123_60 c437_111_56
  | 2 => entry 6548 c417_123_60 c404_111_56
  | 3 => entry 9820 c342_123_60 c329_111_56
  | _ => entry 6748 c417_123_60 c404_111_56
private def pr13_12_4i : List AQInterval := [⟨0, 374, 4, 1672267, 2312360, 0, 0, 0⟩, ⟨1, 380, 4, 2312361, 2801426, 0, 0, 0⟩, ⟨4, 348, 3, 2801427, 4065781, 199427688673, 197193531265, 0⟩, ⟨3, 246, 0, 4065782, 8400000, 1263909900000, 1263480170634, 0⟩]
private theorem pr13_12_4ok : Graded 13 12 4 :=
  ⟨5, pr13_12_4, pr13_12_4i, by decide +kernel⟩

private def pr14_12_4 : Nat → Ticket 14 12 4
  | 0 => entry 573 c450_123_60 c436_111_56
  | 1 => entry 3993 c450_123_60 c436_111_56
  | 2 => entry 6801 c437_123_60 c423_111_56
  | 3 => entry 9820 c342_123_60 c328_111_56
  | _ => entry 7001 c437_123_60 c423_111_56
private def pr14_12_4i : List AQInterval := [⟨0, 377, 4, 1803338, 2416365, 0, 0, 0⟩, ⟨1, 382, 4, 2416366, 2843071, 0, 0, 0⟩, ⟨4, 363, 3, 2843072, 4056253, 274101077857, 271673089441, 0⟩, ⟨3, 268, 1, 4056254, 8400000, 830475180927, 829618279794, 0⟩]
private theorem pr14_12_4ok : Graded 14 12 4 :=
  ⟨5, pr14_12_4, pr14_12_4i, by decide +kernel⟩

private def pr15_12_4 : Nat → Ticket 15 12 4
  | 0 => entry 585 c450_135_66 c435_123_62
  | 1 => entry 4081 c450_135_66 c435_123_62
  | 2 => entry 5386 c450_135_66 c435_123_62
  | 3 => entry 8995 c427_135_66 c412_123_62
  | _ => entry 10797 c375_135_66 c360_123_62
private def pr15_12_4i : List AQInterval := [⟨0, 380, 4, 1934409, 2517295, 125454591596, 121530070587, 0⟩, ⟨1, 384, 4, 2517296, 3105224, 0, 0, 0⟩, ⟨2, 398, 4, 3105225, 3785716, 0, 0, 0⟩, ⟨3, 373, 3, 3785717, 5820525, 74475363150, 71903746494, 0⟩, ⟨4, 276, 0, 5820526, 8400000, 0, 0, 0⟩]
private theorem pr15_12_4ok : Graded 15 12 4 :=
  ⟨5, pr15_12_4, pr15_12_4i, by decide +kernel⟩

private def pr16_12_4 : Nat → Ticket 16 12 4
  | 0 => entry 585 c450_135_66 c434_123_62
  | 1 => entry 4081 c450_135_66 c434_123_62
  | 2 => entry 6965 c439_135_66 c423_123_62
  | 3 => entry 8842 c417_135_66 c401_123_62
  | _ => entry 10797 c375_135_66 c359_123_62
private def pr16_12_4i : List AQInterval := [⟨0, 383, 4, 2065480, 2655479, 77531060260, 73637745794, 0⟩, ⟨1, 387, 4, 2655480, 3213858, 0, 0, 0⟩, ⟨2, 390, 4, 3213859, 3885797, 0, 0, 0⟩, ⟨3, 367, 3, 3885798, 5840191, 52686247621, 50189532421, 0⟩, ⟨4, 276, 0, 5840192, 8400000, 0, 0, 0⟩]
private theorem pr16_12_4ok : Graded 16 12 4 :=
  ⟨5, pr16_12_4, pr16_12_4i, by decide +kernel⟩

private def pr17_12_4 : Nat → Ticket 17 12 4
  | 0 => entry 573 c450_123_60 c433_111_56
  | 1 => entry 3993 c450_123_60 c433_111_56
  | 2 => entry 4810 c400_123_60 c383_111_56
  | 3 => entry 6801 c437_123_60 c420_111_56
  | 4 => entry 9820 c342_123_60 c325_111_56
  | _ => entry 6310 c400_123_60 c383_111_56
private def pr17_12_4i : List AQInterval := [⟨0, 386, 4, 2196551, 2681261, 0, 0, 0⟩, ⟨1, 387, 4, 2681262, 2899668, 0, 0, 0⟩, ⟨5, 336, 3, 2899669, 3594735, 245064759164, 242871408284, 0⟩, ⟨3, 378, 3, 3594736, 5101540, 49177948129, 46882580929, 0⟩, ⟨4, 251, 0, 5101541, 8400000, 0, 0, 0⟩]
private theorem pr17_12_4ok : Graded 17 12 4 :=
  ⟨6, pr17_12_4, pr17_12_4i, by decide +kernel⟩

private def pr18_12_4 : Nat → Ticket 18 12 4
  | 0 => entry 492 c380_112_54 c362_100_50
  | 1 => entry 4994 c431_112_54 c413_100_50
  | 2 => entry 8180 c398_112_54 c380_100_50
  | 3 => entry 8931 c311_112_54 c293_100_50
  | _ => entry 1992 c380_112_54 c362_100_50
private def pr18_12_4i : List AQInterval := [⟨4, 322, 3, 2327622, 2860350, 173025950450, 171209680429, 0⟩, ⟨1, 360, 3, 2860351, 3697853, 85845425985, 83879449731, 0⟩, ⟨2, 349, 3, 3697854, 4925103, 0, 0, 0⟩, ⟨3, 226, 0, 4925104, 8400000, 910697850000, 910388212731, 0⟩]
private theorem pr18_12_4ok : Graded 18 12 4 :=
  ⟨5, pr18_12_4, pr18_12_4i, by decide +kernel⟩

private def pr19_12_4 : Nat → Ticket 19 12 4
  | 0 => entry 492 c380_112_54 c361_100_50
  | 1 => entry 4521 c380_112_54 c361_100_50
  | 2 => entry 6592 c431_112_54 c412_100_50
  | _ => entry 8931 c311_112_54 c292_100_50
private def pr19_12_4i : List AQInterval := [⟨0, 327, 3, 2458693, 3053601, 152094481236, 150269975922, 0⟩, ⟨1, 327, 3, 3053602, 3841824, 0, 0, 0⟩, ⟨2, 378, 3, 3841825, 4976781, 0, 0, 0⟩, ⟨3, 223, 0, 4976782, 8400000, 892389000000, 892085587740, 0⟩]
private theorem pr19_12_4ok : Graded 19 12 4 :=
  ⟨4, pr19_12_4, pr19_12_4i, by decide +kernel⟩

private def pr20_12_4 : Nat → Ticket 20 12 4
  | 0 => entry 510 c398_112_54 c378_100_50
  | 1 => entry 4994 c431_112_54 c411_100_50
  | 2 => entry 6766 c311_112_54 c291_100_50
  | _ => entry 8931 c311_112_54 c291_100_50
private def pr20_12_4i : List AQInterval := [⟨0, 342, 3, 2589764, 3196517, 145537863821, 143621772332, 0⟩, ⟨1, 366, 3, 3196518, 4049717, 36946625985, 34997275323, 0⟩, ⟨3, 268, 2, 4049718, 5896547, 218064814761, 217123566394, 0⟩, ⟨3, 228, 0, 5896548, 8400000, 0, 0, 0⟩]
private theorem pr20_12_4ok : Graded 20 12 4 :=
  ⟨4, pr20_12_4, pr20_12_4i, by decide +kernel⟩

private def pr21_12_4 : Nat → Ticket 21 12 4
  | 0 => entry 510 c398_112_54 c377_100_50
  | 1 => entry 4994 c431_112_54 c410_100_50
  | 2 => entry 6766 c311_112_54 c290_100_50
  | _ => entry 8931 c311_112_54 c290_100_50
private def pr21_12_4i : List AQInterval := [⟨0, 344, 3, 2720835, 3329546, 119401173500, 117501702810, 0⟩, ⟨1, 368, 3, 3329547, 4139674, 10925085720, 8992360650, 0⟩, ⟨3, 269, 2, 4139675, 6017116, 196282671043, 195353847925, 0⟩, ⟨3, 228, 0, 6017117, 8400000, 0, 0, 0⟩]
private theorem pr21_12_4ok : Graded 21 12 4 :=
  ⟨4, pr21_12_4, pr21_12_4i, by decide +kernel⟩

private def pr22_12_4 : Nat → Ticket 22 12 4
  | 0 => entry 510 c398_112_54 c376_100_50
  | 1 => entry 4994 c431_112_54 c409_100_50
  | 2 => entry 6766 c311_112_54 c289_100_50
  | _ => entry 8931 c311_112_54 c289_100_50
private def pr22_12_4i : List AQInterval := [⟨0, 346, 3, 2851906, 3452954, 93280933190, 91398085695, 0⟩, ⟨1, 370, 3, 3452955, 4224614, 0, 0, 0⟩, ⟨3, 270, 2, 4224615, 6109603, 199572664761, 198637703725, 0⟩, ⟨3, 228, 0, 6109604, 8400000, 0, 0, 0⟩]
private theorem pr22_12_4ok : Graded 22 12 4 :=
  ⟨4, pr22_12_4, pr22_12_4i, by decide +kernel⟩

private def pr23_12_4 : Nat → Ticket 23 12 4
  | 0 => entry 510 c398_112_54 c375_100_50
  | 1 => entry 4994 c431_112_54 c408_100_50
  | 2 => entry 6926 c321_112_54 c298_100_50
  | _ => entry 8931 c311_112_54 c288_100_50
private def pr23_12_4i : List AQInterval := [⟨0, 348, 3, 2982977, 3620898, 67177142889, 65310920187, 0⟩, ⟨1, 373, 3, 3620899, 4359831, 0, 0, 0⟩, ⟨3, 274, 2, 4359832, 6351367, 188109352249, 187168291647, 0⟩, ⟨3, 228, 0, 6351368, 8400000, 0, 0, 0⟩]
private theorem pr23_12_4ok : Graded 23 12 4 :=
  ⟨4, pr23_12_4, pr23_12_4i, by decide +kernel⟩

private def pr24_12_4 : Nat → Ticket 24 12 4
  | 0 => entry 510 c398_112_54 c374_100_50
  | 1 => entry 4994 c431_112_54 c407_100_50
  | 2 => entry 6926 c321_112_54 c297_100_50
  | _ => entry 8931 c311_112_54 c287_100_50
private def pr24_12_4i : List AQInterval := [⟨0, 350, 3, 3114048, 3732305, 41089802596, 39240205486, 0⟩, ⟨1, 375, 3, 3732306, 4432163, 0, 0, 0⟩, ⟨3, 272, 2, 4432164, 6412829, 156071827342, 155161708015, 0⟩, ⟨3, 228, 0, 6412830, 8400000, 0, 0, 0⟩]
private theorem pr24_12_4ok : Graded 24 12 4 :=
  ⟨4, pr24_12_4, pr24_12_4i, by decide +kernel⟩

private def pr25_12_4 : Nat → Ticket 25 12 4
  | 0 => entry 510 c398_112_54 c373_100_50
  | 1 => entry 3784 c431_112_54 c406_100_50
  | 2 => entry 6766 c311_112_54 c286_100_50
  | _ => entry 8931 c311_112_54 c286_100_50
private def pr25_12_4i : List AQInterval := [⟨0, 352, 3, 3245119, 3832021, 15018912310, 13185940792, 0⟩, ⟨1, 378, 3, 3832022, 4377107, 0, 0, 0⟩, ⟨3, 271, 2, 4377108, 6084622, 177477971043, 176555541523, 0⟩, ⟨3, 227, 0, 6084623, 8400000, 874002600000, 873705439116, 0⟩]
private theorem pr25_12_4ok : Graded 25 12 4 :=
  ⟨4, pr25_12_4, pr25_12_4i, by decide +kernel⟩

private def pr26_12_4 : Nat → Ticket 26 12 4
  | 0 => entry 594 c450_144_69 c424_132_65
  | 1 => entry 4059 c412_123_60 c386_111_56
  | 2 => entry 6634 c439_144_69 c413_132_65
  | _ => entry 10144 c450_144_69 c424_132_65
private def pr26_12_4i : List AQInterval := [⟨0, 412, 4, 3376190, 3808189, 0, 0, 0⟩, ⟨1, 363, 3, 3808190, 4516063, 49450688693, 47267539445, 0⟩, ⟨3, 394, 3, 4516064, 5948977, 160252117491, 157175404995, 0⟩, ⟨3, 396, 2, 5948978, 8400000, 842538061828, 840063798528, 0⟩]
private theorem pr26_12_4ok : Graded 26 12 4 :=
  ⟨4, pr26_12_4, pr26_12_4i, by decide +kernel⟩

private def pr27_12_4 : Nat → Ticket 27 12 4
  | 0 => entry 514 c391_123_60 c364_111_56
  | 1 => entry 4059 c412_123_60 c385_111_56
  | 2 => entry 6763 c450_144_69 c423_132_65
  | _ => entry 2014 c391_123_60 c364_111_56
private def pr27_12_4i : List AQInterval := [⟨3, 350, 3, 3507261, 3982297, 168544002984, 166331781322, 0⟩, ⟨1, 366, 3, 3982298, 4687960, 19445888692, 17272941076, 0⟩, ⟨2, 407, 3, 4687961, 6177608, 222978110817, 219714938887, 0⟩, ⟨2, 400, 2, 6177609, 8400000, 825103390981, 822618398709, 0⟩]
private theorem pr27_12_4ok : Graded 27 12 4 :=
  ⟨4, pr27_12_4, pr27_12_4i, by decide +kernel⟩

private def pr28_12_4 : Nat → Ticket 28 12 4
  | 0 => entry 514 c391_123_60 c363_111_56
  | 1 => entry 4059 c412_123_60 c384_111_56
  | 2 => entry 6763 c450_144_69 c422_132_65
  | _ => entry 10144 c450_144_69 c422_132_65
private def pr28_12_4i : List AQInterval := [⟨0, 353, 3, 3638332, 4147212, 101296437292, 99134491106, 0⟩, ⟨1, 369, 3, 4147213, 4840362, 0, 0, 0⟩, ⟨2, 410, 3, 4840363, 6375482, 180790910817, 177542082534, 0⟩, ⟨3, 403, 2, 6375483, 8400000, 800604630584, 798119660684, 0⟩]
private theorem pr28_12_4ok : Graded 28 12 4 :=
  ⟨4, pr28_12_4, pr28_12_4i, by decide +kernel⟩

private def pr29_12_4 : Nat → Ticket 29 12 4
  | 0 => entry 523 c400_123_60 c371_111_56
  | 1 => entry 4961 c417_123_60 c388_111_56
  | 2 => entry 7440 c342_123_60 c313_111_56
  | _ => entry 9820 c342_123_60 c313_111_56
private def pr29_12_4i : List AQInterval := [⟨1, 366, 3, 3769403, 4356294, 131980233384, 129684882963, 0⟩, ⟨1, 375, 3, 4356295, 5091178, 0, 0, 0⟩, ⟨3, 302, 2, 5091179, 7301225, 261967165632, 260732036276, 0⟩, ⟨3, 251, 0, 7301226, 8400000, 0, 0, 0⟩]
private theorem pr29_12_4ok : Graded 29 12 4 :=
  ⟨4, pr29_12_4, pr29_12_4i, by decide +kernel⟩

private def pr30_12_4 : Nat → Ticket 30 12 4
  | 0 => entry 523 c400_123_60 c370_111_56
  | 1 => entry 3993 c450_123_60 c420_111_56
  | 2 => entry 7440 c342_123_60 c312_111_56
  | _ => entry 9820 c342_123_60 c312_111_56
private def pr30_12_4i : List AQInterval := [⟨0, 365, 3, 3900474, 4489911, 55755716389, 53552602528, 0⟩, ⟨1, 403, 3, 4489912, 5167348, 36318525600, 33849730656, 0⟩, ⟨3, 303, 2, 5167349, 7374685, 266056158085, 264813608416, 0⟩, ⟨3, 251, 0, 7374686, 8400000, 0, 0, 0⟩]
private theorem pr30_12_4ok : Graded 30 12 4 :=
  ⟨4, pr30_12_4, pr30_12_4i, by decide +kernel⟩

private def pr31_12_4 : Nat → Ticket 31 12 4
  | 0 => entry 523 c400_123_60 c369_111_56
  | 1 => entry 3993 c450_123_60 c419_111_56
  | 2 => entry 7440 c342_123_60 c311_111_56
  | _ => entry 9820 c342_123_60 c311_111_56
private def pr31_12_4i : List AQInterval := [⟨0, 367, 3, 4031545, 4612852, 23133027930, 20950227046, 0⟩, ⟨1, 405, 3, 4612853, 5249253, 3832137313, 1383745633, 0⟩, ⟨3, 304, 2, 5249254, 7461306, 239143965632, 237916596164, 0⟩, ⟨3, 251, 0, 7461307, 8400000, 0, 0, 0⟩]
private theorem pr31_12_4ok : Graded 31 12 4 :=
  ⟨4, pr31_12_4, pr31_12_4i, by decide +kernel⟩

private def pr32_12_4 : Nat → Ticket 32 12 4
  | 0 => entry 523 c400_123_60 c368_111_56
  | 1 => entry 5153 c437_123_60 c405_111_56
  | 2 => entry 7440 c342_123_60 c310_111_56
  | _ => entry 9820 c342_123_60 c310_111_56
private def pr32_12_4i : List AQInterval := [⟨0, 369, 3, 4162616, 4707856, 0, 0, 0⟩, ⟨1, 395, 3, 4707857, 5344583, 0, 0, 0⟩, ⟨3, 305, 2, 5344584, 7574493, 243150708085, 241915946269, 0⟩, ⟨3, 252, 0, 7574494, 8400000, 1158714500000, 1158320537070, 0⟩]
private theorem pr32_12_4ok : Graded 32 12 4 :=
  ⟨4, pr32_12_4, pr32_12_4i, by decide +kernel⟩

private def pr33_12_4 : Nat → Ticket 33 12 4
  | 0 => entry 535 c412_123_60 c379_111_56
  | 1 => entry 4423 c439_144_69 c406_132_65
  | 2 => entry 6763 c450_144_69 c417_132_65
  | _ => entry 10144 c450_144_69 c417_132_65
private def pr33_12_4i : List AQInterval := [⟨0, 380, 3, 4293687, 4826846, 17490560520, 15215868244, 0⟩, ⟨1, 400, 3, 4826847, 5678937, 190644573261, 187482237528, 0⟩, ⟨2, 424, 3, 5678938, 7148467, 0, 0, 0⟩, ⟨3, 365, 1, 7148468, 8400000, 1476827949231, 1475246562838, 0⟩]
private theorem pr33_12_4ok : Graded 33 12 4 :=
  ⟨4, pr33_12_4, pr33_12_4i, by decide +kernel⟩

private def pr34_12_4 : Nat → Ticket 34 12 4
  | 0 => entry 540 c417_123_60 c383_111_56
  | 1 => entry 3993 c450_123_60 c416_111_56
  | 2 => entry 5637 c342_123_60 c308_111_56
  | _ => entry 7440 c342_123_60 c308_111_56
private def pr34_12_4i : List AQInterval := [⟨0, 386, 3, 4424758, 4928153, 0, 0, 0⟩, ⟨1, 410, 3, 4928154, 5392791, 0, 0, 0⟩, ⟨3, 306, 2, 5392792, 7049981, 215878965632, 214659506264, 0⟩, ⟨3, 289, 1, 7049982, 8400000, 599474865911, 598684507096, 0⟩]
private theorem pr34_12_4ok : Graded 34 12 4 :=
  ⟨4, pr34_12_4, pr34_12_4i, by decide +kernel⟩

private def pr35_12_4 : Nat → Ticket 35 12 4
  | 0 => entry 541 c406_135_66 c371_123_62
  | 1 => entry 4081 c450_135_66 c415_123_62
  | 2 => entry 6197 c375_135_66 c340_123_62
  | _ => entry 10797 c375_135_66 c340_123_62
private def pr35_12_4i : List AQInterval := [⟨0, 381, 3, 4555829, 5152389, 104402506042, 101735134829, 0⟩, ⟨1, 414, 3, 5152390, 5933594, 0, 0, 0⟩, ⟨3, 337, 2, 5933595, 8089009, 362588999325, 360947079094, 0⟩, ⟨3, 277, 0, 8089010, 8400000, 1564507800000, 1563975867348, 0⟩]
private theorem pr35_12_4ok : Graded 35 12 4 :=
  ⟨4, pr35_12_4, pr35_12_4i, by decide +kernel⟩

private def pr36_12_4 : Nat → Ticket 36 12 4
  | 0 => entry 541 c406_135_66 c370_123_62
  | 1 => entry 5163 c427_135_66 c391_123_62
  | 2 => entry 6197 c375_135_66 c339_123_62
  | _ => entry 10797 c375_135_66 c339_123_62
private def pr36_12_4i : List AQInterval := [⟨0, 383, 3, 4686900, 5294382, 64097669615, 61454847677, 0⟩, ⟨1, 398, 3, 5294383, 6044424, 0, 0, 0⟩, ⟨3, 339, 2, 6044425, 8258477, 373445981269, 371785942914, 0⟩, ⟨3, 277, 0, 8258478, 8400000, 1555328700000, 1554799888242, 0⟩]
private theorem pr36_12_4ok : Graded 36 12 4 :=
  ⟨4, pr36_12_4, pr36_12_4i, by decide +kernel⟩

private def pr37_12_4 : Nat → Ticket 37 12 4
  | 0 => entry 562 c427_135_66 c390_123_62
  | 1 => entry 4081 c450_135_66 c413_123_62
  | _ => entry 6197 c375_135_66 c338_123_62
private def pr37_12_4i : List AQInterval := [⟨0, 400, 3, 4817971, 5435854, 78620469976, 75813197858, 0⟩, ⟨1, 419, 3, 5435855, 6159261, 0, 0, 0⟩, ⟨2, 341, 2, 6159262, 8400000, 230037285684, 228469483889, 0⟩]
private theorem pr37_12_4ok : Graded 37 12 4 :=
  ⟨3, pr37_12_4, pr37_12_4i, by decide +kernel⟩

private def pr38_12_4 : Nat → Ticket 38 12 4
  | 0 => entry 571 c427_144_69 c389_132_65
  | 1 => entry 4389 c345_112_54 c307_100_50
  | 2 => entry 5969 c345_112_54 c307_100_50
  | _ => entry 2071 c427_144_69 c389_132_65
private def pr38_12_4i : List AQInterval := [⟨3, 401, 3, 4949042, 5545641, 245674466316, 242447922144, 0⟩, ⟨2, 309, 2, 5545642, 6646416, 145200551170, 144153367388, 0⟩, ⟨2, 324, 2, 6646417, 8400000, 0, 0, 0⟩]
private theorem pr38_12_4ok : Graded 38 12 4 :=
  ⟨4, pr38_12_4, pr38_12_4i, by decide +kernel⟩

private def pr39_12_4 : Nat → Ticket 39 12 4
  | 0 => entry 562 c427_135_66 c388_123_62
  | 1 => entry 5277 c439_135_66 c400_123_62
  | _ => entry 6197 c375_135_66 c336_123_62
private def pr39_12_4i : List AQInterval := [⟨0, 405, 3, 5080113, 5721743, 1514633770, 0, 0⟩, ⟨1, 414, 3, 5721744, 6370817, 0, 0, 0⟩, ⟨2, 344, 2, 6370818, 8400000, 246687008386, 245091733775, 0⟩]
private theorem pr39_12_4ok : Graded 39 12 4 :=
  ⟨3, pr39_12_4, pr39_12_4i, by decide +kernel⟩

private def pr40_12_4 : Nat → Ticket 40 12 4
  | 0 => entry 594 c450_144_69 c410_132_65
  | 1 => entry 4139 c450_144_69 c410_132_65
  | _ => entry 6284 c395_123_60 c355_111_56
private def pr40_12_4i : List AQInterval := [⟨1, 420, 3, 5211184, 5763251, 224738103676, 221348778435, 0⟩, ⟨1, 424, 3, 5763252, 6564883, 0, 0, 0⟩, ⟨2, 361, 2, 6564884, 8400000, 226846093611, 225365609732, 0⟩]
private theorem pr40_12_4ok : Graded 40 12 4 :=
  ⟨3, pr40_12_4, pr40_12_4i, by decide +kernel⟩

private def pr41_12_4 : Nat → Ticket 41 12 4
  | 0 => entry 594 c450_144_69 c409_132_65
  | 1 => entry 4139 c450_144_69 c409_132_65
  | _ => entry 4761 c395_123_60 c354_111_56
private def pr41_12_4i : List AQInterval := [⟨1, 425, 3, 5342255, 5998909, 245601326056, 242142888913, 0⟩, ⟨1, 428, 3, 5998910, 6755659, 0, 0, 0⟩, ⟨2, 365, 2, 6755660, 8400000, 212962278176, 211474182224, 0⟩]
private theorem pr41_12_4ok : Graded 41 12 4 :=
  ⟨3, pr41_12_4, pr41_12_4i, by decide +kernel⟩

private def pr42_12_4 : Nat → Ticket 42 12 4
  | 0 => entry 594 c450_144_69 c408_132_65
  | 1 => entry 4139 c450_144_69 c408_132_65
  | _ => entry 4761 c395_123_60 c353_111_56
private def pr42_12_4i : List AQInterval := [⟨1, 427, 3, 5473326, 6163342, 199073691520, 195643429514, 0⟩, ⟨1, 431, 3, 6163343, 6883709, 0, 0, 0⟩, ⟨2, 367, 2, 6883710, 8400000, 221488062787, 219984773051, 0⟩]
private theorem pr42_12_4ok : Graded 42 12 4 :=
  ⟨3, pr42_12_4, pr42_12_4i, by decide +kernel⟩

private def pr43_12_4 : Nat → Ticket 43 12 4
  | 0 => entry 594 c450_144_69 c407_132_65
  | 1 => entry 4139 c450_144_69 c407_132_65
  | _ => entry 4761 c395_123_60 c352_111_56
private def pr43_12_4i : List AQInterval := [⟨0, 431, 3, 5604397, 6303631, 107179322540, 103805089610, 0⟩, ⟨1, 434, 3, 6303632, 7002168, 0, 0, 0⟩, ⟨2, 368, 2, 7002169, 8400000, 194676920475, 193188889242, 0⟩]
private theorem pr43_12_4ok : Graded 43 12 4 :=
  ⟨3, pr43_12_4, pr43_12_4i, by decide +kernel⟩

private def pr44_12_4 : Nat → Ticket 44 12 4
  | 0 => entry 594 c450_144_69 c406_132_65
  | 1 => entry 4139 c450_144_69 c406_132_65
  | _ => entry 4761 c395_123_60 c351_111_56
private def pr44_12_4i : List AQInterval := [⟨0, 434, 3, 5735468, 6470042, 64992122540, 61632233258, 0⟩, ⟨1, 437, 3, 6470043, 7106965, 0, 0, 0⟩, ⟨2, 370, 2, 7106966, 8400000, 203113405112, 201610230432, 0⟩]
private theorem pr44_12_4ok : Graded 44 12 4 :=
  ⟨3, pr44_12_4, pr44_12_4i, by decide +kernel⟩

private def pr45_12_4 : Nat → Ticket 45 12 4
  | 0 => entry 594 c450_144_69 c405_132_65
  | 1 => entry 5463 c450_144_69 c405_132_65
  | _ => entry 3607 c395_123_60 c350_111_56
private def pr45_12_4i : List AQInterval := [⟨0, 435, 3, 5866539, 6560290, 0, 0, 0⟩, ⟨1, 436, 3, 6560291, 7191820, 0, 0, 0⟩, ⟨2, 371, 2, 7191821, 8400000, 176325762787, 174837828233, 0⟩]
private theorem pr45_12_4ok : Graded 45 12 4 :=
  ⟨3, pr45_12_4, pr45_12_4i, by decide +kernel⟩

private def pr46_12_4 : Nat → Ticket 46 12 4
  | 0 => entry 433 c321_112_54 c275_100_50
  | _ => entry 5772 c364_112_54 c318_100_50
private def pr46_12_4i : List AQInterval := [⟨0, 309, 2, 5997610, 6965314, 20018468721, 19067819319, 0⟩, ⟨1, 340, 2, 6965315, 8400000, 0, 0, 0⟩]
private theorem pr46_12_4ok : Graded 46 12 4 :=
  ⟨2, pr46_12_4, pr46_12_4i, by decide +kernel⟩

private def pr47_12_4 : Nat → Ticket 47 12 4
  | 0 => entry 465 c342_123_60 c295_111_56
  | _ => entry 5637 c342_123_60 c295_111_56
private def pr47_12_4i : List AQInterval := [⟨1, 322, 2, 6128681, 6992151, 149768705826, 148523938932, 0⟩, ⟨1, 324, 2, 6992152, 8400000, 0, 0, 0⟩]
private theorem pr47_12_4ok : Graded 47 12 4 :=
  ⟨2, pr47_12_4, pr47_12_4i, by decide +kernel⟩

private def pr48_12_4 : Nat → Ticket 48 12 4
  | 0 => entry 457 c345_112_54 c297_100_50
  | 1 => entry 4473 c395_123_60 c347_111_56
  | _ => entry 1957 c345_112_54 c297_100_50
private def pr48_12_4i : List AQInterval := [⟨2, 327, 2, 6259752, 7023824, 98473087836, 74360261697, 0⟩, ⟨1, 364, 2, 7023825, 8400000, 115425582366, 114013947518, 0⟩]
private theorem pr48_12_4ok : Graded 48 12 4 :=
  ⟨3, pr48_12_4, pr48_12_4i, by decide +kernel⟩

private def pr49_12_4 : Nat → Ticket 49 12 4
  | 0 => entry 449 c337_112_54 c288_100_50
  | _ => entry 5559 c346_112_54 c297_100_50
private def pr49_12_4i : List AQInterval := [⟨1, 324, 2, 6390823, 7339782, 66527219177, 65481221910, 0⟩, ⟨1, 332, 2, 7339783, 8400000, 0, 0, 0⟩]
private theorem pr49_12_4ok : Graded 49 12 4 :=
  ⟨2, pr49_12_4, pr49_12_4i, by decide +kernel⟩

private def pr50_12_4 : Nat → Ticket 50 12 4
  | 0 => entry 3552 c356_112_54 c306_100_50
  | _ => entry 2601 c391_123_60 c341_111_56
private def pr50_12_4i : List AQInterval := [⟨0, 330, 2, 6521894, 7271949, 37596355459, 36549233999, 0⟩, ⟨1, 368, 2, 7271950, 8400000, 101473617120, 100054543582, 0⟩]
private theorem pr50_12_4ok : Graded 50 12 4 :=
  ⟨2, pr50_12_4, pr50_12_4i, by decide +kernel⟩

private def pr51_12_4 : Nat → Ticket 51 12 4
  | 0 => entry 2695 c375_135_66 c324_123_62
  | _ => entry 12851 c375_135_66 c324_123_62
private def pr51_12_4i : List AQInterval := [⟨0, 344, 2, 6652965, 7332536, 236990908385, 235398930448, 0⟩, ⟨1, 333, 2, 7332537, 7505970, 66369314970, 64960459843, 0⟩, ⟨0, 359, 2, 7505971, 8400000, 0, 0, 0⟩]
private theorem pr51_12_4ok : Graded 51 12 4 :=
  ⟨2, pr51_12_4, pr51_12_4i, by decide +kernel⟩

private def pr52_12_4 : Nat → Ticket 52 12 4
  | _ => entry 2695 c375_135_66 c323_123_62
private def pr52_12_4i : List AQInterval := [⟨0, 347, 2, 6784036, 7751841, 177975367465, 176410709735, 0⟩, ⟨0, 362, 2, 7751842, 8400000, 0, 0, 0⟩]
private theorem pr52_12_4ok : Graded 52 12 4 :=
  ⟨1, pr52_12_4, pr52_12_4i, by decide +kernel⟩

private def pr53_12_4 : Nat → Ticket 53 12 4
  | 0 => entry 510 c375_135_66 c322_123_62
  | _ => entry 3557 c375_135_66 c322_123_62
private def pr53_12_4i : List AQInterval := [⟨1, 357, 2, 6915107, 8096716, 260613009991, 258934383700, 0⟩, ⟨1, 366, 2, 8096717, 8400000, 0, 0, 0⟩]
private theorem pr53_12_4ok : Graded 53 12 4 :=
  ⟨2, pr53_12_4, pr53_12_4i, by decide +kernel⟩

private def pr54_12_4 : Nat → Ticket 54 12 4
  | 0 => entry 457 c345_112_54 c291_100_50
  | _ => entry 1714 c395_123_60 c341_111_56
private def pr54_12_4i : List AQInterval := [⟨0, 337, 2, 7046178, 7701852, 0, 0, 0⟩, ⟨1, 377, 2, 7701853, 8400000, 107209912787, 105745477622, 0⟩]
private theorem pr54_12_4ok : Graded 54 12 4 :=
  ⟨2, pr54_12_4, pr54_12_4i, by decide +kernel⟩

private def pr55_12_4 : Nat → Ticket 55 12 4
  | _ => entry 510 c375_135_66 c320_123_62
private def pr55_12_4i : List AQInterval := [⟨0, 359, 2, 7177249, 8400000, 89415581270, 87852113251, 0⟩]
private theorem pr55_12_4ok : Graded 55 12 4 :=
  ⟨1, pr55_12_4, pr55_12_4i, by decide +kernel⟩

private def pr56_12_4 : Nat → Ticket 56 12 4
  | 0 => entry 498 c375_123_60 c319_111_56
  | _ => entry 998 c375_123_60 c319_111_56
private def pr56_12_4i : List AQInterval := [⟨1, 362, 2, 7308320, 8400000, 72310165533, 70939690371, 0⟩]
private theorem pr56_12_4ok : Graded 56 12 4 :=
  ⟨2, pr56_12_4, pr56_12_4i, by decide +kernel⟩

private def pr57_12_4 : Nat → Ticket 57 12 4
  | _ => entry 498 c375_123_60 c318_111_56
private def pr57_12_4i : List AQInterval := [⟨0, 361, 2, 7439391, 8400000, 0, 0, 0⟩]
private theorem pr57_12_4ok : Graded 57 12 4 :=
  ⟨1, pr57_12_4, pr57_12_4i, by decide +kernel⟩

private def pr58_12_4 : Nat → Ticket 58 12 4
  | _ => entry 476 c353_123_60 c295_111_56
private def pr58_12_4i : List AQInterval := [⟨0, 347, 2, 7570462, 8400000, 0, 0, 0⟩]
private theorem pr58_12_4ok : Graded 58 12 4 :=
  ⟨1, pr58_12_4, pr58_12_4i, by decide +kernel⟩

private def pr59_12_4 : Nat → Ticket 59 12 4
  | _ => entry 514 c391_123_60 c332_111_56
private def pr59_12_4i : List AQInterval := [⟨0, 375, 2, 7701533, 8400000, 66202444020, 64776905773, 0⟩]
private theorem pr59_12_4ok : Graded 59 12 4 :=
  ⟨1, pr59_12_4, pr59_12_4i, by decide +kernel⟩

private def pr60_12_4 : Nat → Ticket 60 12 4
  | _ => entry 514 c391_123_60 c331_111_56
private def pr60_12_4i : List AQInterval := [⟨0, 374, 2, 7832604, 8400000, 0, 0, 0⟩]
private theorem pr60_12_4ok : Graded 60 12 4 :=
  ⟨1, pr60_12_4, pr60_12_4i, by decide +kernel⟩

theorem group_12_4 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 12 4) : Graded d 12 4 := by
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
  | 8 => exact pr8_12_4ok
  | 9 => exact pr9_12_4ok
  | 10 => exact pr10_12_4ok
  | 11 => exact pr11_12_4ok
  | 12 => exact pr12_12_4ok
  | 13 => exact pr13_12_4ok
  | 14 => exact pr14_12_4ok
  | 15 => exact pr15_12_4ok
  | 16 => exact pr16_12_4ok
  | 17 => exact pr17_12_4ok
  | 18 => exact pr18_12_4ok
  | 19 => exact pr19_12_4ok
  | 20 => exact pr20_12_4ok
  | 21 => exact pr21_12_4ok
  | 22 => exact pr22_12_4ok
  | 23 => exact pr23_12_4ok
  | 24 => exact pr24_12_4ok
  | 25 => exact pr25_12_4ok
  | 26 => exact pr26_12_4ok
  | 27 => exact pr27_12_4ok
  | 28 => exact pr28_12_4ok
  | 29 => exact pr29_12_4ok
  | 30 => exact pr30_12_4ok
  | 31 => exact pr31_12_4ok
  | 32 => exact pr32_12_4ok
  | 33 => exact pr33_12_4ok
  | 34 => exact pr34_12_4ok
  | 35 => exact pr35_12_4ok
  | 36 => exact pr36_12_4ok
  | 37 => exact pr37_12_4ok
  | 38 => exact pr38_12_4ok
  | 39 => exact pr39_12_4ok
  | 40 => exact pr40_12_4ok
  | 41 => exact pr41_12_4ok
  | 42 => exact pr42_12_4ok
  | 43 => exact pr43_12_4ok
  | 44 => exact pr44_12_4ok
  | 45 => exact pr45_12_4ok
  | 46 => exact pr46_12_4ok
  | 47 => exact pr47_12_4ok
  | 48 => exact pr48_12_4ok
  | 49 => exact pr49_12_4ok
  | 50 => exact pr50_12_4ok
  | 51 => exact pr51_12_4ok
  | 52 => exact pr52_12_4ok
  | 53 => exact pr53_12_4ok
  | 54 => exact pr54_12_4ok
  | 55 => exact pr55_12_4ok
  | 56 => exact pr56_12_4ok
  | 57 => exact pr57_12_4ok
  | 58 => exact pr58_12_4ok
  | 59 => exact pr59_12_4ok
  | 60 => exact pr60_12_4ok
  | _ + 61 => omega

end
end Koala7049
