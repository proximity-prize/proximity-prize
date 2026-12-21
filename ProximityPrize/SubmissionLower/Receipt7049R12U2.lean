import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R4
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr10_12_2 : Nat → Ticket 10 12 2
  | 0 => entry 573 c450_123_60 c440_111_58
  | 1 => entry 5270 c450_123_60 c440_111_58
  | 2 => entry 8054 c380_123_60 c370_111_58
  | _ => entry 7440 c342_123_60 c332_111_58
private def pr10_12_2i : List AQInterval := [⟨0, 365, 4, 1279054, 1955941, 43019708608, 39736058308, 0⟩, ⟨1, 370, 4, 1955942, 2623069, 0, 0, 0⟩, ⟨2, 318, 3, 2623070, 4142994, 162817355061, 160848440085, 0⟩, ⟨3, 251, 0, 4142995, 8400000, 0, 0, 0⟩]
private theorem pr10_12_2ok : Graded 10 12 2 :=
  ⟨4, pr10_12_2, pr10_12_2i, by decide +kernel⟩

private def pr11_12_2 : Nat → Ticket 11 12 2
  | 0 => entry 558 c435_123_60 c424_111_58
  | 1 => entry 6468 c432_136_64 c421_124_62
  | 2 => entry 8776 c391_123_60 c380_111_58
  | _ => entry 9702 c432_136_64 c421_124_62
private def pr11_12_2i : List AQInterval := [⟨0, 357, 4, 1410125, 2054771, 0, 0, 0⟩, ⟨1, 358, 4, 2054772, 2819874, 131423961422, 127792901927, 0⟩, ⟨2, 330, 3, 2819875, 4571522, 117356534644, 115346813140, 0⟩, ⟨3, 317, 0, 4571523, 8400000, 0, 0, 0⟩]
private theorem pr11_12_2ok : Graded 11 12 2 :=
  ⟨4, pr11_12_2, pr11_12_2i, by decide +kernel⟩

private def pr12_12_2 : Nat → Ticket 12 12 2
  | 0 => entry 558 c435_123_60 c423_111_58
  | 1 => entry 4447 c450_136_64 c438_124_62
  | 2 => entry 8776 c391_123_60 c379_111_58
  | _ => entry 9702 c432_136_64 c420_124_62
private def pr12_12_2i : List AQInterval := [⟨0, 360, 4, 1541196, 2174412, 0, 0, 0⟩, ⟨1, 377, 4, 2174413, 2883336, 114973676592, 111120630927, 0⟩, ⟨2, 332, 3, 2883337, 4609615, 122404311257, 120374186489, 0⟩, ⟨3, 317, 0, 4609616, 8400000, 0, 0, 0⟩]
private theorem pr12_12_2ok : Graded 12 12 2 :=
  ⟨4, pr12_12_2, pr12_12_2i, by decide +kernel⟩

private def pr13_12_2 : Nat → Ticket 13 12 2
  | 0 => entry 558 c435_123_60 c422_111_58
  | 1 => entry 4447 c450_136_64 c437_124_62
  | 2 => entry 8776 c391_123_60 c378_111_58
  | _ => entry 9702 c432_136_64 c419_124_62
private def pr13_12_2i : List AQInterval := [⟨0, 363, 4, 1672267, 2286454, 0, 0, 0⟩, ⟨1, 379, 4, 2286455, 2967117, 64176114511, 60370637311, 0⟩, ⟨2, 332, 3, 2967118, 4662154, 84846646347, 82857328107, 0⟩, ⟨3, 317, 0, 4662155, 8400000, 0, 0, 0⟩]
private theorem pr13_12_2ok : Graded 13 12 2 :=
  ⟨4, pr13_12_2, pr13_12_2i, by decide +kernel⟩

private def pr14_12_2 : Nat → Ticket 14 12 2
  | 0 => entry 586 c450_136_64 c436_124_62
  | 1 => entry 4084 c450_136_64 c436_124_62
  | 2 => entry 6284 c395_123_60 c381_111_58
  | _ => entry 8294 c395_123_60 c381_111_58
private def pr14_12_2i : List AQInterval := [⟨0, 377, 4, 1803338, 2316949, 281948000181, 277857279981, 0⟩, ⟨1, 379, 4, 2316950, 2893594, 64176114511, 60370637311, 0⟩, ⟨2, 335, 3, 2893595, 4124139, 167449041049, 165347504857, 0⟩, ⟨3, 309, 1, 4124140, 8400000, 1046277873737, 1045222004825, 0⟩]
private theorem pr14_12_2ok : Graded 14 12 2 :=
  ⟨4, pr14_12_2, pr14_12_2i, by decide +kernel⟩

private def pr15_12_2 : Nat → Ticket 15 12 2
  | 0 => entry 586 c450_136_64 c435_124_62
  | 1 => entry 4084 c450_136_64 c435_124_62
  | 2 => entry 6284 c395_123_60 c380_111_58
  | _ => entry 9390 c450_136_64 c435_124_62
private def pr15_12_2i : List AQInterval := [⟨0, 380, 4, 1934409, 2481474, 232915268944, 228856212315, 0⟩, ⟨1, 383, 4, 2481475, 3075955, 0, 0, 0⟩, ⟨2, 338, 3, 3075956, 4350594, 99794926100, 97744398068, 0⟩, ⟨3, 350, 1, 4350595, 8400000, 1591092125910, 1589573106261, 0⟩]
private theorem pr15_12_2ok : Graded 15 12 2 :=
  ⟨4, pr15_12_2, pr15_12_2i, by decide +kernel⟩

private def pr16_12_2 : Nat → Ticket 16 12 2
  | 0 => entry 586 c450_136_64 c434_124_62
  | 1 => entry 4084 c450_136_64 c434_124_62
  | 2 => entry 6284 c395_123_60 c379_111_58
  | 3 => entry 9390 c450_136_64 c434_124_62
  | _ => entry 10890 c450_136_64 c434_124_62
private def pr16_12_2i : List AQInterval := [⟨0, 383, 4, 2065480, 2632465, 183906037731, 179878655060, 0⟩, ⟨1, 386, 4, 2632466, 3196979, 0, 0, 0⟩, ⟨2, 340, 3, 3196980, 4475947, 67273287797, 65243163029, 0⟩, ⟨4, 378, 2, 4475948, 8400000, 889467856540, 887213111299, 0⟩]
private theorem pr16_12_2ok : Graded 16 12 2 :=
  ⟨5, pr16_12_2, pr16_12_2i, by decide +kernel⟩

private def pr17_12_2 : Nat → Ticket 17 12 2
  | 0 => entry 586 c450_136_64 c433_124_62
  | 1 => entry 6284 c395_123_60 c378_111_58
  | _ => entry 9390 c450_136_64 c433_124_62
private def pr17_12_2i : List AQInterval := [⟨0, 386, 4, 2196551, 2774518, 134920306540, 130924607415, 0⟩, ⟨0, 399, 4, 2774519, 3322749, 0, 0, 0⟩, ⟨1, 342, 3, 3322750, 4599842, 34763399499, 32753677995, 0⟩, ⟨2, 380, 2, 4599843, 8400000, 821938275432, 819721584963, 0⟩]
private theorem pr17_12_2ok : Graded 17 12 2 :=
  ⟨3, pr17_12_2, pr17_12_2i, by decide +kernel⟩

private def pr18_12_2 : Nat → Ticket 18 12 2
  | 0 => entry 492 c380_112_54 c362_100_52
  | 1 => entry 4994 c431_112_54 c413_100_52
  | 2 => entry 8180 c398_112_54 c380_100_52
  | 3 => entry 8931 c311_112_54 c293_100_52
  | _ => entry 1992 c380_112_54 c362_100_52
private def pr18_12_2i : List AQInterval := [⟨4, 322, 3, 2327622, 2860350, 173025950450, 171209680429, 0⟩, ⟨1, 360, 3, 2860351, 3697853, 85845425985, 83879449731, 0⟩, ⟨2, 349, 3, 3697854, 4925103, 0, 0, 0⟩, ⟨3, 226, 0, 4925104, 8400000, 910697850000, 910388212731, 0⟩]
private theorem pr18_12_2ok : Graded 18 12 2 :=
  ⟨5, pr18_12_2, pr18_12_2i, by decide +kernel⟩

private def pr19_12_2 : Nat → Ticket 19 12 2
  | 0 => entry 492 c380_112_54 c361_100_52
  | 1 => entry 4521 c380_112_54 c361_100_52
  | 2 => entry 6592 c431_112_54 c412_100_52
  | _ => entry 8931 c311_112_54 c292_100_52
private def pr19_12_2i : List AQInterval := [⟨0, 327, 3, 2458693, 3053601, 152094481236, 150269975922, 0⟩, ⟨1, 327, 3, 3053602, 3841824, 0, 0, 0⟩, ⟨2, 378, 3, 3841825, 4976781, 0, 0, 0⟩, ⟨3, 223, 0, 4976782, 8400000, 892389000000, 892085587740, 0⟩]
private theorem pr19_12_2ok : Graded 19 12 2 :=
  ⟨4, pr19_12_2, pr19_12_2i, by decide +kernel⟩

private def pr20_12_2 : Nat → Ticket 20 12 2
  | 0 => entry 586 c450_136_64 c430_124_62
  | 1 => entry 4761 c395_123_60 c375_111_58
  | 2 => entry 7114 c450_136_64 c430_124_62
  | 3 => entry 4961 c395_123_60 c375_111_58
  | _ => entry 8614 c450_136_64 c430_124_62
private def pr20_12_2i : List AQInterval := [⟨0, 394, 4, 2589764, 3124998, 0, 0, 0⟩, ⟨3, 337, 3, 3124999, 3807145, 172647217725, 170525278269, 0⟩, ⟨4, 389, 3, 3807146, 5130384, 413467091891, 410403682745, 0⟩, ⟨2, 387, 2, 5130385, 8400000, 743767865982, 741570202899, 0⟩]
private theorem pr20_12_2ok : Graded 20 12 2 :=
  ⟨5, pr20_12_2, pr20_12_2i, by decide +kernel⟩

private def pr21_12_2 : Nat → Ticket 21 12 2
  | 0 => entry 586 c450_136_64 c429_124_62
  | 1 => entry 4761 c395_123_60 c374_111_58
  | 2 => entry 7114 c450_136_64 c429_124_62
  | _ => entry 9390 c450_136_64 c429_124_62
private def pr21_12_2i : List AQInterval := [⟨0, 397, 4, 2720835, 3244078, 0, 0, 0⟩, ⟨1, 340, 3, 3244079, 3963226, 142642417725, 140530679901, 0⟩, ⟨3, 392, 3, 3963227, 5388498, 376158491891, 373107767669, 0⟩, ⟨3, 357, 1, 5388499, 8400000, 1486740371195, 1485253063856, 0⟩]
private theorem pr21_12_2ok : Graded 21 12 2 :=
  ⟨4, pr21_12_2, pr21_12_2i, by decide +kernel⟩

private def pr22_12_2 : Nat → Ticket 22 12 2
  | 0 => entry 586 c450_136_64 c428_124_62
  | 1 => entry 4761 c395_123_60 c373_111_58
  | 2 => entry 7114 c450_136_64 c428_124_62
  | _ => entry 9390 c450_136_64 c428_124_62
private def pr22_12_2i : List AQInterval := [⟨0, 400, 4, 2851906, 3354564, 0, 0, 0⟩, ⟨1, 342, 3, 3354565, 4096925, 110026779382, 107935444822, 0⟩, ⟨3, 394, 3, 4096926, 5554723, 384265963590, 381189870319, 0⟩, ⟨3, 358, 1, 5554724, 8400000, 1468086071195, 1466605106318, 0⟩]
private theorem pr22_12_2ok : Graded 22 12 2 :=
  ⟨4, pr22_12_2, pr22_12_2i, by decide +kernel⟩

private def pr23_12_2 : Nat → Ticket 23 12 2
  | 0 => entry 510 c398_112_54 c375_100_52
  | 1 => entry 4994 c431_112_54 c408_100_52
  | 2 => entry 6926 c321_112_54 c298_100_52
  | _ => entry 8931 c311_112_54 c288_100_52
private def pr23_12_2i : List AQInterval := [⟨0, 348, 3, 2982977, 3620898, 67177142889, 65310920187, 0⟩, ⟨1, 373, 3, 3620899, 4359831, 0, 0, 0⟩, ⟨3, 274, 2, 4359832, 6351367, 188109352249, 187168291647, 0⟩, ⟨3, 228, 0, 6351368, 8400000, 0, 0, 0⟩]
private theorem pr23_12_2ok : Graded 23 12 2 :=
  ⟨4, pr23_12_2, pr23_12_2i, by decide +kernel⟩

private def pr24_12_2 : Nat → Ticket 24 12 2
  | 0 => entry 487 c375_112_54 c351_100_52
  | 1 => entry 5851 c391_123_60 c367_111_58
  | 2 => entry 7992 c356_112_54 c332_100_52
  | _ => entry 14553 c432_136_64 c408_124_62
private def pr24_12_2i : List AQInterval := [⟨0, 334, 3, 3114048, 3740311, 16727508755, 15010965919, 0⟩, ⟨1, 345, 3, 3740312, 4665550, 4932499573, 2932979701, 0⟩, ⟨2, 308, 2, 4665551, 6949358, 190795231271, 189716645990, 0⟩, ⟨3, 317, 0, 6949359, 8400000, 0, 0, 0⟩]
private theorem pr24_12_2ok : Graded 24 12 2 :=
  ⟨4, pr24_12_2, pr24_12_2i, by decide +kernel⟩

private def pr25_12_2 : Nat → Ticket 25 12 2
  | 0 => entry 510 c398_112_54 c373_100_52
  | 1 => entry 3784 c431_112_54 c406_100_52
  | 2 => entry 6766 c311_112_54 c286_100_52
  | _ => entry 8931 c311_112_54 c286_100_52
private def pr25_12_2i : List AQInterval := [⟨0, 352, 3, 3245119, 3832021, 15018912310, 13185940792, 0⟩, ⟨1, 378, 3, 3832022, 4377107, 0, 0, 0⟩, ⟨3, 271, 2, 4377108, 6084622, 177477971043, 176555541523, 0⟩, ⟨3, 227, 0, 6084623, 8400000, 874002600000, 873705439116, 0⟩]
private theorem pr25_12_2ok : Graded 25 12 2 :=
  ⟨4, pr25_12_2, pr25_12_2i, by decide +kernel⟩

private def pr26_12_2 : Nat → Ticket 26 12 2
  | 0 => entry 487 c375_112_54 c349_100_52
  | 1 => entry 5851 c391_123_60 c365_111_58
  | 2 => entry 7992 c356_112_54 c330_100_52
  | _ => entry 9702 c432_136_64 c406_124_62
private def pr26_12_2i : List AQInterval := [⟨0, 338, 3, 3376190, 3909502, 0, 0, 0⟩, ⟨1, 348, 3, 3909503, 4773574, 0, 0, 0⟩, ⟨2, 309, 2, 4773575, 6927670, 193944224809, 192859404931, 0⟩, ⟨3, 317, 0, 6927671, 8400000, 0, 0, 0⟩]
private theorem pr26_12_2ok : Graded 26 12 2 :=
  ⟨4, pr26_12_2, pr26_12_2i, by decide +kernel⟩

private def pr27_12_2 : Nat → Ticket 27 12 2
  | 0 => entry 512 c389_123_60 c362_111_58
  | 1 => entry 3904 c437_123_60 c410_111_58
  | 2 => entry 6956 c450_123_60 c423_111_58
  | 3 => entry 7440 c342_123_60 c315_111_58
  | _ => entry 2012 c389_123_60 c362_111_58
private def pr27_12_2i : List AQInterval := [⟨4, 348, 3, 3507261, 3998241, 163580826408, 161389008010, 0⟩, ⟨1, 385, 3, 3998242, 4702761, 66549066145, 64182287521, 0⟩, ⟨2, 405, 3, 4702762, 5841014, 0, 0, 0⟩, ⟨3, 316, 2, 5841015, 8400000, 0, 0, 0⟩]
private theorem pr27_12_2ok : Graded 27 12 2 :=
  ⟨5, pr27_12_2, pr27_12_2i, by decide +kernel⟩

private def pr28_12_2 : Nat → Ticket 28 12 2
  | 0 => entry 523 c400_123_60 c372_111_58
  | 1 => entry 5153 c437_123_60 c409_111_58
  | 2 => entry 7440 c342_123_60 c314_111_58
  | 3 => entry 9820 c342_123_60 c314_111_58
  | _ => entry 1023 c400_123_60 c372_111_58
private def pr28_12_2i : List AQInterval := [⟨4, 359, 3, 3638332, 4170199, 115765316389, 113541799264, 0⟩, ⟨1, 386, 3, 4170200, 4974148, 31581089568, 29244915840, 0⟩, ⟨3, 301, 2, 4974149, 7109208, 288919308085, 287668984945, 0⟩, ⟨3, 251, 0, 7109209, 8400000, 0, 0, 0⟩]
private theorem pr28_12_2ok : Graded 28 12 2 :=
  ⟨5, pr28_12_2, pr28_12_2i, by decide +kernel⟩

private def pr29_12_2 : Nat → Ticket 29 12 2
  | 0 => entry 518 c395_123_60 c366_111_58
  | 1 => entry 4761 c395_123_60 c366_111_58
  | _ => entry 7114 c450_136_64 c421_124_62
private def pr29_12_2i : List AQInterval := [⟨0, 359, 3, 3769403, 4344494, 78595401924, 76412915846, 0⟩, ⟨1, 359, 3, 4344495, 4987014, 0, 0, 0⟩, ⟨2, 410, 3, 4987015, 6431581, 5011369724, 0, 0⟩, ⟨2, 402, 2, 6431582, 8400000, 672854200084, 670627995922, 0⟩]
private theorem pr29_12_2ok : Graded 29 12 2 :=
  ⟨3, pr29_12_2, pr29_12_2i, by decide +kernel⟩

private def pr30_12_2 : Nat → Ticket 30 12 2
  | 0 => entry 523 c400_123_60 c370_111_58
  | 1 => entry 3993 c450_123_60 c420_111_58
  | 2 => entry 7440 c342_123_60 c312_111_58
  | _ => entry 9820 c342_123_60 c312_111_58
private def pr30_12_2i : List AQInterval := [⟨0, 365, 3, 3900474, 4489911, 55755716389, 53552602528, 0⟩, ⟨1, 403, 3, 4489912, 5167348, 36318525600, 33849730656, 0⟩, ⟨3, 303, 2, 5167349, 7374685, 266056158085, 264813608416, 0⟩, ⟨3, 251, 0, 7374686, 8400000, 0, 0, 0⟩]
private theorem pr30_12_2ok : Graded 30 12 2 :=
  ⟨4, pr30_12_2, pr30_12_2i, by decide +kernel⟩

private def pr31_12_2 : Nat → Ticket 31 12 2
  | 0 => entry 535 c412_123_60 c381_111_58
  | 1 => entry 6034 c394_136_64 c363_124_62
  | 2 => entry 8505 c375_123_60 c344_111_58
  | 3 => entry 14553 c432_136_64 c401_124_62
  | _ => entry 9005 c375_123_60 c344_111_58
private def pr31_12_2i : List AQInterval := [⟨0, 378, 3, 4031545, 4617695, 87802514323, 85467003765, 0⟩, ⟨1, 362, 3, 4617696, 5563401, 0, 0, 0⟩, ⟨4, 333, 2, 5563402, 8182750, 233846899771, 232488807511, 0⟩, ⟨3, 317, 0, 8182751, 8400000, 0, 0, 0⟩]
private theorem pr31_12_2ok : Graded 31 12 2 :=
  ⟨5, pr31_12_2, pr31_12_2i, by decide +kernel⟩

private def pr32_12_2 : Nat → Ticket 32 12 2
  | 0 => entry 535 c412_123_60 c380_111_58
  | 1 => entry 6034 c394_136_64 c362_124_62
  | 2 => entry 8505 c375_123_60 c343_111_58
  | 3 => entry 14553 c432_136_64 c400_124_62
  | _ => entry 10005 c375_123_60 c343_111_58
private def pr32_12_2i : List AQInterval := [⟨0, 379, 3, 4162616, 4736767, 52646537385, 50341407204, 0⟩, ⟨1, 364, 3, 4736768, 5647343, 0, 0, 0⟩, ⟨4, 334, 2, 5647344, 8277182, 269411776636, 268023107445, 0⟩, ⟨3, 317, 0, 8277183, 8400000, 0, 0, 0⟩]
private theorem pr32_12_2ok : Graded 32 12 2 :=
  ⟨5, pr32_12_2, pr32_12_2i, by decide +kernel⟩

private def pr33_12_2 : Nat → Ticket 33 12 2
  | 0 => entry 540 c417_123_60 c384_111_58
  | 1 => entry 3993 c450_123_60 c417_111_58
  | 2 => entry 5637 c342_123_60 c309_111_58
  | _ => entry 7440 c342_123_60 c309_111_58
private def pr33_12_2i : List AQInterval := [⟨0, 383, 3, 4293687, 4800460, 24754375159, 22448959735, 0⟩, ⟨1, 408, 3, 4800461, 5335411, 11276902176, 0, 0⟩, ⟨3, 306, 2, 5335412, 7021964, 247023500557, 245781407117, 0⟩, ⟨3, 290, 1, 7021965, 8400000, 605716462183, 604921002552, 0⟩]
private theorem pr33_12_2ok : Graded 33 12 2 :=
  ⟨4, pr33_12_2, pr33_12_2i, by decide +kernel⟩

private def pr34_12_2 : Nat → Ticket 34 12 2
  | 0 => entry 526 c390_136_64 c356_124_62
  | 1 => entry 3948 c430_136_64 c396_124_62
  | 2 => entry 5390 c450_136_64 c416_124_62
  | 3 => entry 6235 c378_136_64 c344_124_62
  | _ => entry 555 c422_133_64 c388_121_62
private def pr34_12_2i : List AQInterval := [⟨4, 386, 3, 4424758, 4769979, 153352977997, 150646555659, 0⟩, ⟨1, 392, 3, 4769980, 5454875, 83066748291, 80320538150, 0⟩, ⟨2, 419, 3, 5454876, 6506522, 0, 0, 0⟩, ⟨3, 351, 2, 6506523, 8400000, 351184358205, 349473510641, 0⟩]
private theorem pr34_12_2ok : Graded 34 12 2 :=
  ⟨5, pr34_12_2, pr34_12_2i, by decide +kernel⟩

private def pr35_12_2 : Nat → Ticket 35 12 2
  | 0 => entry 537 c401_136_64 c366_124_62
  | 1 => entry 4024 c442_136_64 c407_124_62
  | 2 => entry 6235 c378_136_64 c343_124_62
  | 3 => entry 10863 c378_136_64 c343_124_62
  | _ => entry 2037 c401_136_64 c366_124_62
private def pr35_12_2i : List AQInterval := [⟨4, 376, 3, 4555829, 5136042, 165765705250, 163076838540, 0⟩, ⟨1, 408, 3, 5136043, 5950456, 0, 0, 0⟩, ⟨3, 339, 2, 5950457, 8064421, 396581712760, 394899019559, 0⟩, ⟨3, 279, 0, 8064422, 8400000, 1603741050000, 1603195778043, 0⟩]
private theorem pr35_12_2ok : Graded 35 12 2 :=
  ⟨5, pr35_12_2, pr35_12_2i, by decide +kernel⟩

private def pr36_12_2 : Nat → Ticket 36 12 2
  | 0 => entry 545 c409_136_64 c373_124_62
  | 1 => entry 4084 c450_136_64 c414_124_62
  | 2 => entry 6235 c378_136_64 c342_124_62
  | 3 => entry 1045 c409_136_64 c373_124_62
  | _ => entry 6735 c378_136_64 c342_124_62
private def pr36_12_2i : List AQInterval := [⟨3, 384, 3, 4686900, 5310092, 101081923506, 98389685016, 0⟩, ⟨1, 417, 3, 5310093, 6131235, 0, 0, 0⟩, ⟨4, 343, 2, 6131236, 8400000, 301521881121, 299886177909, 0⟩]
private theorem pr36_12_2ok : Graded 36 12 2 :=
  ⟨5, pr36_12_2, pr36_12_2i, by decide +kernel⟩

private def pr37_12_2 : Nat → Ticket 37 12 2
  | 0 => entry 545 c409_136_64 c372_124_62
  | 1 => entry 5211 c430_136_64 c393_124_62
  | _ => entry 6235 c378_136_64 c341_124_62
private def pr37_12_2i : List AQInterval := [⟨0, 387, 3, 4817971, 5460657, 63773323505, 61093769939, 0⟩, ⟨1, 403, 3, 5460658, 6249472, 0, 0, 0⟩, ⟨2, 345, 2, 6249473, 8400000, 313130862761, 311476542849, 0⟩]
private theorem pr37_12_2ok : Graded 37 12 2 :=
  ⟨3, pr37_12_2, pr37_12_2i, by decide +kernel⟩

private def pr38_12_2 : Nat → Ticket 38 12 2
  | 0 => entry 556 c420_136_64 c382_124_62
  | 1 => entry 5311 c442_136_64 c404_124_62
  | _ => entry 4724 c378_136_64 c340_124_62
private def pr38_12_2i : List AQInterval := [⟨0, 397, 3, 4949042, 5589075, 53541322291, 50784376786, 0⟩, ⟨1, 414, 3, 5589076, 6396181, 0, 0, 0⟩, ⟨2, 348, 2, 6396182, 8400000, 251584371931, 249958304659, 0⟩]
private theorem pr38_12_2ok : Graded 38 12 2 :=
  ⟨3, pr38_12_2, pr38_12_2i, by decide +kernel⟩

private def pr39_12_2 : Nat → Ticket 39 12 2
  | 0 => entry 568 c432_136_64 c393_124_62
  | 1 => entry 5328 c356_112_54 c317_100_52
  | 2 => entry 9702 c432_136_64 c393_124_62
  | _ => entry 6828 c356_112_54 c317_100_52
private def pr39_12_2i : List AQInterval := [⟨0, 409, 3, 5080113, 5708563, 98987801471, 96078918924, 0⟩, ⟨3, 320, 2, 5708564, 7067820, 154541742600, 153444585363, 0⟩, ⟨2, 393, 2, 7067821, 8400000, 464519811534, 462493439669, 0⟩]
private theorem pr39_12_2ok : Graded 39 12 2 :=
  ⟨4, pr39_12_2, pr39_12_2i, by decide +kernel⟩

private def pr40_12_2 : Nat → Ticket 40 12 2
  | 0 => entry 566 c430_136_64 c390_124_62
  | 1 => entry 4084 c450_136_64 c410_124_62
  | _ => entry 4724 c378_136_64 c338_124_62
private def pr40_12_2i : List AQInterval := [⟨0, 410, 3, 5211184, 5858281, 53966529940, 51095702166, 0⟩, ⟨1, 426, 3, 5858282, 6501445, 0, 0, 0⟩, ⟨2, 350, 2, 6501446, 8400000, 301763885380, 300091552811, 0⟩]
private theorem pr40_12_2ok : Graded 40 12 2 :=
  ⟨3, pr40_12_2, pr40_12_2i, by decide +kernel⟩

private def pr41_12_2 : Nat → Ticket 41 12 2
  | 0 => entry 566 c430_136_64 c389_124_62
  | 1 => entry 4024 c442_136_64 c401_124_62
  | _ => entry 4724 c378_136_64 c337_124_62
private def pr41_12_2i : List AQInterval := [⟨0, 411, 3, 5342255, 5950525, 0, 0, 0⟩, ⟨1, 422, 3, 5950526, 6521720, 0, 0, 0⟩, ⟨2, 349, 2, 6521721, 8400000, 256131612761, 254496672594, 0⟩]
private theorem pr41_12_2ok : Graded 41 12 2 :=
  ⟨3, pr41_12_2, pr41_12_2i, by decide +kernel⟩

private def pr42_12_2 : Nat → Ticket 42 12 2
  | 0 => entry 578 c442_136_64 c400_124_62
  | 1 => entry 4084 c450_136_64 c408_124_62
  | _ => entry 4724 c378_136_64 c336_124_62
private def pr42_12_2i : List AQInterval := [⟨0, 424, 3, 5473326, 6062348, 58313873031, 55316196017, 0⟩, ⟨1, 429, 3, 6062349, 6577868, 0, 0, 0⟩, ⟨2, 350, 2, 6577869, 8400000, 261369753612, 259725722423, 0⟩]
private theorem pr42_12_2ok : Graded 42 12 2 :=
  ⟨3, pr42_12_2, pr42_12_2i, by decide +kernel⟩

private def pr43_12_2 : Nat → Ticket 43 12 2
  | 0 => entry 586 c450_136_64 c407_124_62
  | 1 => entry 4084 c450_136_64 c407_124_62
  | _ => entry 4724 c378_136_64 c335_124_62
private def pr43_12_2i : List AQInterval := [⟨1, 429, 3, 5604397, 6146887, 77236001026, 74174359268, 0⟩, ⟨1, 430, 3, 6146888, 6586059, 0, 0, 0⟩, ⟨2, 349, 2, 6586060, 8400000, 215876131121, 214269547464, 0⟩]
private theorem pr43_12_2ok : Graded 43 12 2 :=
  ⟨3, pr43_12_2, pr43_12_2i, by decide +kernel⟩

private def pr44_12_2 : Nat → Ticket 44 12 2
  | 0 => entry 586 c450_136_64 c406_124_62
  | 1 => entry 4084 c450_136_64 c406_124_62
  | _ => entry 4724 c378_136_64 c334_124_62
private def pr44_12_2i : List AQInterval := [⟨1, 432, 3, 5735468, 6264586, 39927401026, 36878444192, 0⟩, ⟨1, 432, 3, 6264587, 6628363, 0, 0, 0⟩, ⟨2, 349, 2, 6628364, 8400000, 215333281121, 213726882033, 0⟩]
private theorem pr44_12_2ok : Graded 44 12 2 :=
  ⟨3, pr44_12_2, pr44_12_2i, by decide +kernel⟩

private def pr45_12_2 : Nat → Ticket 45 12 2
  | 0 => entry 433 c321_112_54 c276_100_52
  | 1 => entry 5967 c380_112_54 c335_100_52
  | _ => entry 8931 c311_112_54 c266_100_52
private def pr45_12_2i : List AQInterval := [⟨2, 302, 2, 5866539, 6771255, 65112628903, 64154783708, 0⟩, ⟨1, 351, 2, 6771256, 8389463, 29230257900, 28108030440, 0⟩, ⟨2, 275, 1, 8389464, 8400000, 303006090265, 302455839739, 0⟩]
private theorem pr45_12_2ok : Graded 45 12 2 :=
  ⟨3, pr45_12_2, pr45_12_2i, by decide +kernel⟩

private def pr46_12_2 : Nat → Ticket 46 12 2
  | 0 => entry 433 c321_112_54 c275_100_52
  | _ => entry 5772 c364_112_54 c318_100_52
private def pr46_12_2i : List AQInterval := [⟨0, 309, 2, 5997610, 6965314, 20018468721, 19067819319, 0⟩, ⟨1, 340, 2, 6965315, 8400000, 0, 0, 0⟩]
private theorem pr46_12_2ok : Graded 46 12 2 :=
  ⟨2, pr46_12_2, pr46_12_2i, by decide +kernel⟩

private def pr47_12_2 : Nat → Ticket 47 12 2
  | 0 => entry 465 c342_123_60 c295_111_58
  | _ => entry 5637 c342_123_60 c295_111_58
private def pr47_12_2i : List AQInterval := [⟨1, 322, 2, 6128681, 6992151, 149768705826, 148523938932, 0⟩, ⟨1, 324, 2, 6992152, 8400000, 0, 0, 0⟩]
private theorem pr47_12_2ok : Graded 47 12 2 :=
  ⟨2, pr47_12_2, pr47_12_2i, by decide +kernel⟩

private def pr48_12_2 : Nat → Ticket 48 12 2
  | 0 => entry 465 c342_123_60 c294_111_58
  | _ => entry 3236 c342_123_60 c294_111_58
private def pr48_12_2i : List AQInterval := [⟨1, 325, 2, 6259752, 7273905, 158658733771, 157393322315, 0⟩, ⟨1, 332, 2, 7273906, 8400000, 0, 0, 0⟩]
private theorem pr48_12_2ok : Graded 48 12 2 :=
  ⟨2, pr48_12_2, pr48_12_2i, by decide +kernel⟩

private def pr49_12_2 : Nat → Ticket 49 12 2
  | 0 => entry 465 c342_123_60 c293_111_58
  | _ => entry 4271 c342_123_60 c293_111_58
private def pr49_12_2i : List AQInterval := [⟨0, 329, 2, 6390823, 7508418, 87427898451, 86198434005, 0⟩, ⟨1, 334, 2, 7508419, 8400000, 0, 0, 0⟩]
private theorem pr49_12_2ok : Graded 49 12 2 :=
  ⟨2, pr49_12_2, pr49_12_2i, by decide +kernel⟩

private def pr50_12_2 : Nat → Ticket 50 12 2
  | 0 => entry 465 c342_123_60 c292_111_58
  | _ => entry 3236 c342_123_60 c292_111_58
private def pr50_12_2i : List AQInterval := [⟨0, 329, 2, 6521894, 7655181, 28673228095, 27487425803, 0⟩, ⟨1, 336, 2, 7655182, 8400000, 0, 0, 0⟩]
private theorem pr50_12_2ok : Graded 50 12 2 :=
  ⟨2, pr50_12_2, pr50_12_2i, by decide +kernel⟩

private def pr51_12_2 : Nat → Ticket 51 12 2
  | 0 => entry 457 c345_112_54 c294_100_52
  | _ => entry 2551 c395_123_60 c344_111_58
private def pr51_12_2i : List AQInterval := [⟨0, 334, 2, 6652965, 7500945, 23223744102, 22172434284, 0⟩, ⟨1, 374, 2, 7500946, 8400000, 156684455112, 155197066275, 0⟩]
private theorem pr51_12_2ok : Graded 51 12 2 :=
  ⟨2, pr51_12_2, pr51_12_2i, by decide +kernel⟩

private def pr52_12_2 : Nat → Ticket 52 12 2
  | _ => entry 2712 c378_136_64 c326_124_62
private def pr52_12_2i : List AQInterval := [⟨0, 349, 2, 6784036, 7656382, 246231062760, 244599488780, 0⟩, ⟨0, 363, 2, 7656383, 8400000, 0, 0, 0⟩]
private theorem pr52_12_2ok : Graded 52 12 2 :=
  ⟨1, pr52_12_2, pr52_12_2i, by decide +kernel⟩

private def pr53_12_2 : Nat → Ticket 53 12 2
  | 0 => entry 457 c345_112_54 c292_100_52
  | _ => entry 2193 c395_123_60 c342_111_58
private def pr53_12_2i : List AQInterval := [⟨0, 336, 2, 6915107, 7660955, 0, 0, 0⟩, ⟨1, 376, 2, 7660956, 8400000, 133779005112, 132299404128, 0⟩]
private theorem pr53_12_2ok : Graded 53 12 2 :=
  ⟨2, pr53_12_2, pr53_12_2i, by decide +kernel⟩

private def pr54_12_2 : Nat → Ticket 54 12 2
  | 0 => entry 514 c378_136_64 c324_124_62
  | _ => entry 3579 c378_136_64 c324_124_62
private def pr54_12_2i : List AQInterval := [⟨1, 361, 2, 7046178, 8257795, 266260022326, 264549381703, 0⟩, ⟨1, 370, 2, 8257796, 8400000, 0, 0, 0⟩]
private theorem pr54_12_2ok : Graded 54 12 2 :=
  ⟨2, pr54_12_2, pr54_12_2i, by decide +kernel⟩

private def pr55_12_2 : Nat → Ticket 55 12 2
  | _ => entry 514 c378_136_64 c323_124_62
private def pr55_12_2i : List AQInterval := [⟨0, 362, 2, 7177249, 8400000, 161475917240, 159836788715, 0⟩]
private theorem pr55_12_2ok : Graded 55 12 2 :=
  ⟨1, pr55_12_2, pr55_12_2i, by decide +kernel⟩

private def pr56_12_2 : Nat → Ticket 56 12 2
  | 0 => entry 498 c375_123_60 c319_111_58
  | _ => entry 998 c375_123_60 c319_111_58
private def pr56_12_2i : List AQInterval := [⟨1, 362, 2, 7308320, 8400000, 72310165533, 70939690371, 0⟩]
private theorem pr56_12_2ok : Graded 56 12 2 :=
  ⟨2, pr56_12_2, pr56_12_2i, by decide +kernel⟩

private def pr57_12_2 : Nat → Ticket 57 12 2
  | _ => entry 498 c375_123_60 c318_111_58
private def pr57_12_2i : List AQInterval := [⟨0, 361, 2, 7439391, 8400000, 0, 0, 0⟩]
private theorem pr57_12_2ok : Graded 57 12 2 :=
  ⟨1, pr57_12_2, pr57_12_2i, by decide +kernel⟩

private def pr58_12_2 : Nat → Ticket 58 12 2
  | _ => entry 514 c378_136_64 c320_124_62
private def pr58_12_2i : List AQInterval := [⟨0, 362, 2, 7570462, 8400000, 0, 0, 0⟩]
private theorem pr58_12_2ok : Graded 58 12 2 :=
  ⟨1, pr58_12_2, pr58_12_2i, by decide +kernel⟩

private def pr59_12_2 : Nat → Ticket 59 12 2
  | _ => entry 514 c391_123_60 c332_111_58
private def pr59_12_2i : List AQInterval := [⟨0, 375, 2, 7701533, 8400000, 66202444020, 64776905773, 0⟩]
private theorem pr59_12_2ok : Graded 59 12 2 :=
  ⟨1, pr59_12_2, pr59_12_2i, by decide +kernel⟩

private def pr60_12_2 : Nat → Ticket 60 12 2
  | _ => entry 518 c395_123_60 c335_111_58
private def pr60_12_2i : List AQInterval := [⟨0, 378, 2, 7832604, 8400000, 48575085888, 47149043472, 0⟩]
private theorem pr60_12_2ok : Graded 60 12 2 :=
  ⟨1, pr60_12_2, pr60_12_2i, by decide +kernel⟩

theorem group_12_2 (d : Nat) (h1 : 10 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 12 2) : Graded d 12 2 := by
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
  | 10 => exact pr10_12_2ok
  | 11 => exact pr11_12_2ok
  | 12 => exact pr12_12_2ok
  | 13 => exact pr13_12_2ok
  | 14 => exact pr14_12_2ok
  | 15 => exact pr15_12_2ok
  | 16 => exact pr16_12_2ok
  | 17 => exact pr17_12_2ok
  | 18 => exact pr18_12_2ok
  | 19 => exact pr19_12_2ok
  | 20 => exact pr20_12_2ok
  | 21 => exact pr21_12_2ok
  | 22 => exact pr22_12_2ok
  | 23 => exact pr23_12_2ok
  | 24 => exact pr24_12_2ok
  | 25 => exact pr25_12_2ok
  | 26 => exact pr26_12_2ok
  | 27 => exact pr27_12_2ok
  | 28 => exact pr28_12_2ok
  | 29 => exact pr29_12_2ok
  | 30 => exact pr30_12_2ok
  | 31 => exact pr31_12_2ok
  | 32 => exact pr32_12_2ok
  | 33 => exact pr33_12_2ok
  | 34 => exact pr34_12_2ok
  | 35 => exact pr35_12_2ok
  | 36 => exact pr36_12_2ok
  | 37 => exact pr37_12_2ok
  | 38 => exact pr38_12_2ok
  | 39 => exact pr39_12_2ok
  | 40 => exact pr40_12_2ok
  | 41 => exact pr41_12_2ok
  | 42 => exact pr42_12_2ok
  | 43 => exact pr43_12_2ok
  | 44 => exact pr44_12_2ok
  | 45 => exact pr45_12_2ok
  | 46 => exact pr46_12_2ok
  | 47 => exact pr47_12_2ok
  | 48 => exact pr48_12_2ok
  | 49 => exact pr49_12_2ok
  | 50 => exact pr50_12_2ok
  | 51 => exact pr51_12_2ok
  | 52 => exact pr52_12_2ok
  | 53 => exact pr53_12_2ok
  | 54 => exact pr54_12_2ok
  | 55 => exact pr55_12_2ok
  | 56 => exact pr56_12_2ok
  | 57 => exact pr57_12_2ok
  | 58 => exact pr58_12_2ok
  | 59 => exact pr59_12_2ok
  | 60 => exact pr60_12_2ok
  | _ + 61 => omega

end
end Koala7049
