import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr5_8_3 : Nat → Ticket 5 8 3
  | 0 => entry 558 c435_123_60 c430_115_57
  | 1 => entry 4234 c435_123_60 c430_115_57
  | 2 => entry 6351 c435_123_60 c430_115_57
  | _ => entry 6468 c432_136_64 c427_128_61
private def pr5_8_3i : List AQInterval := [⟨0, 349, 7, 637802, 950366, 0, 0, 0⟩, ⟨0, 356, 6, 950367, 1288583, 151717340273, 142110816413, 0⟩, ⟨1, 360, 6, 1288584, 1743391, 0, 0, 0⟩, ⟨2, 365, 5, 1743392, 2590674, 162632258222, 156925604651, 0⟩, ⟨3, 317, 0, 2590675, 8400000, 0, 0, 0⟩]
private theorem pr5_8_3ok : Graded 5 8 3 :=
  ⟨4, pr5_8_3, pr5_8_3i, by decide +kernel⟩

private def pr6_8_3 : Nat → Ticket 6 8 3
  | 0 => entry 558 c435_123_60 c429_115_57
  | 1 => entry 6468 c432_136_64 c426_128_61
  | _ => entry 6088 c412_123_60 c406_115_57
private def pr6_8_3i : List AQInterval := [⟨0, 350, 6, 768873, 1092839, 203486706609, 192668527603, 0⟩, ⟨0, 361, 6, 1092840, 1443868, 86658571629, 78481534413, 0⟩, ⟨1, 360, 6, 1443869, 1957993, 170710436586, 160101366645, 0⟩, ⟨2, 341, 4, 1957994, 2862162, 513917817611, 506864718328, 0⟩, ⟨1, 317, 0, 2862163, 8400000, 0, 0, 0⟩]
private theorem pr6_8_3ok : Graded 6 8 3 :=
  ⟨3, pr6_8_3, pr6_8_3i, by decide +kernel⟩

private def pr7_8_3 : Nat → Ticket 7 8 3
  | 0 => entry 586 c450_136_64 c443_128_61
  | 1 => entry 4084 c450_136_64 c443_128_61
  | 2 => entry 6284 c395_123_60 c388_115_57
  | _ => entry 7114 c450_136_64 c443_128_61
private def pr7_8_3i : List AQInterval := [⟨0, 371, 7, 899944, 1194622, 114731498839, 94502282520, 0⟩, ⟨0, 382, 7, 1194623, 1471322, 0, 0, 0⟩, ⟨1, 376, 6, 1471323, 1823065, 219162863163, 207591358054, 0⟩, ⟨2, 335, 5, 1823066, 2489934, 53594289849, 48067620678, 0⟩, ⟨3, 340, 1, 2489935, 8400000, 1987047483036, 1984692984744, 0⟩]
private theorem pr7_8_3ok : Graded 7 8 3 :=
  ⟨4, pr7_8_3, pr7_8_3i, by decide +kernel⟩

private def pr8_8_3 : Nat → Ticket 8 8 3
  | 0 => entry 558 c435_123_60 c427_115_57
  | 1 => entry 6088 c412_123_60 c404_115_57
  | 2 => entry 8776 c391_123_60 c383_115_57
  | _ => entry 9702 c432_136_64 c424_128_61
private def pr8_8_3i : List AQInterval := [⟨0, 359, 6, 1031015, 1383615, 118129082030, 103280741321, 0⟩, ⟨0, 371, 6, 1383616, 1736683, 5541176574, 0, 0⟩, ⟨1, 346, 5, 1736684, 2356673, 192678730423, 183463619664, 0⟩, ⟨2, 334, 4, 2356674, 3738992, 226042858420, 222001716967, 0⟩, ⟨3, 317, 0, 3738993, 8400000, 0, 0, 0⟩]
private theorem pr8_8_3ok : Graded 8 8 3 :=
  ⟨4, pr8_8_3, pr8_8_3i, by decide +kernel⟩

private def pr9_8_3 : Nat → Ticket 9 8 3
  | 0 => entry 558 c435_123_60 c426_115_57
  | 1 => entry 5851 c391_123_60 c382_115_57
  | 2 => entry 8776 c391_123_60 c382_115_57
  | _ => entry 9702 c432_136_64 c423_128_61
private def pr9_8_3i : List AQInterval := [⟨0, 363, 6, 1162086, 1504919, 59308192267, 52471711142, 0⟩, ⟨0, 375, 6, 1504920, 1839970, 0, 0, 0⟩, ⟨1, 333, 5, 1839971, 2403790, 110114797822, 103317712970, 0⟩, ⟨2, 335, 4, 2403791, 3713272, 259675770316, 255141208747, 0⟩, ⟨3, 317, 0, 3713273, 8400000, 0, 0, 0⟩]
private theorem pr9_8_3ok : Graded 9 8 3 :=
  ⟨4, pr9_8_3, pr9_8_3i, by decide +kernel⟩

private def pr10_8_3 : Nat → Ticket 10 8 3
  | 0 => entry 543 c431_112_54 c421_104_51
  | 1 => entry 3784 c431_112_54 c421_104_51
  | 2 => entry 4695 c398_112_54 c388_104_51
  | _ => entry 6766 c311_112_54 c301_104_51
private def pr10_8_3i : List AQInterval := [⟨0, 365, 6, 1293157, 1559403, 0, 0, 0⟩, ⟨1, 355, 5, 1559404, 1876726, 104262858880, 94835059015, 0⟩, ⟨2, 340, 5, 1876727, 2346800, 0, 0, 0⟩, ⟨3, 275, 4, 2346801, 3236307, 0, 0, 0⟩, ⟨3, 228, 0, 3236308, 8400000, 0, 0, 0⟩]
private theorem pr10_8_3ok : Graded 10 8 3 :=
  ⟨4, pr10_8_3, pr10_8_3i, by decide +kernel⟩

private def pr11_8_3 : Nat → Ticket 11 8 3
  | 0 => entry 558 c435_123_60 c424_115_57
  | 1 => entry 4234 c435_123_60 c424_115_57
  | 2 => entry 5851 c391_123_60 c380_115_57
  | _ => entry 6468 c432_136_64 c421_128_61
private def pr11_8_3i : List AQInterval := [⟨0, 372, 6, 1424228, 1761767, 6831498743, 8748639, 0⟩, ⟨1, 374, 6, 1761768, 2041132, 0, 0, 0⟩, ⟨2, 339, 5, 2041133, 2619474, 36600773895, 31637361729, 0⟩, ⟨2, 341, 4, 2619475, 3517466, 248597189236, 243470762656, 0⟩, ⟨3, 317, 0, 3517467, 8400000, 0, 0, 0⟩]
private theorem pr11_8_3ok : Graded 11 8 3 :=
  ⟨4, pr11_8_3, pr11_8_3i, by decide +kernel⟩

private def pr12_8_3 : Nat → Ticket 12 8 3
  | 0 => entry 582 c450_132_66 c438_124_63
  | 1 => entry 5047 c417_132_66 c405_124_63
  | 2 => entry 7030 c447_132_66 c435_124_63
  | _ => entry 6052 c367_132_66 c355_124_63
private def pr12_8_3i : List AQInterval := [⟨0, 388, 6, 1555299, 1891607, 93842527840, 79441844464, 0⟩, ⟨0, 399, 6, 1891608, 2206810, 2381442443, 0, 0⟩, ⟨1, 363, 5, 2206811, 2690788, 218026357825, 204354048470, 0⟩, ⟨2, 398, 5, 2690789, 3522040, 0, 0, 0⟩, ⟨3, 270, 0, 3522041, 8400000, 235040495596, 234743623631, 0⟩]
private theorem pr12_8_3ok : Graded 12 8 3 :=
  ⟨4, pr12_8_3, pr12_8_3i, by decide +kernel⟩

private def pr13_8_3 : Nat → Ticket 13 8 3
  | 0 => entry 582 c450_132_66 c437_124_63
  | 1 => entry 5159 c429_132_66 c416_124_63
  | _ => entry 6052 c367_132_66 c354_124_63
private def pr13_8_3i : List AQInterval := [⟨0, 392, 6, 1686370, 2010023, 24308620604, 16009521775, 0⟩, ⟨0, 403, 6, 2010024, 2305868, 0, 0, 0⟩, ⟨1, 374, 5, 2305869, 2799208, 178291674698, 166981482480, 0⟩, ⟨2, 327, 4, 2799209, 3648402, 263748625531, 255956398392, 0⟩, ⟨2, 270, 0, 3648403, 8400000, 1310339842936, 1309781451640, 0⟩]
private theorem pr13_8_3ok : Graded 13 8 3 :=
  ⟨3, pr13_8_3, pr13_8_3i, by decide +kernel⟩

private def pr14_8_3 : Nat → Ticket 14 8 3
  | 0 => entry 582 c450_132_66 c436_124_63
  | 1 => entry 5326 c447_132_66 c433_124_63
  | _ => entry 6052 c367_132_66 c353_124_63
private def pr14_8_3i : List AQInterval := [⟨0, 396, 6, 1817441, 2124599, 32831084305, 23463301108, 0⟩, ⟨0, 407, 6, 2124600, 2394004, 0, 0, 0⟩, ⟨1, 389, 5, 2394005, 2874715, 190907727495, 180540937480, 0⟩, ⟨2, 329, 4, 2874716, 3737080, 241947795376, 232936148471, 0⟩, ⟨2, 268, 0, 3737081, 8400000, 1625665152669, 1625080875540, 0⟩]
private theorem pr14_8_3ok : Graded 14 8 3 :=
  ⟨3, pr14_8_3, pr14_8_3i, by decide +kernel⟩

private def pr15_8_3 : Nat → Ticket 15 8 3
  | 0 => entry 586 c450_136_64 c435_128_61
  | 1 => entry 5211 c430_136_64 c415_128_61
  | _ => entry 6235 c378_136_64 c363_128_61
private def pr15_8_3i : List AQInterval := [⟨0, 401, 6, 1948512, 2259458, 44928231316, 35678155659, 0⟩, ⟨0, 411, 6, 2259459, 2528071, 0, 0, 0⟩, ⟨1, 381, 5, 2528072, 3013146, 205393751408, 191356318307, 0⟩, ⟨2, 340, 4, 3013147, 3888405, 317399431325, 308179163210, 0⟩, ⟨2, 276, 0, 3888406, 8400000, 1858908244279, 1858234552734, 0⟩]
private theorem pr15_8_3ok : Graded 15 8 3 :=
  ⟨3, pr15_8_3, pr15_8_3i, by decide +kernel⟩

private def pr16_8_3 : Nat → Ticket 16 8 3
  | 0 => entry 543 c431_112_54 c415_104_51
  | 1 => entry 4695 c398_112_54 c382_104_51
  | 2 => entry 5361 c330_112_54 c314_104_51
  | _ => entry 6766 c311_112_54 c295_104_51
private def pr16_8_3i : List AQInterval := [⟨0, 380, 5, 2079583, 2390160, 29274507764, 24563932027, 0⟩, ⟨1, 353, 5, 2390161, 2621890, 0, 0, 0⟩, ⟨2, 295, 4, 2621891, 3185453, 34479218126, 31160030702, 0⟩, ⟨3, 276, 3, 3185454, 4475028, 150781584140, 147907798148, 0⟩, ⟨3, 228, 0, 4475029, 8400000, 0, 0, 0⟩]
private theorem pr16_8_3ok : Graded 16 8 3 :=
  ⟨4, pr16_8_3, pr16_8_3i, by decide +kernel⟩

private def pr17_8_3 : Nat → Ticket 17 8 3
  | 0 => entry 523 c400_123_60 c383_115_57
  | 1 => entry 3904 c437_123_60 c420_115_57
  | 2 => entry 4961 c417_123_60 c400_115_57
  | 3 => entry 6102 c380_123_60 c363_115_57
  | _ => entry 7440 c342_123_60 c325_115_57
private def pr17_8_3i : List AQInterval := [⟨0, 360, 5, 2210654, 2452015, 147694540313, 136965313461, 0⟩, ⟨1, 384, 5, 2452016, 2733699, 41887025952, 34771557871, 0⟩, ⟨2, 377, 5, 2733700, 3131469, 0, 0, 0⟩, ⟨3, 344, 4, 3131470, 4037192, 49810760565, 45480195585, 0⟩, ⟨4, 269, 1, 4037193, 8400000, 927482180548, 926360050584, 0⟩]
private theorem pr17_8_3ok : Graded 17 8 3 :=
  ⟨5, pr17_8_3, pr17_8_3i, by decide +kernel⟩

private def pr18_8_3 : Nat → Ticket 18 8 3
  | 0 => entry 523 c400_123_60 c382_115_57
  | 1 => entry 3993 c450_123_60 c432_115_57
  | 2 => entry 4373 c353_123_60 c335_115_57
  | 3 => entry 6349 c400_123_60 c382_115_57
  | _ => entry 5637 c342_123_60 c324_115_57
private def pr18_8_3i : List AQInterval := [⟨0, 364, 5, 2341725, 2632604, 74065272044, 66729570445, 0⟩, ⟨1, 399, 5, 2632605, 2937979, 17242601232, 9919612987, 0⟩, ⟨2, 320, 4, 2937980, 3434960, 135091892319, 126026747285, 0⟩, ⟨3, 366, 4, 3434961, 4448612, 2492235467, 0, 0⟩, ⟨4, 251, 0, 4448613, 8400000, 1149071235201, 1148662345384, 0⟩]
private theorem pr18_8_3ok : Graded 18 8 3 :=
  ⟨5, pr18_8_3, pr18_8_3i, by decide +kernel⟩

private def pr19_8_3 : Nat → Ticket 19 8 3
  | 0 => entry 535 c412_123_60 c393_115_57
  | 1 => entry 4312 c432_136_64 c413_128_61
  | 2 => entry 5670 c375_123_60 c356_115_57
  | 3 => entry 8505 c375_123_60 c356_115_57
  | _ => entry 9702 c432_136_64 c413_128_61
private def pr19_8_3i : List AQInterval := [⟨0, 377, 5, 2472796, 2788239, 51350140526, 44268824379, 0⟩, ⟨1, 390, 5, 2788240, 3138942, 137167654940, 128780414567, 0⟩, ⟨2, 341, 4, 3138943, 3912151, 97520720657, 92040041254, 0⟩, ⟨3, 336, 3, 3912152, 5754106, 290058315511, 285875422056, 0⟩, ⟨4, 317, 0, 5754107, 8400000, 0, 0, 0⟩]
private theorem pr19_8_3ok : Graded 19 8 3 :=
  ⟨5, pr19_8_3, pr19_8_3i, by decide +kernel⟩

private def pr20_8_3 : Nat → Ticket 20 8 3
  | 0 => entry 535 c412_123_60 c392_115_57
  | 1 => entry 4312 c432_136_64 c412_128_61
  | 2 => entry 5851 c391_123_60 c371_115_57
  | 3 => entry 9051 c394_136_64 c374_128_61
  | _ => entry 9702 c432_136_64 c412_128_61
private def pr20_8_3i : List AQInterval := [⟨0, 380, 5, 2603867, 2896494, 972598633, 0, 0⟩, ⟨1, 393, 5, 2896495, 3257210, 71590001130, 64752882718, 0⟩, ⟨2, 355, 4, 3257211, 4033673, 114263007296, 108818139117, 0⟩, ⟨3, 351, 3, 4033674, 5892750, 540422952227, 533669394922, 0⟩, ⟨4, 317, 0, 5892751, 8400000, 0, 0, 0⟩]
private theorem pr20_8_3ok : Graded 20 8 3 :=
  ⟨5, pr20_8_3, pr20_8_3i, by decide +kernel⟩

private def pr21_8_3 : Nat → Ticket 21 8 3
  | 0 => entry 535 c412_123_60 c391_115_57
  | 1 => entry 4312 c432_136_64 c411_128_61
  | 2 => entry 5851 c391_123_60 c370_115_57
  | 3 => entry 8505 c375_123_60 c354_115_57
  | _ => entry 9702 c432_136_64 c411_128_61
private def pr21_8_3i : List AQInterval := [⟨0, 384, 5, 2734938, 2999170, 0, 0, 0⟩, ⟨1, 396, 5, 2999171, 3361244, 29033246889, 20421191402, 0⟩, ⟨2, 357, 4, 3361245, 4133934, 69013402315, 64427062792, 0⟩, ⟨3, 340, 3, 4133935, 5981246, 242490338712, 238672092249, 0⟩, ⟨4, 317, 0, 5981247, 8400000, 0, 0, 0⟩]
private theorem pr21_8_3ok : Graded 21 8 3 :=
  ⟨5, pr21_8_3, pr21_8_3i, by decide +kernel⟩

private def pr22_8_3 : Nat → Ticket 22 8 3
  | 0 => entry 541 c406_135_66 c384_127_63
  | 1 => entry 4081 c450_135_66 c428_127_63
  | 2 => entry 4800 c387_135_66 c365_127_63
  | 3 => entry 6815 c427_135_66 c405_127_63
  | _ => entry 6197 c375_135_66 c353_127_63
private def pr22_8_3i : List AQInterval := [⟨0, 383, 5, 2866009, 3141062, 91635859930, 82937054091, 0⟩, ⟨1, 413, 5, 3141063, 3467697, 0, 0, 0⟩, ⟨2, 357, 4, 3467698, 4119179, 179822355302, 173397744356, 0⟩, ⟨3, 401, 4, 4119180, 5260789, 0, 0, 0⟩, ⟨4, 276, 0, 5260790, 8400000, 76385489065, 76219975254, 0⟩]
private theorem pr22_8_3ok : Graded 22 8 3 :=
  ⟨5, pr22_8_3, pr22_8_3i, by decide +kernel⟩

private def pr23_8_3 : Nat → Ticket 23 8 3
  | 0 => entry 562 c427_135_66 c404_127_63
  | 1 => entry 3092 c450_135_66 c427_127_63
  | 2 => entry 4800 c387_135_66 c364_127_63
  | 3 => entry 6197 c375_135_66 c352_127_63
  | _ => entry 8180 c375_135_66 c352_127_63
private def pr23_8_3i : List AQInterval := [⟨0, 402, 5, 2997080, 3298786, 82336780052, 73615697328, 0⟩, ⟨1, 419, 5, 3298787, 3578158, 0, 0, 0⟩, ⟨2, 359, 4, 3578159, 4239727, 100551828435, 95229137883, 0⟩, ⟨3, 342, 3, 4239728, 5608483, 397504799328, 389513679332, 0⟩, ⟨4, 276, 0, 5608484, 8400000, 0, 0, 0⟩]
private theorem pr23_8_3ok : Graded 23 8 3 :=
  ⟨5, pr23_8_3, pr23_8_3i, by decide +kernel⟩

private def pr24_8_3 : Nat → Ticket 24 8 3
  | 0 => entry 449 c337_112_54 c313_104_51
  | 1 => entry 3425 c380_112_54 c356_104_51
  | 2 => entry 5126 c311_112_54 c287_104_51
  | 3 => entry 7876 c380_112_54 c356_104_51
  | _ => entry 8931 c311_112_54 c287_104_51
private def pr24_8_3i : List AQInterval := [⟨0, 322, 4, 3128151, 3377846, 32960220452, 28260725019, 0⟩, ⟨1, 350, 4, 3377847, 3668891, 15916190351, 12583242061, 0⟩, ⟨2, 284, 3, 3668892, 4498300, 105622672451, 102654755625, 0⟩, ⟨3, 349, 3, 4498301, 6162778, 74053566144, 71222402265, 0⟩, ⟨4, 228, 0, 6162779, 8400000, 0, 0, 0⟩]
private theorem pr24_8_3ok : Graded 24 8 3 :=
  ⟨5, pr24_8_3, pr24_8_3i, by decide +kernel⟩

private def pr25_8_3 : Nat → Ticket 25 8 3
  | 0 => entry 566 c430_136_64 c405_128_61
  | 1 => entry 3579 c378_136_64 c353_128_61
  | 2 => entry 5012 c409_136_64 c384_128_61
  | 3 => entry 6235 c378_136_64 c353_128_61
  | _ => entry 10863 c378_136_64 c353_128_61
private def pr25_8_3i : List AQInterval := [⟨0, 412, 5, 3259222, 3584234, 349063690, 0, 0⟩, ⟨1, 353, 4, 3584235, 3981082, 181111127560, 173724302282, 0⟩, ⟨2, 385, 4, 3981083, 4786080, 30615840850, 25573480811, 0⟩, ⟨3, 356, 3, 4786081, 6568746, 165341357089, 161437815300, 0⟩, ⟨4, 278, 0, 6568747, 8400000, 0, 0, 0⟩]
private theorem pr25_8_3ok : Graded 25 8 3 :=
  ⟨5, pr25_8_3, pr25_8_3i, by decide +kernel⟩

private def pr26_8_3 : Nat → Ticket 26 8 3
  | 0 => entry 574 c439_135_66 c413_127_63
  | 1 => entry 3637 c387_135_66 c361_127_63
  | 2 => entry 5075 c417_135_66 c391_127_63
  | 3 => entry 8363 c387_135_66 c361_127_63
  | _ => entry 10797 c375_135_66 c349_127_63
private def pr26_8_3i : List AQInterval := [⟨0, 422, 5, 3390293, 3665149, 0, 0, 0⟩, ⟨1, 361, 4, 3665150, 4071470, 142389845843, 135871519620, 0⟩, ⟨2, 392, 4, 4071471, 4830473, 6425415765, 1358351786, 0⟩, ⟨3, 359, 3, 4830474, 6819607, 79980325002, 76200270702, 0⟩, ⟨4, 276, 0, 6819608, 8400000, 0, 0, 0⟩]
private theorem pr26_8_3ok : Graded 26 8 3 :=
  ⟨5, pr26_8_3, pr26_8_3i, by decide +kernel⟩

private def pr27_8_3 : Nat → Ticket 27 8 3
  | 0 => entry 476 c353_123_60 c326_115_57
  | 1 => entry 4623 c380_123_60 c353_115_57
  | 2 => entry 5637 c342_123_60 c315_115_57
  | _ => entry 7440 c342_123_60 c315_115_57
private def pr27_8_3i : List AQInterval := [⟨0, 342, 4, 3521364, 3879426, 26427295562, 22708011789, 0⟩, ⟨1, 360, 4, 3879427, 4344314, 0, 0, 0⟩, ⟨2, 319, 3, 4344315, 5606121, 49702949384, 47049843514, 0⟩, ⟨3, 280, 1, 5606122, 8400000, 807166245777, 805950368734, 0⟩]
private theorem pr27_8_3ok : Graded 27 8 3 :=
  ⟨4, pr27_8_3, pr27_8_3i, by decide +kernel⟩

private def pr28_8_3 : Nat → Ticket 28 8 3
  | 0 => entry 486 c363_123_60 c335_115_57
  | 1 => entry 4623 c380_123_60 c352_115_57
  | 2 => entry 5772 c353_123_60 c325_115_57
  | _ => entry 7440 c342_123_60 c314_115_57
private def pr28_8_3i : List AQInterval := [⟨0, 353, 4, 3652435, 4055742, 15929128266, 12070105742, 0⟩, ⟨1, 364, 4, 4055743, 4489170, 0, 0, 0⟩, ⟨2, 329, 3, 4489171, 5760070, 52473425273, 49701970238, 0⟩, ⟨3, 281, 1, 5760071, 8400000, 790811627399, 789604491576, 0⟩]
private theorem pr28_8_3ok : Graded 28 8 3 :=
  ⟨4, pr28_8_3, pr28_8_3i, by decide +kernel⟩

private def pr29_8_3 : Nat → Ticket 29 8 3
  | 0 => entry 498 c375_123_60 c346_115_57
  | 1 => entry 4180 c415_136_64 c386_128_61
  | 2 => entry 5670 c375_123_60 c346_115_57
  | _ => entry 9702 c432_136_64 c403_128_61
private def pr29_8_3i : List AQInterval := [⟨0, 365, 4, 3783506, 4175156, 32054136699, 26472946505, 0⟩, ⟨1, 394, 4, 4175157, 4797705, 48390668596, 42170655327, 0⟩, ⟨2, 353, 3, 4797706, 6166364, 132625260483, 128465714660, 0⟩, ⟨3, 349, 1, 6166365, 8400000, 1534729500353, 1530677955701, 0⟩]
private theorem pr29_8_3ok : Graded 29 8 3 :=
  ⟨4, pr29_8_3, pr29_8_3i, by decide +kernel⟩

private def pr30_8_3 : Nat → Ticket 30 8 3
  | 0 => entry 514 c378_136_64 c348_128_61
  | 1 => entry 3871 c420_136_64 c390_128_61
  | 2 => entry 6235 c378_136_64 c348_128_61
  | _ => entry 8230 c378_136_64 c348_128_61
private def pr30_8_3i : List AQInterval := [⟨0, 370, 4, 3914577, 4399920, 92156602441, 86023722166, 0⟩, ⟨1, 403, 4, 4399921, 5011354, 0, 0, 0⟩, ⟨2, 357, 3, 5011355, 6619078, 53255722976, 49940169947, 0⟩, ⟨3, 278, 0, 6619079, 8400000, 303797503958, 303608340728, 0⟩]
private theorem pr30_8_3ok : Graded 30 8 3 :=
  ⟨4, pr30_8_3, pr30_8_3i, by decide +kernel⟩

private def pr31_8_3 : Nat → Ticket 31 8 3
  | 0 => entry 514 c378_136_64 c347_128_61
  | 1 => entry 3948 c430_136_64 c399_128_61
  | 2 => entry 6235 c378_136_64 c347_128_61
  | _ => entry 8230 c378_136_64 c347_128_61
private def pr31_8_3i : List AQInterval := [⟨0, 373, 4, 4045648, 4575790, 10150507873, 4327874203, 0⟩, ⟨1, 414, 4, 4575791, 5178674, 0, 0, 0⟩, ⟨2, 360, 3, 5178675, 6816564, 0, 0, 0⟩, ⟨3, 278, 0, 6816565, 8400000, 0, 0, 0⟩]
private theorem pr31_8_3ok : Graded 31 8 3 :=
  ⟨4, pr31_8_3, pr31_8_3i, by decide +kernel⟩

private def pr32_8_3 : Nat → Ticket 32 8 3
  | 0 => entry 518 c395_123_60 c363_115_57
  | 1 => entry 4198 c345_112_54 c313_104_51
  | 2 => entry 6284 c395_123_60 c363_115_57
  | _ => entry 9390 c450_136_64 c418_128_61
private def pr32_8_3i : List AQInterval := [⟨0, 387, 4, 4176719, 4433932, 17588566912, 13139049418, 0⟩, ⟨1, 322, 3, 4433933, 5055386, 88785101812, 85466535403, 0⟩, ⟨2, 369, 3, 5055387, 6315133, 145962347936, 141868312942, 0⟩, ⟨3, 432, 3, 6315134, 8400000, 0, 0, 0⟩]
private theorem pr32_8_3ok : Graded 32 8 3 :=
  ⟨4, pr32_8_3, pr32_8_3i, by decide +kernel⟩

private def pr33_8_3 : Nat → Ticket 33 8 3
  | 0 => entry 423 c311_112_54 c278_104_51
  | 1 => entry 4212 c346_112_54 c313_104_51
  | _ => entry 6766 c311_112_54 c278_104_51
private def pr33_8_3i : List AQInterval := [⟨0, 305, 3, 4307790, 4920876, 35185452628, 32877557827, 0⟩, ⟨1, 333, 3, 4920877, 5792095, 0, 0, 0⟩, ⟨2, 290, 2, 5792096, 8400000, 41220362043, 39837698368, 0⟩]
private theorem pr33_8_3ok : Graded 33 8 3 :=
  ⟨3, pr33_8_3, pr33_8_3i, by decide +kernel⟩

private def pr34_8_3 : Nat → Ticket 34 8 3
  | 0 => entry 537 c401_136_64 c367_128_61
  | 1 => entry 4724 c378_136_64 c344_128_61
  | _ => entry 6235 c378_136_64 c344_128_61
private def pr34_8_3i : List AQInterval := [⟨0, 399, 4, 4438861, 4974441, 0, 0, 0⟩, ⟨1, 356, 3, 4974442, 6093097, 160886846387, 156882790593, 0⟩, ⟨2, 342, 2, 6093098, 8400000, 591787266317, 584214068552, 0⟩]
private theorem pr34_8_3ok : Graded 34 8 3 :=
  ⟨3, pr34_8_3, pr34_8_3i, by decide +kernel⟩

private def pr35_8_3 : Nat → Ticket 35 8 3
  | 0 => entry 545 c409_136_64 c374_128_61
  | 1 => entry 4724 c378_136_64 c343_128_61
  | _ => entry 6235 c378_136_64 c343_128_61
private def pr35_8_3i : List AQInterval := [⟨0, 408, 4, 4569932, 5097126, 0, 0, 0⟩, ⟨1, 358, 3, 5097127, 6247370, 101831674335, 97915045473, 0⟩, ⟨2, 344, 2, 6247371, 8400000, 508184899506, 503759418782, 0⟩]
private theorem pr35_8_3ok : Graded 35 8 3 :=
  ⟨3, pr35_8_3, pr35_8_3i, by decide +kernel⟩

private def pr36_8_3 : Nat → Ticket 36 8 3
  | 0 => entry 556 c420_136_64 c384_128_61
  | 1 => entry 3579 c378_136_64 c342_128_61
  | _ => entry 8230 c378_136_64 c342_128_61
private def pr36_8_3i : List AQInterval := [⟨0, 419, 4, 4701003, 5206441, 12232384518, 6690311005, 0⟩, ⟨1, 361, 3, 5206442, 6228303, 77541739989, 73924381261, 0⟩, ⟨2, 342, 2, 6228304, 8400000, 506301195360, 501743495473, 0⟩]
private theorem pr36_8_3ok : Graded 36 8 3 :=
  ⟨3, pr36_8_3, pr36_8_3i, by decide +kernel⟩

private def pr37_8_3 : Nat → Ticket 37 8 3
  | 0 => entry 2632 c367_132_66 c330_124_63
  | 1 => entry 4585 c367_132_66 c330_124_63
  | _ => entry 6052 c367_132_66 c330_124_63
private def pr37_8_3i : List AQInterval := [⟨0, 346, 3, 4832074, 5332759, 236903119115, 229949816734, 0⟩, ⟨1, 354, 3, 5332760, 6426752, 0, 0, 0⟩, ⟨2, 340, 2, 6426753, 8400000, 434033193745, 429627122743, 0⟩]
private theorem pr37_8_3ok : Graded 37 8 3 :=
  ⟨3, pr37_8_3, pr37_8_3i, by decide +kernel⟩

private def pr38_8_3 : Nat → Ticket 38 8 3
  | 0 => entry 2695 c375_135_66 c337_127_63
  | _ => entry 4695 c375_135_66 c337_127_63
private def pr38_8_3i : List AQInterval := [⟨0, 354, 3, 4963145, 5515641, 253189498423, 246583267740, 0⟩, ⟨1, 363, 3, 5515642, 6676124, 0, 0, 0⟩, ⟨1, 350, 2, 6676125, 8400000, 483180089178, 477863472524, 0⟩]
private theorem pr38_8_3ok : Graded 38 8 3 :=
  ⟨2, pr38_8_3, pr38_8_3i, by decide +kernel⟩

private def pr39_8_3 : Nat → Ticket 39 8 3
  | 0 => entry 499 c367_132_66 c328_124_63
  | 1 => entry 6198 c379_132_66 c340_124_63
  | _ => entry 6052 c367_132_66 c328_124_63
private def pr39_8_3i : List AQInterval := [⟨0, 360, 3, 5094216, 5884051, 202379443088, 197062866680, 0⟩, ⟨1, 371, 3, 5884052, 7157782, 0, 0, 0⟩, ⟨2, 349, 2, 7157783, 8400000, 103322095328, 101217873849, 0⟩]
private theorem pr39_8_3ok : Graded 39 8 3 :=
  ⟨3, pr39_8_3, pr39_8_3i, by decide +kernel⟩

private def pr40_8_3 : Nat → Ticket 40 8 3
  | 0 => entry 510 c375_135_66 c335_127_63
  | 1 => entry 5075 c417_135_66 c377_127_63
  | _ => entry 6197 c375_135_66 c335_127_63
private def pr40_8_3i : List AQInterval := [⟨0, 368, 3, 5225287, 6032397, 233334978406, 224208214342, 0⟩, ⟨1, 403, 3, 6032398, 7325557, 35025849632, 31194179220, 0⟩, ⟨2, 357, 2, 7325558, 8400000, 127977263522, 125720085465, 0⟩]
private theorem pr40_8_3ok : Graded 40 8 3 :=
  ⟨3, pr40_8_3, pr40_8_3i, by decide +kernel⟩

private def pr41_8_3 : Nat → Ticket 41 8 3
  | 0 => entry 4023 c394_136_64 c353_128_61
  | 1 => entry 6270 c415_136_64 c374_128_61
  | _ => entry 9702 c432_136_64 c391_128_61
private def pr41_8_3i : List AQInterval := [⟨0, 373, 3, 5356358, 6082152, 231146913235, 223376340394, 0⟩, ⟨1, 401, 3, 6082153, 7523873, 0, 0, 0⟩, ⟨2, 398, 2, 7523874, 8400000, 636436046034, 630031074414, 0⟩]
private theorem pr41_8_3ok : Graded 41 8 3 :=
  ⟨3, pr41_8_3, pr41_8_3i, by decide +kernel⟩

private def pr42_8_3 : Nat → Ticket 42 8 3
  | 0 => entry 510 c375_135_66 c333_127_63
  | 1 => entry 6567 c406_135_66 c364_127_63
  | _ => entry 8180 c375_135_66 c333_127_63
private def pr42_8_3i : List AQInterval := [⟨0, 372, 3, 5487429, 6418630, 72405101330, 68621165436, 0⟩, ⟨1, 400, 3, 6418631, 7812198, 0, 0, 0⟩, ⟨2, 317, 1, 7812199, 8400000, 927217780262, 925167888299, 0⟩]
private theorem pr42_8_3ok : Graded 42 8 3 :=
  ⟨3, pr42_8_3, pr42_8_3i, by decide +kernel⟩

private def pr43_8_3 : Nat → Ticket 43 8 3
  | 0 => entry 499 c367_132_66 c324_124_63
  | _ => entry 4585 c367_132_66 c324_124_63
private def pr43_8_3i : List AQInterval := [⟨0, 369, 3, 5618500, 6564850, 0, 0, 0⟩, ⟨1, 339, 2, 6564851, 8400000, 411827625052, 404883650461, 0⟩]
private theorem pr43_8_3ok : Graded 43 8 3 :=
  ⟨2, pr43_8_3, pr43_8_3i, by decide +kernel⟩

private def pr44_8_3 : Nat → Ticket 44 8 3
  | 0 => entry 499 c367_132_66 c323_124_63
  | _ => entry 4585 c367_132_66 c323_124_63
private def pr44_8_3i : List AQInterval := [⟨0, 371, 3, 5749571, 6665493, 0, 0, 0⟩, ⟨1, 341, 2, 6665494, 8400000, 399214289843, 393770254943, 0⟩]
private theorem pr44_8_3ok : Graded 44 8 3 :=
  ⟨2, pr44_8_3, pr44_8_3i, by decide +kernel⟩

private def pr45_8_3 : Nat → Ticket 45 8 3
  | 0 => entry 510 c375_135_66 c330_127_63
  | _ => entry 4695 c375_135_66 c330_127_63
private def pr45_8_3i : List AQInterval := [⟨0, 379, 3, 5880642, 6842706, 0, 0, 0⟩, ⟨1, 349, 2, 6842707, 8400000, 429536333013, 423725896857, 0⟩]
private theorem pr45_8_3ok : Graded 45 8 3 :=
  ⟨2, pr45_8_3, pr45_8_3i, by decide +kernel⟩

private def pr46_8_3 : Nat → Ticket 46 8 3
  | 0 => entry 510 c375_135_66 c329_127_63
  | _ => entry 3557 c375_135_66 c329_127_63
private def pr46_8_3i : List AQInterval := [⟨0, 381, 3, 6011713, 6939071, 0, 0, 0⟩, ⟨1, 351, 2, 6939072, 8400000, 431962904425, 424031454762, 0⟩]
private theorem pr46_8_3ok : Graded 46 8 3 :=
  ⟨2, pr46_8_3, pr46_8_3i, by decide +kernel⟩

private def pr47_8_3 : Nat → Ticket 47 8 3
  | 0 => entry 510 c375_135_66 c328_127_63
  | _ => entry 3557 c375_135_66 c328_127_63
private def pr47_8_3i : List AQInterval := [⟨0, 383, 3, 6142784, 7031412, 0, 0, 0⟩, ⟨1, 353, 2, 7031413, 8400000, 453363676392, 441259727982, 0⟩]
private theorem pr47_8_3ok : Graded 47 8 3 :=
  ⟨2, pr47_8_3, pr47_8_3i, by decide +kernel⟩

private def pr48_8_3 : Nat → Ticket 48 8 3
  | 0 => entry 530 c394_136_64 c346_128_61
  | _ => entry 6468 c432_136_64 c384_128_61
private def pr48_8_3i : List AQInterval := [⟨0, 399, 3, 6273855, 7203946, 0, 0, 0⟩, ⟨1, 433, 3, 7203947, 8400000, 0, 0, 0⟩]
private theorem pr48_8_3ok : Graded 48 8 3 :=
  ⟨2, pr48_8_3, pr48_8_3i, by decide +kernel⟩

private def pr49_8_3 : Nat → Ticket 49 8 3
  | _ => entry 3236 c342_123_60 c293_115_57
private def pr49_8_3i : List AQInterval := [⟨0, 317, 2, 6404926, 7541211, 259043835067, 254448307300, 0⟩, ⟨0, 335, 2, 7541212, 8400000, 0, 0, 0⟩]
private theorem pr49_8_3ok : Graded 49 8 3 :=
  ⟨1, pr49_8_3, pr49_8_3i, by decide +kernel⟩

private def pr50_8_3 : Nat → Ticket 50 8 3
  | 0 => entry 530 c394_136_64 c344_128_61
  | _ => entry 4312 c432_136_64 c382_128_61
private def pr50_8_3i : List AQInterval := [⟨0, 403, 3, 6535997, 7396656, 0, 0, 0⟩, ⟨1, 439, 3, 7396657, 8400000, 0, 0, 0⟩]
private theorem pr50_8_3ok : Graded 50 8 3 :=
  ⟨2, pr50_8_3, pr50_8_3i, by decide +kernel⟩

private def pr51_8_3 : Nat → Ticket 51 8 3
  | 0 => entry 3236 c342_123_60 c291_115_57
  | _ => entry 4271 c342_123_60 c291_115_57
private def pr51_8_3i : List AQInterval := [⟨0, 320, 2, 6667068, 8083039, 136111544726, 133910389505, 0⟩, ⟨1, 341, 2, 8083040, 8400000, 0, 0, 0⟩]
private theorem pr51_8_3ok : Graded 51 8 3 :=
  ⟨2, pr51_8_3, pr51_8_3i, by decide +kernel⟩

private def pr52_8_3 : Nat → Ticket 52 8 3
  | 0 => entry 552 c417_135_66 c365_127_63
  | _ => entry 2695 c375_135_66 c323_127_63
private def pr52_8_3i : List AQInterval := [⟨0, 424, 3, 6798139, 7589377, 0, 0, 0⟩, ⟨1, 360, 2, 7589378, 8400000, 181153835252, 178254286814, 0⟩]
private theorem pr52_8_3ok : Graded 52 8 3 :=
  ⟨2, pr52_8_3, pr52_8_3i, by decide +kernel⟩

private def pr53_8_3 : Nat → Ticket 53 8 3
  | _ => entry 3236 c342_123_60 c289_115_57
private def pr53_8_3i : List AQInterval := [⟨0, 323, 2, 6929210, 8400000, 56962333645, 55131020852, 0⟩]
private theorem pr53_8_3ok : Graded 53 8 3 :=
  ⟨1, pr53_8_3, pr53_8_3i, by decide +kernel⟩

private def pr54_8_3 : Nat → Ticket 54 8 3
  | _ => entry 465 c342_123_60 c288_115_57
private def pr54_8_3i : List AQInterval := [⟨0, 331, 2, 7060281, 8400000, 94212234953, 92242270178, 0⟩]
private theorem pr54_8_3ok : Graded 54 8 3 :=
  ⟨1, pr54_8_3, pr54_8_3i, by decide +kernel⟩

private def pr55_8_3 : Nat → Ticket 55 8 3
  | _ => entry 2712 c378_136_64 c323_128_61
private def pr55_8_3i : List AQInterval := [⟨0, 353, 2, 7191352, 8400000, 373349784223, 367998544038, 0⟩]
private theorem pr55_8_3ok : Graded 55 8 3 :=
  ⟨1, pr55_8_3, pr55_8_3i, by decide +kernel⟩

private def pr56_8_3 : Nat → Ticket 56 8 3
  | _ => entry 510 c375_135_66 c319_127_63
private def pr56_8_3i : List AQInterval := [⟨0, 357, 2, 7322423, 8400000, 350675883776, 345644731474, 0⟩]
private theorem pr56_8_3ok : Graded 56 8 3 :=
  ⟨1, pr56_8_3, pr56_8_3i, by decide +kernel⟩

private def pr57_8_3 : Nat → Ticket 57 8 3
  | _ => entry 510 c375_135_66 c318_127_63
private def pr57_8_3i : List AQInterval := [⟨0, 359, 2, 7453494, 8400000, 283191590889, 278931855245, 0⟩]
private theorem pr57_8_3ok : Graded 57 8 3 :=
  ⟨1, pr57_8_3, pr57_8_3i, by decide +kernel⟩

private def pr58_8_3 : Nat → Ticket 58 8 3
  | _ => entry 508 c345_112_54 c287_104_51
private def pr58_8_3i : List AQInterval := [⟨0, 337, 2, 7584565, 8400000, 32652219207, 31022970014, 0⟩]
private theorem pr58_8_3ok : Graded 58 8 3 :=
  ⟨1, pr58_8_3, pr58_8_3i, by decide +kernel⟩

private def pr59_8_3 : Nat → Ticket 59 8 3
  | _ => entry 457 c345_112_54 c286_104_51
private def pr59_8_3i : List AQInterval := [⟨0, 339, 2, 7715636, 8400000, 11518089747, 10020750465, 0⟩]
private theorem pr59_8_3ok : Graded 59 8 3 :=
  ⟨1, pr59_8_3, pr59_8_3i, by decide +kernel⟩

private def pr60_8_3 : Nat → Ticket 60 8 3
  | _ => entry 476 c345_112_54 c285_104_51
private def pr60_8_3i : List AQInterval := [⟨0, 340, 2, 7846707, 8400000, 0, 0, 0⟩]
private theorem pr60_8_3ok : Graded 60 8 3 :=
  ⟨1, pr60_8_3, pr60_8_3i, by decide +kernel⟩

theorem group_8_3 (d : Nat) (h1 : 5 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 8 3) : Graded d 8 3 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact pr5_8_3ok
  | 6 => exact pr6_8_3ok
  | 7 => exact pr7_8_3ok
  | 8 => exact pr8_8_3ok
  | 9 => exact pr9_8_3ok
  | 10 => exact pr10_8_3ok
  | 11 => exact pr11_8_3ok
  | 12 => exact pr12_8_3ok
  | 13 => exact pr13_8_3ok
  | 14 => exact pr14_8_3ok
  | 15 => exact pr15_8_3ok
  | 16 => exact pr16_8_3ok
  | 17 => exact pr17_8_3ok
  | 18 => exact pr18_8_3ok
  | 19 => exact pr19_8_3ok
  | 20 => exact pr20_8_3ok
  | 21 => exact pr21_8_3ok
  | 22 => exact pr22_8_3ok
  | 23 => exact pr23_8_3ok
  | 24 => exact pr24_8_3ok
  | 25 => exact pr25_8_3ok
  | 26 => exact pr26_8_3ok
  | 27 => exact pr27_8_3ok
  | 28 => exact pr28_8_3ok
  | 29 => exact pr29_8_3ok
  | 30 => exact pr30_8_3ok
  | 31 => exact pr31_8_3ok
  | 32 => exact pr32_8_3ok
  | 33 => exact pr33_8_3ok
  | 34 => exact pr34_8_3ok
  | 35 => exact pr35_8_3ok
  | 36 => exact pr36_8_3ok
  | 37 => exact pr37_8_3ok
  | 38 => exact pr38_8_3ok
  | 39 => exact pr39_8_3ok
  | 40 => exact pr40_8_3ok
  | 41 => exact pr41_8_3ok
  | 42 => exact pr42_8_3ok
  | 43 => exact pr43_8_3ok
  | 44 => exact pr44_8_3ok
  | 45 => exact pr45_8_3ok
  | 46 => exact pr46_8_3ok
  | 47 => exact pr47_8_3ok
  | 48 => exact pr48_8_3ok
  | 49 => exact pr49_8_3ok
  | 50 => exact pr50_8_3ok
  | 51 => exact pr51_8_3ok
  | 52 => exact pr52_8_3ok
  | 53 => exact pr53_8_3ok
  | 54 => exact pr54_8_3ok
  | 55 => exact pr55_8_3ok
  | 56 => exact pr56_8_3ok
  | 57 => exact pr57_8_3ok
  | 58 => exact pr58_8_3ok
  | 59 => exact pr59_8_3ok
  | 60 => exact pr60_8_3ok
  | _ + 61 => omega

end
end Koala7049
