import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_13_4 : Nat → Ticket 9 13 4
  | 0 => entry 586 c450_136_64 c441_123_60
  | 1 => entry 4084 c450_136_64 c441_123_60
  | 2 => entry 6284 c395_123_60 c386_110_56
  | _ => entry 9390 c450_136_64 c441_123_60
private def pr9_13_4i : List AQInterval := [⟨0, 362, 4, 1144466, 1729681, 240752556540, 236720874450, 0⟩, ⟨1, 366, 4, 1729682, 2340716, 0, 0, 0⟩, ⟨2, 326, 3, 2340717, 3618540, 126641326100, 124581670292, 0⟩, ⟨3, 327, 0, 3618541, 8400000, 2252315200000, 2251549412832, 0⟩]
private theorem pr9_13_4ok : Graded 9 13 4 :=
  ⟨4, pr9_13_4, pr9_13_4i, by decide +kernel⟩

private def pr10_13_4 : Nat → Ticket 10 13 4
  | 0 => entry 578 c450_128_63 c440_115_59
  | 1 => entry 4024 c450_128_63 c440_115_59
  | 2 => entry 7010 c450_128_63 c440_115_59
  | 3 => entry 7751 c356_128_63 c346_115_59
  | _ => entry 7210 c450_128_63 c440_115_59
private def pr10_13_4i : List AQInterval := [⟨0, 365, 4, 1275537, 1950272, 0, 0, 0⟩, ⟨1, 372, 4, 1950273, 2481846, 0, 0, 0⟩, ⟨4, 367, 3, 2481847, 3869842, 284779181312, 282110623584, 0⟩, ⟨3, 261, 0, 3869843, 8400000, 1467483350000, 1466984405661, 0⟩]
private theorem pr10_13_4ok : Graded 10 13 4 :=
  ⟨5, pr10_13_4, pr10_13_4i, by decide +kernel⟩

private def pr11_13_4 : Nat → Ticket 11 13 4
  | 0 => entry 586 c450_136_64 c439_123_60
  | 1 => entry 4447 c450_136_64 c439_123_60
  | 2 => entry 8776 c391_123_60 c380_110_56
  | _ => entry 9702 c432_136_64 c421_123_60
private def pr11_13_4i : List AQInterval := [⟨0, 368, 4, 1406608, 2017949, 94046869783, 90155548023, 0⟩, ⟨1, 373, 4, 2017950, 2675702, 0, 0, 0⟩, ⟨2, 327, 3, 2675703, 4312978, 22484719762, 20535313170, 0⟩, ⟨3, 317, 0, 4312979, 8400000, 0, 0, 0⟩]
private theorem pr11_13_4ok : Graded 11 13 4 :=
  ⟨4, pr11_13_4, pr11_13_4i, by decide +kernel⟩

private def pr12_13_4 : Nat → Ticket 12 13 4
  | 0 => entry 586 c450_136_64 c438_123_60
  | 1 => entry 4084 c450_136_64 c438_123_60
  | 2 => entry 6284 c395_123_60 c383_110_56
  | _ => entry 9390 c450_136_64 c438_123_60
private def pr12_13_4i : List AQInterval := [⟨0, 371, 4, 1537679, 2154595, 98427213086, 42918859909, 0⟩, ⟨1, 376, 4, 2154596, 2748961, 0, 0, 0⟩, ⟨2, 333, 3, 2748962, 4061513, 34236999499, 32227456971, 0⟩, ⟨3, 351, 1, 4061514, 8400000, 1585637761780, 1584109306740, 0⟩]
private theorem pr12_13_4ok : Graded 12 13 4 :=
  ⟨4, pr12_13_4, pr12_13_4i, by decide +kernel⟩

private def pr13_13_4 : Nat → Ticket 13 13 4
  | 0 => entry 586 c450_136_64 c437_123_60
  | 1 => entry 4761 c395_123_60 c382_110_56
  | 2 => entry 6284 c395_123_60 c382_110_56
  | _ => entry 9390 c450_136_64 c437_123_60
private def pr13_13_4i : List AQInterval := [⟨0, 374, 4, 1668750, 2290225, 51060631970, 47153713730, 0⟩, ⟨2, 322, 3, 2290226, 2924968, 261181082823, 259001155942, 0⟩, ⟨2, 336, 3, 2924969, 4219753, 4758599499, 2759079627, 0⟩, ⟨3, 352, 1, 4219754, 8400000, 1567288961780, 1565766745332, 0⟩]
private theorem pr13_13_4ok : Graded 13 13 4 :=
  ⟨4, pr13_13_4, pr13_13_4i, by decide +kernel⟩

private def pr14_13_4 : Nat → Ticket 14 13 4
  | 0 => entry 586 c450_136_64 c436_123_60
  | 1 => entry 4761 c395_123_60 c381_110_56
  | 2 => entry 7114 c450_136_64 c436_123_60
  | _ => entry 7314 c450_136_64 c436_123_60
private def pr14_13_4i : List AQInterval := [⟨0, 377, 4, 1799821, 2421660, 3729300869, 0, 0⟩, ⟨1, 327, 3, 2421661, 3181308, 200057594445, 197907734732, 0⟩, ⟨3, 379, 3, 3181309, 4642190, 297614541271, 294669925847, 0⟩, ⟨2, 332, 0, 4642191, 8400000, 2252315200000, 2251549412832, 0⟩]
private theorem pr14_13_4ok : Graded 14 13 4 :=
  ⟨4, pr14_13_4, pr14_13_4i, by decide +kernel⟩

private def pr15_13_4 : Nat → Ticket 15 13 4
  | 0 => entry 586 c450_136_64 c435_123_60
  | 1 => entry 4761 c395_123_60 c380_110_56
  | 2 => entry 7114 c450_136_64 c435_123_60
  | _ => entry 9390 c450_136_64 c435_123_60
private def pr15_13_4i : List AQInterval := [⟨0, 380, 4, 1930892, 2545209, 0, 0, 0⟩, ⟨1, 329, 3, 2545210, 3333119, 168440706078, 166310891678, 0⟩, ⟨2, 383, 3, 3333120, 4856698, 264197527051, 261252911627, 0⟩, ⟨3, 332, 0, 4856699, 8400000, 2233966400000, 2233206851424, 0⟩]
private theorem pr15_13_4ok : Graded 15 13 4 :=
  ⟨4, pr15_13_4, pr15_13_4i, by decide +kernel⟩

private def pr16_13_4 : Nat → Ticket 16 13 4
  | 0 => entry 586 c450_136_64 c434_123_60
  | 1 => entry 4234 c435_123_60 c419_110_56
  | _ => entry 9702 c432_136_64 c416_123_60
private def pr16_13_4i : List AQInterval := [⟨0, 383, 4, 2061963, 2659596, 0, 0, 0⟩, ⟨1, 362, 3, 2659597, 3564973, 161601889569, 159221508769, 0⟩, ⟨2, 372, 3, 3564974, 5529143, 89139261725, 86481621533, 0⟩, ⟨2, 317, 0, 5529144, 8400000, 0, 0, 0⟩]
private theorem pr16_13_4ok : Graded 16 13 4 :=
  ⟨3, pr16_13_4, pr16_13_4i, by decide +kernel⟩

private def pr17_13_4 : Nat → Ticket 17 13 4
  | 0 => entry 586 c450_136_64 c433_123_60
  | 1 => entry 5851 c391_123_60 c374_110_56
  | _ => entry 9702 c432_136_64 c415_123_60
private def pr17_13_4i : List AQInterval := [⟨0, 386, 4, 2193034, 2766434, 0, 0, 0⟩, ⟨1, 329, 3, 2766435, 3688147, 97468426229, 95418793077, 0⟩, ⟨2, 374, 3, 3688148, 5650373, 49182225954, 46549540130, 0⟩, ⟨2, 317, 0, 5650374, 8400000, 0, 0, 0⟩]
private theorem pr17_13_4ok : Graded 17 13 4 :=
  ⟨3, pr17_13_4, pr17_13_4i, by decide +kernel⟩

private def pr18_13_4 : Nat → Ticket 18 13 4
  | 0 => entry 586 c450_136_64 c432_123_60
  | 1 => entry 4761 c395_123_60 c377_110_56
  | 2 => entry 7114 c450_136_64 c432_123_60
  | _ => entry 9390 c450_136_64 c432_123_60
private def pr18_13_4i : List AQInterval := [⟨0, 388, 4, 2324105, 2833256, 0, 0, 0⟩, ⟨1, 333, 3, 2833257, 3563600, 105289179381, 67639431257, 0⟩, ⟨2, 386, 3, 3563601, 5025074, 180993469725, 178111240221, 0⟩, ⟨3, 355, 1, 5025075, 8400000, 1460972621195, 1459494074891, 0⟩]
private theorem pr18_13_4ok : Graded 18 13 4 :=
  ⟨4, pr18_13_4, pr18_13_4i, by decide +kernel⟩

private def pr19_13_4 : Nat → Ticket 19 13 4
  | 0 => entry 487 c375_112_54 c356_99_50
  | 1 => entry 6088 c412_123_60 c393_110_56
  | 2 => entry 7992 c356_112_54 c337_99_50
  | 3 => entry 14553 c432_136_64 c413_123_60
  | _ => entry 8192 c356_112_54 c337_99_50
private def pr19_13_4i : List AQInterval := [⟨0, 323, 3, 2455176, 3153507, 0, 0, 0⟩, ⟨1, 351, 3, 3153508, 4216247, 0, 0, 0⟩, ⟨4, 304, 2, 4216248, 6737515, 150020394215, 148966013840, 0⟩, ⟨3, 317, 0, 6737516, 8400000, 0, 0, 0⟩]
private theorem pr19_13_4ok : Graded 19 13 4 :=
  ⟨5, pr19_13_4, pr19_13_4i, by decide +kernel⟩

private def pr20_13_4 : Nat → Ticket 20 13 4
  | 0 => entry 535 c412_123_60 c392_110_56
  | 1 => entry 5851 c391_123_60 c371_110_56
  | 2 => entry 9702 c432_136_64 c412_123_60
  | _ => entry 2035 c412_123_60 c392_110_56
private def pr20_13_4i : List AQInterval := [⟨3, 351, 3, 2586247, 3180080, 248227614322, 245837559230, 0⟩, ⟨1, 336, 3, 3180081, 4092353, 4932499573, 2932979701, 0⟩, ⟨2, 381, 3, 4092354, 5965585, 0, 0, 0⟩, ⟨2, 317, 0, 5965586, 8400000, 0, 0, 0⟩]
private theorem pr20_13_4ok : Graded 20 13 4 :=
  ⟨4, pr20_13_4, pr20_13_4i, by decide +kernel⟩

private def pr21_13_4 : Nat → Ticket 21 13 4
  | 0 => entry 558 c435_123_60 c414_110_56
  | 1 => entry 4234 c435_123_60 c414_110_56
  | _ => entry 9702 c432_136_64 c411_123_60
private def pr21_13_4i : List AQInterval := [⟨1, 370, 3, 2717318, 3367064, 248697425964, 246156713030, 0⟩, ⟨1, 374, 3, 3367065, 4289726, 8344324705, 6044125153, 0⟩, ⟨2, 384, 3, 4289727, 6102009, 0, 0, 0⟩, ⟨2, 317, 0, 6102010, 8400000, 0, 0, 0⟩]
private theorem pr21_13_4ok : Graded 21 13 4 :=
  ⟨3, pr21_13_4, pr21_13_4i, by decide +kernel⟩

private def pr22_13_4 : Nat → Ticket 22 13 4
  | 0 => entry 558 c435_123_60 c413_110_56
  | 1 => entry 4234 c435_123_60 c413_110_56
  | _ => entry 9702 c432_136_64 c410_123_60
private def pr22_13_4i : List AQInterval := [⟨0, 373, 3, 2848389, 3525290, 183494360901, 181003731684, 0⟩, ⟨1, 377, 3, 3525291, 4440298, 0, 0, 0⟩, ⟨2, 387, 3, 4440299, 6234145, 0, 0, 0⟩, ⟨2, 317, 0, 6234146, 8400000, 0, 0, 0⟩]
private theorem pr22_13_4ok : Graded 22 13 4 :=
  ⟨3, pr22_13_4, pr22_13_4i, by decide +kernel⟩

private def pr23_13_4 : Nat → Ticket 23 13 4
  | 0 => entry 560 c437_123_60 c414_110_56
  | 1 => entry 5153 c437_123_60 c414_110_56
  | 2 => entry 7440 c342_123_60 c319_110_56
  | _ => entry 9820 c342_123_60 c319_110_56
private def pr23_13_4i : List AQInterval := [⟨0, 376, 3, 2979460, 3641156, 153827960820, 151347353460, 0⟩, ⟨1, 378, 3, 3641157, 4530112, 0, 0, 0⟩, ⟨3, 296, 2, 4530113, 6616736, 276513665632, 275273590466, 0⟩, ⟨3, 251, 0, 6616737, 8400000, 0, 0, 0⟩]
private theorem pr23_13_4ok : Graded 23 13 4 :=
  ⟨4, pr23_13_4, pr23_13_4i, by decide +kernel⟩

private def pr24_13_4 : Nat → Ticket 24 13 4
  | 0 => entry 560 c437_123_60 c413_110_56
  | 1 => entry 5153 c437_123_60 c413_110_56
  | 2 => entry 7440 c342_123_60 c318_110_56
  | _ => entry 9820 c342_123_60 c318_110_56
private def pr24_13_4i : List AQInterval := [⟨0, 379, 3, 3110531, 3818304, 124349560820, 121878976116, 0⟩, ⟨1, 381, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨3, 298, 2, 4667050, 6861350, 254404865632, 253172307458, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_4ok : Graded 24 13 4 :=
  ⟨4, pr24_13_4, pr24_13_4i, by decide +kernel⟩

private def pr25_13_4 : Nat → Ticket 25 13 4
  | 0 => entry 558 c435_123_60 c410_110_56
  | 1 => entry 6468 c432_136_64 c407_123_60
  | 2 => entry 8505 c375_123_60 c350_110_56
  | 3 => entry 14553 c432_136_64 c407_123_60
  | _ => entry 9005 c375_123_60 c350_110_56
private def pr25_13_4i : List AQInterval := [⟨0, 380, 3, 3241602, 3963981, 90960784244, 88520267508, 0⟩, ⟨1, 380, 3, 3963982, 5111154, 115750548122, 112993090458, 0⟩, ⟨4, 328, 2, 5111155, 7915716, 185192522999, 183869532407, 0⟩, ⟨3, 317, 0, 7915717, 8400000, 0, 0, 0⟩]
private theorem pr25_13_4ok : Graded 25 13 4 :=
  ⟨5, pr25_13_4, pr25_13_4i, by decide +kernel⟩

private def pr26_13_4 : Nat → Ticket 26 13 4
  | 0 => entry 558 c435_123_60 c409_110_56
  | 1 => entry 6468 c432_136_64 c406_123_60
  | 2 => entry 8505 c375_123_60 c349_110_56
  | 3 => entry 14553 c432_136_64 c406_123_60
  | _ => entry 8705 c375_123_60 c349_110_56
private def pr26_13_4i : List AQInterval := [⟨0, 382, 3, 3372673, 4080018, 59461395928, 57040924504, 0⟩, ⟨1, 381, 3, 4080019, 5232657, 72277926470, 69557900358, 0⟩, ⟨4, 330, 2, 5232658, 8072074, 163083722999, 161768249398, 0⟩, ⟨3, 317, 0, 8072075, 8400000, 0, 0, 0⟩]
private theorem pr26_13_4ok : Graded 26 13 4 :=
  ⟨5, pr26_13_4, pr26_13_4i, by decide +kernel⟩

private def pr27_13_4 : Nat → Ticket 27 13 4
  | 0 => entry 558 c435_123_60 c408_110_56
  | 1 => entry 4447 c450_136_64 c423_123_60
  | 2 => entry 8505 c375_123_60 c348_110_56
  | 3 => entry 14553 c432_136_64 c405_123_60
  | _ => entry 10005 c375_123_60 c348_110_56
private def pr27_13_4i : List AQInterval := [⟨0, 384, 3, 3503744, 4190585, 27978457620, 25578031508, 0⟩, ⟨1, 399, 3, 4190586, 5117202, 130693970241, 127749354817, 0⟩, ⟨4, 328, 2, 5117203, 7702921, 275209226636, 273818586312, 0⟩, ⟨3, 317, 0, 7702922, 8400000, 0, 0, 0⟩]
private theorem pr27_13_4ok : Graded 27 13 4 :=
  ⟨5, pr27_13_4, pr27_13_4i, by decide +kernel⟩

private def pr28_13_4 : Nat → Ticket 28 13 4
  | 0 => entry 558 c435_123_60 c407_110_56
  | 1 => entry 6468 c432_136_64 c404_123_60
  | 2 => entry 8505 c375_123_60 c347_110_56
  | 3 => entry 14553 c432_136_64 c404_123_60
  | _ => entry 9005 c375_123_60 c347_110_56
private def pr28_13_4i : List AQInterval := [⟨0, 386, 3, 3634815, 4291832, 0, 0, 0⟩, ⟨1, 384, 3, 4291833, 5364939, 35580326470, 0, 0⟩, ⟨4, 332, 2, 5364940, 8156110, 170888057504, 169557549920, 0⟩, ⟨3, 317, 0, 8156111, 8400000, 0, 0, 0⟩]
private theorem pr28_13_4ok : Graded 28 13 4 :=
  ⟨5, pr28_13_4, pr28_13_4i, by decide +kernel⟩

private def pr29_13_4 : Nat → Ticket 29 13 4
  | 0 => entry 558 c435_123_60 c406_110_56
  | 1 => entry 4447 c450_136_64 c421_123_60
  | 2 => entry 8505 c375_123_60 c346_110_56
  | 3 => entry 14553 c432_136_64 c403_123_60
  | _ => entry 8705 c375_123_60 c346_110_56
private def pr29_13_4i : List AQInterval := [⟨0, 389, 3, 3765886, 4428878, 0, 0, 0⟩, ⟨1, 402, 3, 4428879, 5351686, 47306612836, 44424383332, 0⟩, ⟨4, 331, 2, 5351687, 8028408, 166975315247, 165652324655, 0⟩, ⟨3, 317, 0, 8028409, 8400000, 0, 0, 0⟩]
private theorem pr29_13_4ok : Graded 29 13 4 :=
  ⟨5, pr29_13_4, pr29_13_4i, by decide +kernel⟩

private def pr30_13_4 : Nat → Ticket 30 13 4
  | 0 => entry 578 c450_128_63 c420_115_59
  | 1 => entry 5311 c450_128_63 c420_115_59
  | 2 => entry 5872 c356_128_63 c326_115_59
  | _ => entry 10231 c356_128_63 c326_115_59
private def pr30_13_4i : List AQInterval := [⟨0, 403, 3, 3896957, 4574988, 96008191519, 93252170457, 0⟩, ⟨1, 403, 3, 4574989, 5311096, 0, 0, 0⟩, ⟨3, 317, 2, 5311097, 7247780, 281547160329, 280141336608, 0⟩, ⟨3, 263, 0, 7247781, 8400000, 1330619350000, 1330166939421, 0⟩]
private theorem pr30_13_4ok : Graded 30 13 4 :=
  ⟨4, pr30_13_4, pr30_13_4i, by decide +kernel⟩

private def pr31_13_4 : Nat → Ticket 31 13 4
  | 0 => entry 574 c439_135_66 c408_122_62
  | 1 => entry 4081 c450_135_66 c419_122_62
  | 2 => entry 7109 c450_135_66 c419_122_62
  | _ => entry 6197 c375_135_66 c344_122_62
private def pr31_13_4i : List AQInterval := [⟨1, 396, 3, 4028028, 4666780, 179613913192, 176647032834, 0⟩, ⟨1, 406, 3, 4666781, 5441065, 0, 0, 0⟩, ⟨2, 418, 3, 5441066, 6457209, 0, 0, 0⟩, ⟨3, 348, 2, 6457210, 8400000, 0, 0, 0⟩]
private theorem pr31_13_4ok : Graded 31 13 4 :=
  ⟨4, pr31_13_4, pr31_13_4i, by decide +kernel⟩

private def pr32_13_4 : Nat → Ticket 32 13 4
  | 0 => entry 586 c450_136_64 c418_123_60
  | 1 => entry 4084 c450_136_64 c418_123_60
  | 2 => entry 7114 c450_136_64 c418_123_60
  | _ => entry 9390 c450_136_64 c418_123_60
private def pr32_13_4i : List AQInterval := [⟨1, 402, 3, 4159099, 4681757, 233990443100, 230909121972, 0⟩, ⟨1, 406, 3, 4681758, 5454888, 0, 0, 0⟩, ⟨2, 418, 3, 5454889, 6512384, 0, 0, 0⟩, ⟨3, 400, 2, 6512385, 8400000, 530119937680, 527972302384, 0⟩]
private theorem pr32_13_4ok : Graded 32 13 4 :=
  ⟨4, pr32_13_4, pr32_13_4i, by decide +kernel⟩

private def pr33_13_4 : Nat → Ticket 33 13 4
  | 0 => entry 586 c450_136_64 c417_123_60
  | 1 => entry 4084 c450_136_64 c417_123_60
  | 2 => entry 7114 c450_136_64 c417_123_60
  | _ => entry 9390 c450_136_64 c417_123_60
private def pr33_13_4i : List AQInterval := [⟨1, 407, 3, 4290170, 4895260, 250033823085, 246891105199, 0⟩, ⟨1, 410, 3, 4895261, 5656329, 0, 0, 0⟩, ⟨2, 422, 3, 5656330, 6651708, 0, 0, 0⟩, ⟨3, 402, 2, 6651709, 8400000, 502596737680, 500458460272, 0⟩]
private theorem pr33_13_4ok : Graded 33 13 4 :=
  ⟨4, pr33_13_4, pr33_13_4i, by decide +kernel⟩

private def pr34_13_4 : Nat → Ticket 34 13 4
  | 0 => entry 586 c450_136_64 c416_123_60
  | 1 => entry 5328 c356_112_54 c322_99_50
  | 2 => entry 9702 c432_136_64 c398_123_60
  | 3 => entry 2086 c450_136_64 c416_123_60
  | _ => entry 5528 c356_112_54 c322_99_50
private def pr34_13_4i : List AQInterval := [⟨3, 410, 3, 4421241, 5082354, 167271565031, 164190500382, 0⟩, ⟨4, 312, 2, 5082355, 6263589, 125194968352, 124128364076, 0⟩, ⟨2, 381, 2, 6263590, 8400000, 469050649085, 467052739997, 0⟩]
private theorem pr34_13_4ok : Graded 34 13 4 :=
  ⟨5, pr34_13_4, pr34_13_4i, by decide +kernel⟩

private def pr35_13_4 : Nat → Ticket 35 13 4
  | 0 => entry 586 c450_136_64 c415_123_60
  | 1 => entry 5541 c345_112_54 c310_99_50
  | _ => entry 9390 c450_136_64 c415_123_60
private def pr35_13_4i : List AQInterval := [⟨0, 415, 3, 4552312, 5219143, 137240887045, 134147672003, 0⟩, ⟨1, 307, 2, 5219144, 6618424, 64905776850, 63906410821, 0⟩, ⟨2, 399, 2, 6618425, 8400000, 524745497105, 522607219697, 0⟩]
private theorem pr35_13_4ok : Graded 35 13 4 :=
  ⟨3, pr35_13_4, pr35_13_4i, by decide +kernel⟩

private def pr36_13_4 : Nat → Ticket 36 13 4
  | 0 => entry 586 c450_136_64 c414_123_60
  | 1 => entry 5541 c345_112_54 c309_99_50
  | _ => entry 9390 c450_136_64 c414_123_60
private def pr36_13_4i : List AQInterval := [⟨0, 416, 3, 4683383, 5346253, 93876365030, 90820254749, 0⟩, ⟨1, 308, 2, 5346254, 6744494, 44096533291, 43109389565, 0⟩, ⟨2, 401, 2, 6744495, 8400000, 497222297105, 495093377585, 0⟩]
private theorem pr36_13_4ok : Graded 36 13 4 :=
  ⟨3, pr36_13_4, pr36_13_4i, by decide +kernel⟩

private def pr37_13_4 : Nat → Ticket 37 13 4
  | 0 => entry 586 c450_136_64 c413_123_60
  | 1 => entry 4084 c450_136_64 c413_123_60
  | 2 => entry 6235 c378_136_64 c341_123_60
  | _ => entry 10863 c378_136_64 c341_123_60
private def pr37_13_4i : List AQInterval := [⟨0, 418, 3, 4814454, 5460697, 53841779055, 50810486513, 0⟩, ⟨1, 419, 3, 5460698, 5995811, 0, 0, 0⟩, ⟨3, 340, 2, 5995812, 8002862, 334118703611, 332449937779, 0⟩, ⟨3, 323, 1, 8002863, 8400000, 827293001847, 826214197640, 0⟩]
private theorem pr37_13_4ok : Graded 37 13 4 :=
  ⟨4, pr37_13_4, pr37_13_4i, by decide +kernel⟩

private def pr38_13_4 : Nat → Ticket 38 13 4
  | 0 => entry 586 c450_136_64 c412_123_60
  | 1 => entry 4084 c450_136_64 c412_123_60
  | 2 => entry 5390 c450_136_64 c412_123_60
  | _ => entry 9390 c450_136_64 c412_123_60
private def pr38_13_4i : List AQInterval := [⟨0, 419, 3, 4945525, 5550811, 0, 0, 0⟩, ⟨1, 421, 3, 5550812, 6048379, 0, 0, 0⟩, ⟨2, 430, 3, 6048380, 6508063, 0, 0, 0⟩, ⟨3, 393, 2, 6508064, 8400000, 492886603820, 490804473740, 0⟩]
private theorem pr38_13_4ok : Graded 38 13 4 :=
  ⟨4, pr38_13_4, pr38_13_4i, by decide +kernel⟩

private def pr39_13_4 : Nat → Ticket 39 13 4
  | 0 => entry 586 c450_136_64 c411_123_60
  | 1 => entry 4084 c450_136_64 c411_123_60
  | 2 => entry 5390 c450_136_64 c411_123_60
  | _ => entry 12394 c450_136_64 c411_123_60
private def pr39_13_4i : List AQInterval := [⟨0, 422, 3, 5076596, 5671132, 0, 0, 0⟩, ⟨1, 423, 3, 5671133, 6090376, 0, 0, 0⟩, ⟨3, 429, 3, 6090377, 6441443, 0, 0, 0⟩, ⟨3, 389, 2, 6441444, 8400000, 509900622772, 507827850580, 0⟩]
private theorem pr39_13_4ok : Graded 39 13 4 :=
  ⟨4, pr39_13_4, pr39_13_4i, by decide +kernel⟩

private def pr40_13_4 : Nat → Ticket 40 13 4
  | 0 => entry 586 c450_136_64 c410_123_60
  | 1 => entry 4084 c450_136_64 c410_123_60
  | 2 => entry 5390 c450_136_64 c410_123_60
  | 3 => entry 6235 c378_136_64 c338_123_60
  | _ => entry 5890 c450_136_64 c410_123_60
private def pr40_13_4i : List AQInterval := [⟨0, 424, 3, 5207667, 5740780, 0, 0, 0⟩, ⟨1, 423, 3, 5740781, 6047866, 0, 0, 0⟩, ⟨4, 427, 3, 6047867, 6320133, 0, 0, 0⟩, ⟨3, 345, 2, 6320134, 8400000, 170022949560, 168446688752, 0⟩]
private theorem pr40_13_4ok : Graded 40 13 4 :=
  ⟨5, pr40_13_4, pr40_13_4i, by decide +kernel⟩

private def pr41_13_4 : Nat → Ticket 41 13 4
  | 0 => entry 423 c311_112_54 c270_99_50
  | 1 => entry 4373 c364_112_54 c323_99_50
  | 2 => entry 9142 c321_112_54 c280_99_50
  | 3 => entry 580 c442_138_66 c401_125_62
  | _ => entry 7858 c311_112_54 c270_99_50
private def pr41_13_4i : List AQInterval := [⟨3, 423, 3, 5338738, 5887710, 0, 0, 0⟩, ⟨4, 280, 2, 5887711, 5918285, 0, 0, 0⟩, ⟨1, 330, 2, 5918286, 7121117, 33547279352, 32480674277, 0⟩, ⟨2, 310, 2, 7121118, 8400000, 0, 0, 0⟩]
private theorem pr41_13_4ok : Graded 41 13 4 :=
  ⟨5, pr41_13_4, pr41_13_4i, by decide +kernel⟩

private def pr42_13_4 : Nat → Ticket 42 13 4
  | 0 => entry 433 c321_112_54 c279_99_50
  | 1 => entry 5772 c364_112_54 c322_99_50
  | 2 => entry 8931 c311_112_54 c269_99_50
  | _ => entry 1933 c321_112_54 c279_99_50
private def pr42_13_4i : List AQInterval := [⟨3, 302, 2, 5469809, 6204670, 71187350274, 70204565093, 0⟩, ⟨1, 332, 2, 6204671, 7596519, 0, 0, 0⟩, ⟨2, 266, 1, 7596520, 8400000, 302674755812, 302137039998, 0⟩]
private theorem pr42_13_4ok : Graded 42 13 4 :=
  ⟨4, pr42_13_4, pr42_13_4i, by decide +kernel⟩

private def pr43_13_4 : Nat → Ticket 43 13 4
  | 0 => entry 433 c321_112_54 c278_99_50
  | 1 => entry 5772 c364_112_54 c321_99_50
  | _ => entry 8931 c311_112_54 c268_99_50
private def pr43_13_4i : List AQInterval := [⟨2, 295, 2, 5600880, 6388809, 28339859069, 27418619260, 0⟩, ⟨1, 334, 2, 6388810, 7712792, 0, 0, 0⟩, ⟨2, 267, 1, 7712793, 8400000, 290689755812, 290156114898, 0⟩]
private theorem pr43_13_4ok : Graded 43 13 4 :=
  ⟨3, pr43_13_4, pr43_13_4i, by decide +kernel⟩

private def pr44_13_4 : Nat → Ticket 44 13 4
  | 0 => entry 457 c345_112_54 c301_99_50
  | 1 => entry 4761 c395_123_60 c351_110_56
  | 2 => entry 5390 c450_136_64 c406_123_60
  | 3 => entry 1957 c345_112_54 c301_99_50
  | _ => entry 6261 c395_123_60 c351_110_56
private def pr44_13_4i : List AQInterval := [⟨3, 320, 2, 5731951, 6386588, 75633456681, 74574378985, 0⟩, ⟨4, 356, 2, 6386589, 7659008, 201482551343, 200016869738, 0⟩, ⟨2, 415, 2, 7659009, 8400000, 381165159466, 379045625799, 0⟩]
private theorem pr44_13_4ok : Graded 44 13 4 :=
  ⟨5, pr44_13_4, pr44_13_4i, by decide +kernel⟩

private def pr45_13_4 : Nat → Ticket 45 13 4
  | 0 => entry 457 c345_112_54 c300_99_50
  | 1 => entry 4761 c395_123_60 c350_110_56
  | 2 => entry 7114 c450_136_64 c405_123_60
  | 3 => entry 1957 c345_112_54 c300_99_50
  | _ => entry 4961 c395_123_60 c350_110_56
private def pr45_13_4i : List AQInterval := [⟨3, 323, 2, 5863022, 6612758, 60238600384, 59179724835, 0⟩, ⟨4, 360, 2, 6612759, 8099803, 97894582367, 96488908059, 0⟩, ⟨2, 422, 2, 8099804, 8400000, 304106300084, 302005470208, 0⟩]
private theorem pr45_13_4ok : Graded 45 13 4 :=
  ⟨5, pr45_13_4, pr45_13_4i, by decide +kernel⟩

private def pr46_13_4 : Nat → Ticket 46 13 4
  | 0 => entry 465 c342_123_60 c296_110_56
  | 1 => entry 4623 c380_123_60 c334_110_56
  | _ => entry 1965 c342_123_60 c296_110_56
private def pr46_13_4i : List AQInterval := [⟨2, 322, 2, 5994093, 6832763, 126423791098, 125175193798, 0⟩, ⟨1, 353, 2, 6832764, 8400000, 12735368463, 11427439820, 0⟩]
private theorem pr46_13_4ok : Graded 46 13 4 :=
  ⟨3, pr46_13_4, pr46_13_4i, by decide +kernel⟩

private def pr47_13_4 : Nat → Ticket 47 13 4
  | 0 => entry 457 c345_112_54 c298_99_50
  | 1 => entry 4761 c395_123_60 c348_110_56
  | _ => entry 1957 c345_112_54 c298_99_50
private def pr47_13_4i : List AQInterval := [⟨2, 326, 2, 6125164, 6917035, 21700956682, 20660216036, 0⟩, ⟨1, 364, 2, 6917036, 8400000, 53676982367, 52286342042, 0⟩]
private theorem pr47_13_4ok : Graded 47 13 4 :=
  ⟨3, pr47_13_4, pr47_13_4i, by decide +kernel⟩

private def pr48_13_4 : Nat → Ticket 48 13 4
  | 0 => entry 457 c345_112_54 c297_99_50
  | _ => entry 4761 c395_123_60 c347_110_56
private def pr48_13_4i : List AQInterval := [⟨0, 328, 2, 6256235, 6975290, 0, 0, 0⟩, ⟨1, 365, 2, 6975291, 8400000, 57493374599, 56095230067, 0⟩]
private theorem pr48_13_4ok : Graded 48 13 4 :=
  ⟨2, pr48_13_4, pr48_13_4i, by decide +kernel⟩

private def pr49_13_4 : Nat → Ticket 49 13 4
  | 0 => entry 457 c345_112_54 c296_99_50
  | _ => entry 4761 c395_123_60 c346_110_56
private def pr49_13_4i : List AQInterval := [⟨0, 330, 2, 6387306, 7076358, 0, 0, 0⟩, ⟨1, 365, 2, 7076359, 8400000, 0, 0, 0⟩]
private theorem pr49_13_4ok : Graded 49 13 4 :=
  ⟨2, pr49_13_4, pr49_13_4i, by decide +kernel⟩

private def pr50_13_4 : Nat → Ticket 50 13 4
  | 0 => entry 2695 c375_135_66 c325_122_62
  | 1 => entry 2042 c375_135_66 c325_122_62
  | 2 => entry 1906 c375_132_66 c325_119_62
  | _ => entry 12236 c375_135_66 c325_122_62
private def pr50_13_4i : List AQInterval := [⟨2, 344, 2, 6518377, 7089298, 155227425281, 153716696855, 0⟩, ⟨3, 331, 2, 7089299, 7131261, 41391164970, 39990802414, 0⟩, ⟨1, 355, 2, 7131262, 8400000, 0, 0, 0⟩]
private theorem pr50_13_4ok : Graded 50 13 4 :=
  ⟨4, pr50_13_4, pr50_13_4i, by decide +kernel⟩

private def pr51_13_4 : Nat → Ticket 51 13 4
  | 0 => entry 2712 c378_136_64 c327_123_60
  | _ => entry 2055 c378_136_64 c327_123_60
private def pr51_13_4i : List AQInterval := [⟨0, 348, 2, 6649448, 7428252, 214719903611, 213091733371, 0⟩, ⟨1, 361, 2, 7428253, 8400000, 0, 0, 0⟩]
private theorem pr51_13_4ok : Graded 51 13 4 :=
  ⟨2, pr51_13_4, pr51_13_4i, by decide +kernel⟩

private def pr52_13_4 : Nat → Ticket 52 13 4
  | 0 => entry 2601 c391_123_60 c339_110_56
  | 1 => entry 1883 c390_136_68 c338_123_64
  | _ => entry 10845 c391_123_60 c339_110_56
private def pr52_13_4i : List AQInterval := [⟨1, 358, 2, 6780519, 7248663, 253020101154, 251297045669, 0⟩, ⟨2, 347, 2, 7248664, 7397222, 19099199360, 17813793728, 0⟩, ⟨0, 369, 2, 7397223, 8400000, 0, 0, 0⟩]
private theorem pr52_13_4ok : Graded 52 13 4 :=
  ⟨3, pr52_13_4, pr52_13_4i, by decide +kernel⟩

private def pr53_13_4 : Nat → Ticket 53 13 4
  | 0 => entry 2733 c395_123_60 c342_110_56
  | _ => entry 2983 c394_138_66 c341_125_62
private def pr53_13_4i : List AQInterval := [⟨1, 360, 2, 6911590, 7377853, 252272754326, 250512537351, 0⟩, ⟨0, 371, 2, 7377854, 8400000, 20699409086, 19301380409, 0⟩]
private theorem pr53_13_4ok : Graded 53 13 4 :=
  ⟨2, pr53_13_4, pr53_13_4i, by decide +kernel⟩

private def pr54_13_4 : Nat → Ticket 54 13 4
  | _ => entry 2733 c395_123_60 c341_110_56
private def pr54_13_4i : List AQInterval := [⟨0, 365, 2, 7042661, 7695049, 86344309087, 84923961144, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_4ok : Graded 54 13 4 :=
  ⟨1, pr54_13_4, pr54_13_4i, by decide +kernel⟩

private def pr55_13_4 : Nat → Ticket 55 13 4
  | _ => entry 514 c378_136_64 c323_123_60
private def pr55_13_4i : List AQInterval := [⟨0, 362, 2, 7173732, 8400000, 61781885380, 60191146692, 0⟩]
private theorem pr55_13_4ok : Graded 55 13 4 :=
  ⟨1, pr55_13_4, pr55_13_4i, by decide +kernel⟩

private def pr56_13_4 : Nat → Ticket 56 13 4
  | _ => entry 530 c394_136_64 c338_123_60
private def pr56_13_4i : List AQInterval := [⟨0, 375, 2, 7304803, 8400000, 165407342644, 163667325987, 0⟩]
private theorem pr56_13_4ok : Graded 56 13 4 :=
  ⟨1, pr56_13_4, pr56_13_4i, by decide +kernel⟩

private def pr57_13_4 : Nat → Ticket 57 13 4
  | _ => entry 498 c375_123_60 c318_110_56
private def pr57_13_4i : List AQInterval := [⟨0, 365, 2, 7435874, 8400000, 0, 0, 0⟩]
private theorem pr57_13_4ok : Graded 57 13 4 :=
  ⟨1, pr57_13_4, pr57_13_4i, by decide +kernel⟩

private def pr58_13_4 : Nat → Ticket 58 13 4
  | _ => entry 514 c378_136_64 c320_123_60
private def pr58_13_4i : List AQInterval := [⟨0, 362, 2, 7566945, 8400000, 0, 0, 0⟩]
private theorem pr58_13_4ok : Graded 58 13 4 :=
  ⟨1, pr58_13_4, pr58_13_4i, by decide +kernel⟩

private def pr59_13_4 : Nat → Ticket 59 13 4
  | _ => entry 518 c395_123_60 c336_110_56
private def pr59_13_4i : List AQInterval := [⟨0, 378, 2, 7698016, 8400000, 0, 0, 0⟩]
private theorem pr59_13_4ok : Graded 59 13 4 :=
  ⟨1, pr59_13_4, pr59_13_4i, by decide +kernel⟩

private def pr60_13_4 : Nat → Ticket 60 13 4
  | _ => entry 518 c395_123_60 c335_110_56
private def pr60_13_4i : List AQInterval := [⟨0, 379, 2, 7829087, 8400000, 0, 0, 0⟩]
private theorem pr60_13_4ok : Graded 60 13 4 :=
  ⟨1, pr60_13_4, pr60_13_4i, by decide +kernel⟩

theorem group_13_4 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 4) : Graded d 13 4 := by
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
  | 9 => exact pr9_13_4ok
  | 10 => exact pr10_13_4ok
  | 11 => exact pr11_13_4ok
  | 12 => exact pr12_13_4ok
  | 13 => exact pr13_13_4ok
  | 14 => exact pr14_13_4ok
  | 15 => exact pr15_13_4ok
  | 16 => exact pr16_13_4ok
  | 17 => exact pr17_13_4ok
  | 18 => exact pr18_13_4ok
  | 19 => exact pr19_13_4ok
  | 20 => exact pr20_13_4ok
  | 21 => exact pr21_13_4ok
  | 22 => exact pr22_13_4ok
  | 23 => exact pr23_13_4ok
  | 24 => exact pr24_13_4ok
  | 25 => exact pr25_13_4ok
  | 26 => exact pr26_13_4ok
  | 27 => exact pr27_13_4ok
  | 28 => exact pr28_13_4ok
  | 29 => exact pr29_13_4ok
  | 30 => exact pr30_13_4ok
  | 31 => exact pr31_13_4ok
  | 32 => exact pr32_13_4ok
  | 33 => exact pr33_13_4ok
  | 34 => exact pr34_13_4ok
  | 35 => exact pr35_13_4ok
  | 36 => exact pr36_13_4ok
  | 37 => exact pr37_13_4ok
  | 38 => exact pr38_13_4ok
  | 39 => exact pr39_13_4ok
  | 40 => exact pr40_13_4ok
  | 41 => exact pr41_13_4ok
  | 42 => exact pr42_13_4ok
  | 43 => exact pr43_13_4ok
  | 44 => exact pr44_13_4ok
  | 45 => exact pr45_13_4ok
  | 46 => exact pr46_13_4ok
  | 47 => exact pr47_13_4ok
  | 48 => exact pr48_13_4ok
  | 49 => exact pr49_13_4ok
  | 50 => exact pr50_13_4ok
  | 51 => exact pr51_13_4ok
  | 52 => exact pr52_13_4ok
  | 53 => exact pr53_13_4ok
  | 54 => exact pr54_13_4ok
  | 55 => exact pr55_13_4ok
  | 56 => exact pr56_13_4ok
  | 57 => exact pr57_13_4ok
  | 58 => exact pr58_13_4ok
  | 59 => exact pr59_13_4ok
  | 60 => exact pr60_13_4ok
  | _ + 61 => omega

end
end Koala7049
