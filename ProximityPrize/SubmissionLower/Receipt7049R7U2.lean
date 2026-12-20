import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr5_7_2 : Nat → Ticket 5 7 2
  | 0 => entry 558 c435_123_60 c430_116_58
  | 1 => entry 4234 c435_123_60 c430_116_58
  | 2 => entry 6351 c435_123_60 c430_116_58
  | _ => entry 4312 c432_136_64 c427_129_62
private def pr5_7_2i : List AQInterval := [⟨0, 350, 7, 641312, 918798, 225413731027, 211916101432, 0⟩, ⟨0, 360, 7, 918799, 1197672, 113529452664, 97355611244, 0⟩, ⟨1, 363, 7, 1197673, 1543686, 0, 0, 0⟩, ⟨2, 367, 6, 1543687, 2175528, 82550981736, 74874352909, 0⟩, ⟨3, 317, 0, 2175529, 8400000, 0, 0, 0⟩]
private theorem pr5_7_2ok : Graded 5 7 2 :=
  ⟨4, pr5_7_2, pr5_7_2i, by decide +kernel⟩

private def pr6_7_2 : Nat → Ticket 6 7 2
  | 0 => entry 558 c435_123_60 c429_116_58
  | 1 => entry 5851 c391_123_60 c385_116_58
  | 2 => entry 6670 c450_136_64 c444_129_62
  | _ => entry 6468 c432_136_64 c426_129_62
private def pr6_7_2i : List AQInterval := [⟨0, 355, 7, 772383, 1060901, 181561570156, 128159176406, 0⟩, ⟨0, 366, 7, 1060902, 1351510, 46820734255, 38808564776, 0⟩, ⟨1, 327, 6, 1351511, 1761220, 220570931653, 202027752432, 0⟩, ⟨2, 385, 6, 1761221, 2412370, 332980520514, 319662042913, 0⟩, ⟨3, 317, 0, 2412371, 8400000, 0, 0, 0⟩]
private theorem pr6_7_2ok : Graded 6 7 2 :=
  ⟨4, pr6_7_2, pr6_7_2i, by decide +kernel⟩

private def pr7_7_2 : Nat → Ticket 7 7 2
  | 0 => entry 573 c450_123_60 c443_116_58
  | 1 => entry 5153 c437_123_60 c430_116_58
  | 2 => entry 6801 c437_123_60 c430_116_58
  | _ => entry 5637 c342_123_60 c335_116_58
private def pr7_7_2i : List AQInterval := [⟨0, 371, 7, 903454, 1208437, 126875032523, 108413586681, 0⟩, ⟨0, 383, 7, 1208438, 1506886, 0, 0, 0⟩, ⟨1, 366, 6, 1506887, 1923798, 148418110132, 138896546986, 0⟩, ⟨2, 369, 5, 1923799, 2670381, 394608001777, 385931148844, 0⟩, ⟨3, 251, 0, 2670382, 8400000, 0, 0, 0⟩]
private theorem pr7_7_2ok : Graded 7 7 2 :=
  ⟨4, pr7_7_2, pr7_7_2i, by decide +kernel⟩

private def pr8_7_2 : Nat → Ticket 8 7 2
  | 0 => entry 558 c435_123_60 c427_116_58
  | 1 => entry 4234 c435_123_60 c427_116_58
  | 2 => entry 6670 c450_136_64 c442_129_62
  | _ => entry 6468 c432_136_64 c424_129_62
private def pr8_7_2i : List AQInterval := [⟨0, 365, 7, 1034525, 1325081, 45575616380, 37573999968, 0⟩, ⟨0, 376, 7, 1325082, 1584644, 0, 0, 0⟩, ⟨1, 369, 6, 1584645, 1966685, 149097914176, 138069227752, 0⟩, ⟨2, 391, 6, 1966686, 2587592, 201094093670, 190002322249, 0⟩, ⟨3, 316, 0, 2587593, 8400000, 2323964093161, 2322566127237, 0⟩]
private theorem pr8_7_2ok : Graded 8 7 2 :=
  ⟨4, pr8_7_2, pr8_7_2i, by decide +kernel⟩

private def pr9_7_2 : Nat → Ticket 9 7 2
  | 0 => entry 573 c450_123_60 c441_116_58
  | 1 => entry 4961 c417_123_60 c408_116_58
  | 2 => entry 6214 c389_123_60 c380_116_58
  | _ => entry 4271 c342_123_60 c333_116_58
private def pr9_7_2i : List AQInterval := [⟨0, 381, 7, 1165596, 1457149, 0, 0, 0⟩, ⟨0, 392, 7, 1457150, 1700744, 0, 0, 0⟩, ⟨1, 358, 6, 1700745, 2094120, 47148402871, 42637955062, 0⟩, ⟨2, 339, 5, 2094121, 2771524, 202937919288, 194386804901, 0⟩, ⟨3, 251, 0, 2771525, 8400000, 1294979704850, 1294496250172, 0⟩]
private theorem pr9_7_2ok : Graded 9 7 2 :=
  ⟨4, pr9_7_2, pr9_7_2i, by decide +kernel⟩

private def pr10_7_2 : Nat → Ticket 10 7 2
  | 0 => entry 578 c450_128_63 c440_121_61
  | 1 => entry 4815 c396_128_63 c386_121_61
  | 2 => entry 6138 c378_128_63 c368_121_61
  | _ => entry 5872 c356_128_63 c346_121_61
private def pr10_7_2i : List AQInterval := [⟨0, 386, 7, 1296667, 1570563, 69936569881, 60728658946, 0⟩, ⟨0, 397, 7, 1570564, 1828913, 0, 0, 0⟩, ⟨1, 347, 6, 1828914, 2182069, 54175786150, 47635596400, 0⟩, ⟨2, 333, 5, 2182070, 2814313, 220182399549, 211002748274, 0⟩, ⟨3, 273, 1, 2814314, 8400000, 1274319154713, 1272972623266, 0⟩]
private theorem pr10_7_2ok : Graded 10 7 2 :=
  ⟨4, pr10_7_2, pr10_7_2i, by decide +kernel⟩

private def pr11_7_2 : Nat → Ticket 11 7 2
  | 0 => entry 558 c435_123_60 c424_116_58
  | 1 => entry 4234 c435_123_60 c424_116_58
  | 2 => entry 5851 c391_123_60 c380_116_58
  | _ => entry 9051 c394_136_64 c383_129_62
private def pr11_7_2i : List AQInterval := [⟨0, 380, 7, 1427738, 1664606, 0, 0, 0⟩, ⟨1, 370, 6, 1664607, 1915101, 175345132270, 160223742137, 0⟩, ⟨1, 380, 6, 1915102, 2288709, 25336154604, 20559047508, 0⟩, ⟨2, 347, 5, 2288710, 2964557, 151920841265, 142995760759, 0⟩, ⟨3, 300, 1, 2964558, 8400000, 1635273066956, 1633480576976, 0⟩]
private theorem pr11_7_2ok : Graded 11 7 2 :=
  ⟨4, pr11_7_2, pr11_7_2i, by decide +kernel⟩

private def pr12_7_2 : Nat → Ticket 12 7 2
  | 0 => entry 543 c431_112_54 c419_105_52
  | 1 => entry 4695 c398_112_54 c386_105_52
  | 2 => entry 4521 c380_112_54 c368_105_52
  | 3 => entry 5247 c321_112_54 c309_105_52
  | _ => entry 6766 c311_112_54 c299_105_52
private def pr12_7_2i : List AQInterval := [⟨0, 374, 6, 1558809, 1847570, 19229718505, 12165682336, 0⟩, ⟨1, 348, 6, 1847571, 2063479, 0, 0, 0⟩, ⟨2, 332, 5, 2063480, 2479571, 97454586479, 91616776968, 0⟩, ⟨3, 287, 4, 2479572, 3200754, 162834361729, 158071244383, 0⟩, ⟨4, 226, 0, 3200755, 8400000, 1013840464620, 1013534533462, 0⟩]
private theorem pr12_7_2ok : Graded 12 7 2 :=
  ⟨5, pr12_7_2, pr12_7_2i, by decide +kernel⟩

private def pr13_7_2 : Nat → Ticket 13 7 2
  | 0 => entry 586 c450_136_64 c437_129_62
  | 1 => entry 4084 c450_136_64 c437_129_62
  | 2 => entry 5390 c450_136_64 c437_129_62
  | _ => entry 7114 c450_136_64 c437_129_62
private def pr13_7_2i : List AQInterval := [⟨0, 402, 7, 1689880, 1943773, 86659304847, 74654011979, 0⟩, ⟨0, 412, 7, 1943774, 2174100, 35301216198, 7146676155, 0⟩, ⟨1, 399, 6, 2174101, 2469182, 274829457954, 256942833611, 0⟩, ⟨2, 408, 6, 2469183, 2951661, 0, 0, 0⟩, ⟨3, 408, 5, 2951662, 3871628, 186055006219, 178044461207, 0⟩, ⟨2, 331, 0, 3871629, 8400000, 0, 0, 0⟩]
private theorem pr13_7_2ok : Graded 13 7 2 :=
  ⟨4, pr13_7_2, pr13_7_2i, by decide +kernel⟩

private def pr14_7_2 : Nat → Ticket 14 7 2
  | 0 => entry 586 c450_136_64 c436_129_62
  | 1 => entry 4234 c435_123_60 c421_116_58
  | 2 => entry 5851 c391_123_60 c377_116_58
  | 3 => entry 6270 c415_136_64 c401_129_62
  | _ => entry 6468 c432_136_64 c418_129_62
private def pr14_7_2i : List AQInterval := [⟨0, 407, 7, 1820951, 2071235, 0, 0, 0⟩, ⟨1, 384, 6, 2071236, 2347064, 0, 0, 0⟩, ⟨2, 347, 5, 2347065, 2846262, 208827164742, 198513184895, 0⟩, ⟨3, 380, 5, 2846263, 3640510, 143593746120, 135275262370, 0⟩, ⟨4, 316, 0, 3640511, 8400000, 2122634459946, 2121413937499, 0⟩]
private theorem pr14_7_2ok : Graded 14 7 2 :=
  ⟨5, pr14_7_2, pr14_7_2i, by decide +kernel⟩

private def pr15_7_2 : Nat → Ticket 15 7 2
  | 0 => entry 586 c450_136_64 c435_129_62
  | 1 => entry 4084 c450_136_64 c435_129_62
  | 2 => entry 5211 c430_136_64 c415_129_62
  | 3 => entry 6878 c430_136_64 c415_129_62
  | _ => entry 4724 c378_136_64 c363_129_62
private def pr15_7_2i : List AQInterval := [⟨0, 412, 7, 1952022, 2182043, 0, 0, 0⟩, ⟨0, 420, 7, 2182044, 2308155, 0, 0, 0⟩, ⟨1, 403, 6, 2308156, 2579900, 194893527087, 181392533563, 0⟩, ⟨2, 397, 6, 2579901, 2997947, 0, 0, 0⟩, ⟨3, 394, 5, 2997948, 3837860, 87724162107, 80493746203, 0⟩, ⟨4, 278, 0, 3837861, 8400000, 1194662876226, 1194091270481, 0⟩]
private theorem pr15_7_2ok : Graded 15 7 2 :=
  ⟨5, pr15_7_2, pr15_7_2i, by decide +kernel⟩

private def pr16_7_2 : Nat → Ticket 16 7 2
  | 0 => entry 560 c437_123_60 c421_116_58
  | 1 => entry 3904 c437_123_60 c421_116_58
  | 2 => entry 4708 c389_123_60 c373_116_58
  | 3 => entry 5637 c342_123_60 c326_116_58
  | 4 => entry 7440 c342_123_60 c326_116_58
  | _ => entry 12962 c342_123_60 c326_116_58
private def pr16_7_2i : List AQInterval := [⟨0, 395, 6, 2083093, 2308907, 58848875636, 51748261609, 0⟩, ⟨1, 393, 6, 2308908, 2503605, 0, 0, 0⟩, ⟨2, 350, 5, 2503606, 2879828, 139237748069, 131125818012, 0⟩, ⟨3, 310, 4, 2879829, 3611296, 207533202267, 199828846396, 0⟩, ⟨4, 286, 2, 3611297, 6599015, 659730313090, 657611161779, 0⟩, ⟨5, 251, 0, 6599016, 8400000, 0, 0, 0⟩]
private theorem pr16_7_2ok : Graded 16 7 2 :=
  ⟨6, pr16_7_2, pr16_7_2i, by decide +kernel⟩

private def pr17_7_2 : Nat → Ticket 17 7 2
  | 0 => entry 558 c435_123_60 c418_116_58
  | 1 => entry 4312 c432_136_64 c415_129_62
  | 2 => entry 5851 c391_123_60 c374_116_58
  | 3 => entry 5670 c375_123_60 c358_116_58
  | _ => entry 6468 c432_136_64 c415_129_62
private def pr17_7_2i : List AQInterval := [⟨0, 399, 6, 2214164, 2440410, 24750290950, 17768378375, 0⟩, ⟨1, 394, 6, 2440411, 2710162, 70397732770, 62158303361, 0⟩, ⟨2, 357, 5, 2710163, 3258692, 9845149638, 4852904828, 0⟩, ⟨3, 345, 4, 3258693, 4190860, 199836215974, 193973851927, 0⟩, ⟨4, 317, 0, 4190861, 8400000, 1931338911989, 1930116820289, 0⟩]
private theorem pr17_7_2ok : Graded 17 7 2 :=
  ⟨5, pr17_7_2, pr17_7_2i, by decide +kernel⟩

private def pr18_7_2 : Nat → Ticket 18 7 2
  | 0 => entry 558 c435_123_60 c417_116_58
  | 1 => entry 4312 c432_136_64 c414_129_62
  | 2 => entry 3780 c375_123_60 c357_116_58
  | 3 => entry 6468 c432_136_64 c414_129_62
  | 4 => entry 9051 c394_136_64 c376_129_62
  | _ => entry 14553 c432_136_64 c414_129_62
private def pr18_7_2i : List AQInterval := [⟨0, 403, 6, 2345235, 2523858, 0, 0, 0⟩, ⟨1, 396, 6, 2523859, 2753369, 32509854536, 24184044069, 0⟩, ⟨2, 349, 5, 2753370, 3140841, 2556327967, 0, 0⟩, ⟨3, 400, 5, 3140842, 3890493, 111274504620, 103672996649, 0⟩, ⟨4, 349, 3, 3890494, 6120300, 549104560733, 545375644197, 0⟩, ⟨5, 317, 0, 6120301, 8400000, 0, 0, 0⟩]
private theorem pr18_7_2ok : Graded 18 7 2 :=
  ⟨6, pr18_7_2, pr18_7_2i, by decide +kernel⟩

private def pr19_7_2 : Nat → Ticket 19 7 2
  | 0 => entry 551 c415_136_64 c396_129_62
  | 1 => entry 3901 c391_123_60 c372_116_58
  | 2 => entry 6034 c394_136_64 c375_129_62
  | _ => entry 6468 c432_136_64 c413_129_62
private def pr19_7_2i : List AQInterval := [⟨0, 390, 6, 2476306, 2571048, 143205954140, 118039925888, 0⟩, ⟨0, 395, 6, 2571049, 2763047, 84617031335, 76171261145, 0⟩, ⟨1, 360, 5, 2763048, 3091097, 65078720136, 56956554551, 0⟩, ⟨2, 370, 5, 3091098, 3728165, 0, 0, 0⟩, ⟨2, 370, 4, 3728166, 4875526, 200729670968, 193821650168, 0⟩, ⟨3, 317, 0, 4875527, 8400000, 0, 0, 0⟩]
private theorem pr19_7_2ok : Graded 19 7 2 :=
  ⟨4, pr19_7_2, pr19_7_2i, by decide +kernel⟩

private def pr20_7_2 : Nat → Ticket 20 7 2
  | 0 => entry 551 c415_136_64 c395_129_62
  | 1 => entry 3901 c391_123_60 c371_116_58
  | 2 => entry 4023 c394_136_64 c374_129_62
  | 3 => entry 6034 c394_136_64 c374_129_62
  | _ => entry 6468 c432_136_64 c412_129_62
private def pr20_7_2i : List AQInterval := [⟨0, 397, 6, 2607377, 2845514, 8876590921, 237359620, 0⟩, ⟨1, 362, 5, 2845515, 3151234, 38199582703, 33058668404, 0⟩, ⟨2, 374, 5, 3151235, 3642879, 0, 0, 0⟩, ⟨3, 367, 4, 3642880, 4664134, 276857189395, 268423723851, 0⟩, ⟨4, 316, 0, 4664135, 8400000, 2157073659792, 2155991346640, 0⟩]
private theorem pr20_7_2ok : Graded 20 7 2 :=
  ⟨5, pr20_7_2, pr20_7_2i, by decide +kernel⟩

private def pr21_7_2 : Nat → Ticket 21 7 2
  | 0 => entry 568 c432_136_64 c411_129_62
  | 1 => entry 3901 c391_123_60 c370_116_58
  | 2 => entry 6034 c394_136_64 c373_129_62
  | _ => entry 6468 c432_136_64 c411_129_62
private def pr21_7_2i : List AQInterval := [⟨0, 413, 6, 2738448, 2947180, 0, 0, 0⟩, ⟨1, 364, 5, 2947181, 3216428, 179923193, 1669093112, 0⟩, ⟨2, 373, 5, 3216429, 3795066, 0, 0, 0⟩, ⟨2, 371, 4, 3795067, 4885978, 189796028249, 183919509908, 0⟩, ⟨3, 317, 0, 4885979, 8400000, 1859782947432, 1858679771659, 0⟩]
private theorem pr21_7_2ok : Graded 21 7 2 :=
  ⟨4, pr21_7_2, pr21_7_2i, by decide +kernel⟩

private def pr22_7_2 : Nat → Ticket 22 7 2
  | 0 => entry 578 c442_136_64 c420_129_62
  | 1 => entry 3579 c378_136_64 c356_129_62
  | 2 => entry 3871 c420_136_64 c398_129_62
  | _ => entry 6235 c378_136_64 c356_129_62
private def pr22_7_2i : List AQInterval := [⟨0, 426, 6, 2869519, 3091377, 0, 0, 0⟩, ⟨1, 359, 5, 3091378, 3380016, 26727593758, 18748459539, 0⟩, ⟨2, 399, 5, 3380017, 3830198, 9322607122, 2753408362, 0⟩, ⟨3, 358, 4, 3830199, 4895684, 6604402797, 2234060850, 0⟩, ⟨3, 277, 0, 4895685, 8400000, 1848005008129, 1847331718515, 0⟩]
private theorem pr22_7_2ok : Graded 22 7 2 :=
  ⟨4, pr22_7_2, pr22_7_2i, by decide +kernel⟩

private def pr23_7_2 : Nat → Ticket 23 7 2
  | 0 => entry 499 c367_132_66 c344_125_64
  | 1 => entry 5047 c417_132_66 c394_125_64
  | 2 => entry 6198 c379_132_66 c356_125_64
  | _ => entry 7988 c367_132_66 c344_125_64
private def pr23_7_2i : List AQInterval := [⟨0, 357, 5, 3000590, 3186550, 110207863931, 97121899470, 0⟩, ⟨0, 363, 5, 3186551, 3465529, 18365492683, 12501814778, 0⟩, ⟨1, 397, 5, 3465530, 3899507, 0, 0, 0⟩, ⟨2, 360, 4, 3899508, 4893369, 0, 0, 0⟩, ⟨3, 294, 1, 4893370, 8400000, 1193299029281, 1191643656673, 0⟩]
private theorem pr23_7_2ok : Graded 23 7 2 :=
  ⟨4, pr23_7_2, pr23_7_2i, by decide +kernel⟩

private def pr24_7_2 : Nat → Ticket 24 7 2
  | 0 => entry 506 c378_128_63 c354_121_61
  | 1 => entry 3371 c356_128_63 c332_121_61
  | 2 => entry 4650 c378_128_63 c354_121_61
  | 3 => entry 5872 c356_128_63 c332_121_61
  | _ => entry 7751 c356_128_63 c332_121_61
private def pr24_7_2i : List AQInterval := [⟨0, 370, 5, 3131661, 3431753, 0, 0, 0⟩, ⟨1, 333, 4, 3431754, 3781848, 190195936017, 182271785731, 0⟩, ⟨2, 358, 4, 3781849, 4541212, 54593894300, 50499159175, 0⟩, ⟨3, 335, 3, 4541213, 6212645, 153141461226, 149806866064, 0⟩, ⟨4, 262, 0, 6212646, 8400000, 0, 0, 0⟩]
private theorem pr24_7_2ok : Graded 24 7 2 :=
  ⟨5, pr24_7_2, pr24_7_2i, by decide +kernel⟩

private def pr25_7_2 : Nat → Ticket 25 7 2
  | 0 => entry 423 c311_112_54 c286_105_52
  | 1 => entry 4283 c354_112_54 c329_105_52
  | 2 => entry 5126 c311_112_54 c286_105_52
  | _ => entry 6766 c311_112_54 c286_105_52
private def pr25_7_2i : List AQInterval := [⟨0, 305, 4, 3262732, 3562780, 30466548385, 27807059874, 0⟩, ⟨1, 334, 4, 3562781, 4012227, 0, 0, 0⟩, ⟨2, 291, 3, 4012228, 5170075, 48603699586, 46601791299, 0⟩, ⟨3, 256, 1, 5170076, 8400000, 630579997481, 629374593751, 0⟩]
private theorem pr25_7_2ok : Graded 25 7 2 :=
  ⟨4, pr25_7_2, pr25_7_2i, by decide +kernel⟩

private def pr26_7_2 : Nat → Ticket 26 7 2
  | 0 => entry 530 c394_136_64 c368_129_62
  | 1 => entry 3780 c375_123_60 c349_116_58
  | 2 => entry 6034 c394_136_64 c368_129_62
  | _ => entry 8505 c375_123_60 c349_116_58
private def pr26_7_2i : List AQInterval := [⟨0, 388, 5, 3393803, 3722931, 8101562445, 1706601357, 0⟩, ⟨1, 354, 4, 3722932, 4198208, 107978805000, 102110097948, 0⟩, ⟨2, 378, 4, 4198209, 5201403, 0, 0, 0⟩, ⟨3, 329, 2, 5201404, 8400000, 572942610850, 570618376061, 0⟩]
private theorem pr26_7_2ok : Graded 26 7 2 :=
  ⟨4, pr26_7_2, pr26_7_2i, by decide +kernel⟩

private def pr27_7_2 : Nat → Ticket 27 7 2
  | 0 => entry 537 c401_136_64 c374_129_62
  | 1 => entry 3579 c378_136_64 c351_129_62
  | _ => entry 6235 c378_136_64 c351_129_62
private def pr27_7_2i : List AQInterval := [⟨0, 398, 5, 3524874, 3889176, 0, 0, 0⟩, ⟨1, 360, 4, 3889177, 4453999, 118567333499, 113480345746, 0⟩, ⟨2, 372, 4, 4454000, 5426013, 0, 0, 0⟩, ⟨2, 338, 2, 5426014, 8400000, 751559426908, 748711115021, 0⟩]
private theorem pr27_7_2ok : Graded 27 7 2 :=
  ⟨3, pr27_7_2, pr27_7_2i, by decide +kernel⟩

private def pr28_7_2 : Nat → Ticket 28 7 2
  | 0 => entry 540 c408_132_66 c380_125_64
  | 1 => entry 3474 c367_132_66 c339_125_64
  | _ => entry 6052 c367_132_66 c339_125_64
private def pr28_7_2i : List AQInterval := [⟨0, 407, 5, 3655945, 3927151, 0, 0, 0⟩, ⟨1, 353, 4, 3927152, 4473141, 0, 0, 0⟩, ⟨2, 339, 3, 4473142, 5709481, 383207363245, 373737139483, 0⟩, ⟨2, 300, 1, 5709482, 8400000, 1098575010099, 1096969096320, 0⟩]
private theorem pr28_7_2ok : Graded 28 7 2 :=
  ⟨3, pr28_7_2, pr28_7_2i, by decide +kernel⟩

private def pr29_7_2 : Nat → Ticket 29 7 2
  | 0 => entry 556 c420_136_64 c391_129_62
  | 1 => entry 3579 c378_136_64 c349_129_62
  | _ => entry 6235 c378_136_64 c349_129_62
private def pr29_7_2i : List AQInterval := [⟨0, 419, 5, 3787016, 4111285, 0, 0, 0⟩, ⟨1, 365, 4, 4111286, 4711533, 44565352, 0, 0⟩, ⟨2, 351, 3, 4711534, 6131865, 354919360553, 347879635674, 0⟩, ⟨2, 278, 0, 6131866, 8400000, 1527746784986, 1527175927860, 0⟩]
private theorem pr29_7_2ok : Graded 29 7 2 :=
  ⟨3, pr29_7_2, pr29_7_2i, by decide +kernel⟩

private def pr30_7_2 : Nat → Ticket 30 7 2
  | 0 => entry 510 c375_135_66 c345_128_64
  | 1 => entry 3710 c398_135_66 c368_128_64
  | 2 => entry 6197 c375_135_66 c345_128_64
  | _ => entry 8180 c375_135_66 c345_128_64
private def pr30_7_2i : List AQInterval := [⟨0, 365, 4, 3918087, 4296387, 204825136306, 197566768659, 0⟩, ⟨1, 384, 4, 4296388, 4915194, 26903790695, 22121697950, 0⟩, ⟨2, 353, 3, 4915195, 6501409, 186455356992, 182311403014, 0⟩, ⟨3, 276, 0, 6501410, 8400000, 0, 0, 0⟩]
private theorem pr30_7_2ok : Graded 30 7 2 :=
  ⟨4, pr30_7_2, pr30_7_2i, by decide +kernel⟩

private def pr31_7_2 : Nat → Ticket 31 7 2
  | 0 => entry 484 c356_128_63 c325_121_61
  | 1 => entry 4449 c356_128_63 c325_121_61
  | _ => entry 7751 c356_128_63 c325_121_61
private def pr31_7_2i : List AQInterval := [⟨0, 357, 4, 4049158, 4592645, 0, 0, 0⟩, ⟨1, 334, 3, 4592646, 5602918, 254340815021, 248263520470, 0⟩, ⟨2, 319, 2, 5602919, 8400000, 455570378291, 452714422533, 0⟩]
private theorem pr31_7_2ok : Graded 31 7 2 :=
  ⟨3, pr31_7_2, pr31_7_2i, by decide +kernel⟩

private def pr32_7_2 : Nat → Ticket 32 7 2
  | 0 => entry 499 c367_132_66 c335_125_64
  | 1 => entry 4585 c367_132_66 c335_125_64
  | _ => entry 6052 c367_132_66 c335_125_64
private def pr32_7_2i : List AQInterval := [⟨0, 368, 4, 4180229, 4764198, 0, 0, 0⟩, ⟨1, 345, 3, 4764199, 5856652, 277383680440, 270808237814, 0⟩, ⟨2, 332, 2, 5856653, 8400000, 541358394158, 537963354380, 0⟩]
private theorem pr32_7_2ok : Graded 32 7 2 :=
  ⟨3, pr32_7_2, pr32_7_2i, by decide +kernel⟩

private def pr33_7_2 : Nat → Ticket 33 7 2
  | 0 => entry 514 c378_136_64 c345_129_62
  | 1 => entry 4724 c378_136_64 c345_129_62
  | _ => entry 6235 c378_136_64 c345_129_62
private def pr33_7_2i : List AQInterval := [⟨0, 379, 4, 4311300, 4929599, 36737037352, 31235482445, 0⟩, ⟨1, 355, 3, 4929600, 6056186, 309292538687, 303823380463, 0⟩, ⟨2, 343, 2, 6056187, 8400000, 637227841159, 633415065310, 0⟩]
private theorem pr33_7_2ok : Graded 33 7 2 :=
  ⟨3, pr33_7_2, pr33_7_2i, by decide +kernel⟩

private def pr34_7_2 : Nat → Ticket 34 7 2
  | 0 => entry 514 c378_136_64 c344_129_62
  | _ => entry 4724 c378_136_64 c344_129_62
private def pr34_7_2i : List AQInterval := [⟨0, 382, 4, 4442371, 5068198, 0, 0, 0⟩, ⟨1, 358, 3, 5068199, 6290742, 243121769263, 238191760989, 0⟩, ⟨1, 348, 2, 6290743, 8400000, 651676485967, 645199014856, 0⟩]
private theorem pr34_7_2ok : Graded 34 7 2 :=
  ⟨2, pr34_7_2, pr34_7_2i, by decide +kernel⟩

private def pr35_7_2 : Nat → Ticket 35 7 2
  | 0 => entry 521 c389_132_66 c354_125_64
  | _ => entry 4585 c367_132_66 c332_125_64
private def pr35_7_2i : List AQInterval := [⟨0, 393, 4, 4573442, 5134562, 0, 0, 0⟩, ⟨1, 351, 3, 5134563, 6365367, 80389756430, 76754730960, 0⟩, ⟨1, 341, 2, 6365368, 8400000, 508552519818, 504460376344, 0⟩]
private theorem pr35_7_2ok : Graded 35 7 2 :=
  ⟨2, pr35_7_2, pr35_7_2i, by decide +kernel⟩

private def pr36_7_2 : Nat → Ticket 36 7 2
  | 0 => entry 533 c398_135_66 c362_128_64
  | _ => entry 4695 c375_135_66 c339_128_64
private def pr36_7_2i : List AQInterval := [⟨0, 402, 4, 4704513, 5275322, 0, 0, 0⟩, ⟨1, 359, 3, 5275323, 6548305, 89409068879, 85570825134, 0⟩, ⟨1, 349, 2, 6548306, 8400000, 524235859464, 520608208229, 0⟩]
private theorem pr36_7_2ok : Graded 36 7 2 :=
  ⟨2, pr36_7_2, pr36_7_2i, by decide +kernel⟩

private def pr37_7_2 : Nat → Ticket 37 7 2
  | 0 => entry 529 c397_132_66 c360_125_64
  | _ => entry 4585 c367_132_66 c330_125_64
private def pr37_7_2i : List AQInterval := [⟨0, 405, 4, 4835584, 5364088, 0, 0, 0⟩, ⟨1, 354, 3, 5364089, 6567098, 0, 0, 0⟩, ⟨1, 343, 2, 6567099, 8400000, 453020054246, 449317872170, 0⟩]
private theorem pr37_7_2ok : Graded 37 7 2 :=
  ⟨2, pr37_7_2, pr37_7_2i, by decide +kernel⟩

private def pr38_7_2 : Nat → Ticket 38 7 2
  | 0 => entry 541 c406_135_66 c368_128_64
  | _ => entry 4695 c375_135_66 c337_128_64
private def pr38_7_2i : List AQInterval := [⟨0, 414, 4, 4966655, 5511867, 0, 0, 0⟩, ⟨1, 363, 3, 5511868, 6818641, 0, 0, 0⟩, ⟨1, 352, 2, 6818642, 8400000, 424687531290, 421747586333, 0⟩]
private theorem pr38_7_2ok : Graded 38 7 2 :=
  ⟨2, pr38_7_2, pr38_7_2i, by decide +kernel⟩

private def pr39_7_2 : Nat → Ticket 39 7 2
  | 0 => entry 3181 c345_112_54 c306_105_52
  | 1 => entry 4198 c345_112_54 c306_105_52
  | _ => entry 5541 c345_112_54 c306_105_52
private def pr39_7_2i : List AQInterval := [⟨0, 333, 3, 5097726, 5608307, 30589619961, 27955242499, 0⟩, ⟨1, 343, 3, 5608308, 6415072, 0, 0, 0⟩, ⟨2, 321, 2, 6415073, 8400000, 252916848887, 249673016632, 0⟩]
private theorem pr39_7_2ok : Graded 39 7 2 :=
  ⟨3, pr39_7_2, pr39_7_2i, by decide +kernel⟩

private def pr40_7_2 : Nat → Ticket 40 7 2
  | 0 => entry 484 c356_128_63 c316_121_61
  | 1 => entry 6355 c396_128_63 c356_121_61
  | _ => entry 10231 c356_128_63 c316_121_61
private def pr40_7_2i : List AQInterval := [⟨0, 354, 3, 5228797, 6125430, 141489084299, 136925966951, 0⟩, ⟨1, 388, 3, 6125431, 7596892, 0, 0, 0⟩, ⟨2, 257, 0, 7596893, 8400000, 1345843176087, 1345411605594, 0⟩]
private theorem pr40_7_2ok : Graded 40 7 2 :=
  ⟨3, pr40_7_2, pr40_7_2i, by decide +kernel⟩

private def pr41_7_2 : Nat → Ticket 41 7 2
  | 0 => entry 465 c342_123_60 c301_116_58
  | _ => entry 5637 c342_123_60 c301_116_58
private def pr41_7_2i : List AQInterval := [⟨0, 345, 3, 5359868, 6233833, 0, 0, 0⟩, ⟨1, 316, 2, 6233834, 8400000, 274226937374, 271396417255, 0⟩]
private theorem pr41_7_2ok : Graded 41 7 2 :=
  ⟨2, pr41_7_2, pr41_7_2i, by decide +kernel⟩

private def pr42_7_2 : Nat → Ticket 42 7 2
  | 0 => entry 484 c356_128_63 c314_121_61
  | _ => entry 4449 c356_128_63 c314_121_61
private def pr42_7_2i : List AQInterval := [⟨0, 359, 3, 5490939, 6497315, 36727998063, 33494418169, 0⟩, ⟨1, 331, 2, 6497316, 8400000, 406421999389, 399260789174, 0⟩]
private theorem pr42_7_2ok : Graded 42 7 2 :=
  ⟨2, pr42_7_2, pr42_7_2i, by decide +kernel⟩

private def pr43_7_2 : Nat → Ticket 43 7 2
  | 0 => entry 484 c356_128_63 c313_121_61
  | _ => entry 4449 c356_128_63 c313_121_61
private def pr43_7_2i : List AQInterval := [⟨0, 361, 3, 5622010, 6630907, 0, 0, 0⟩, ⟨1, 333, 2, 6630908, 8400000, 342051585626, 337385572300, 0⟩]
private theorem pr43_7_2ok : Graded 43 7 2 :=
  ⟨2, pr43_7_2, pr43_7_2i, by decide +kernel⟩

private def pr44_7_2 : Nat → Ticket 44 7 2
  | 0 => entry 514 c378_136_64 c334_129_62
  | _ => entry 6235 c378_136_64 c334_129_62
private def pr44_7_2i : List AQInterval := [⟨0, 379, 3, 5753081, 6790358, 128243279052, 123910360227, 0⟩, ⟨1, 348, 2, 6790359, 8400000, 491111819527, 485476968859, 0⟩]
private theorem pr44_7_2ok : Graded 44 7 2 :=
  ⟨2, pr44_7_2, pr44_7_2i, by decide +kernel⟩

private def pr45_7_2 : Nat → Ticket 45 7 2
  | _ => entry 2943 c311_112_54 c266_105_52
private def pr45_7_2i : List AQInterval := [⟨0, 288, 2, 5884152, 6900673, 187255531383, 184012430998, 0⟩, ⟨0, 305, 2, 6900674, 8400000, 0, 0, 0⟩]
private theorem pr45_7_2ok : Graded 45 7 2 :=
  ⟨1, pr45_7_2, pr45_7_2i, by decide +kernel⟩

private def pr46_7_2 : Nat → Ticket 46 7 2
  | 0 => entry 4023 c394_136_64 c348_129_62
  | _ => entry 6468 c432_136_64 c386_129_62
private def pr46_7_2i : List AQInterval := [⟨0, 384, 3, 6015223, 7006300, 26623572055, 22775309024, 0⟩, ⟨1, 430, 3, 7006301, 8400000, 0, 0, 0⟩]
private theorem pr46_7_2ok : Graded 46 7 2 :=
  ⟨2, pr46_7_2, pr46_7_2i, by decide +kernel⟩

private def pr47_7_2 : Nat → Ticket 47 7 2
  | 0 => entry 514 c378_136_64 c331_129_62
  | _ => entry 3579 c378_136_64 c331_129_62
private def pr47_7_2i : List AQInterval := [⟨0, 386, 3, 6146294, 7260052, 0, 0, 0⟩, ⟨1, 358, 2, 7260053, 8400000, 442709919497, 437689539704, 0⟩]
private theorem pr47_7_2ok : Graded 47 7 2 :=
  ⟨2, pr47_7_2, pr47_7_2i, by decide +kernel⟩

private def pr48_7_2 : Nat → Ticket 48 7 2
  | 0 => entry 530 c394_136_64 c346_129_62
  | _ => entry 2875 c432_136_64 c384_129_62
private def pr48_7_2i : List AQInterval := [⟨0, 399, 3, 6277365, 7295129, 66310991576, 62136498209, 0⟩, ⟨1, 439, 3, 7295130, 8400000, 0, 0, 0⟩]
private theorem pr48_7_2ok : Graded 48 7 2 :=
  ⟨2, pr48_7_2, pr48_7_2i, by decide +kernel⟩

private def pr49_7_2 : Nat → Ticket 49 7 2
  | 0 => entry 530 c394_136_64 c345_129_62
  | _ => entry 4312 c432_136_64 c383_129_62
private def pr49_7_2i : List AQInterval := [⟨0, 401, 3, 6408436, 7441974, 8518361001, 4808717658, 0⟩, ⟨1, 441, 3, 7441975, 8400000, 0, 0, 0⟩]
private theorem pr49_7_2ok : Graded 49 7 2 :=
  ⟨2, pr49_7_2, pr49_7_2i, by decide +kernel⟩

private def pr50_7_2 : Nat → Ticket 50 7 2
  | 0 => entry 530 c394_136_64 c344_129_62
  | _ => entry 4312 c432_136_64 c382_129_62
private def pr50_7_2i : List AQInterval := [⟨0, 403, 3, 6539507, 7549741, 0, 0, 0⟩, ⟨1, 443, 3, 7549742, 8400000, 0, 0, 0⟩]
private theorem pr50_7_2ok : Graded 50 7 2 :=
  ⟨2, pr50_7_2, pr50_7_2i, by decide +kernel⟩

private def pr51_7_2 : Nat → Ticket 51 7 2
  | 0 => entry 3236 c342_123_60 c291_116_58
  | _ => entry 4271 c342_123_60 c291_116_58
private def pr51_7_2i : List AQInterval := [⟨0, 320, 2, 6670578, 8137611, 199158072207, 196370558722, 0⟩, ⟨1, 341, 2, 8137612, 8400000, 0, 0, 0⟩]
private theorem pr51_7_2ok : Graded 51 7 2 :=
  ⟨2, pr51_7_2, pr51_7_2i, by decide +kernel⟩

private def pr52_7_2 : Nat → Ticket 52 7 2
  | 0 => entry 537 c401_136_64 c349_129_62
  | _ => entry 3579 c378_136_64 c326_129_62
private def pr52_7_2i : List AQInterval := [⟨0, 414, 3, 6801649, 7854594, 0, 0, 0⟩, ⟨1, 365, 2, 7854595, 8400000, 179399278264, 176731559187, 0⟩]
private theorem pr52_7_2ok : Graded 52 7 2 :=
  ⟨2, pr52_7_2, pr52_7_2i, by decide +kernel⟩

private def pr53_7_2 : Nat → Ticket 53 7 2
  | _ => entry 2452 c342_123_60 c289_116_58
private def pr53_7_2i : List AQInterval := [⟨0, 324, 2, 6932720, 8400000, 121436112239, 119403655161, 0⟩]
private theorem pr53_7_2ok : Graded 53 7 2 :=
  ⟨1, pr53_7_2, pr53_7_2i, by decide +kernel⟩

private def pr54_7_2 : Nat → Ticket 54 7 2
  | _ => entry 1067 c342_123_60 c288_116_58
private def pr54_7_2i : List AQInterval := [⟨0, 328, 2, 7063791, 8400000, 114598313117, 112549105618, 0⟩]
private theorem pr54_7_2ok : Graded 54 7 2 :=
  ⟨1, pr54_7_2, pr54_7_2i, by decide +kernel⟩

private def pr55_7_2 : Nat → Ticket 55 7 2
  | _ => entry 465 c342_123_60 c287_116_58
private def pr55_7_2i : List AQInterval := [⟨0, 331, 2, 7194862, 8400000, 96072328682, 94029453110, 0⟩]
private theorem pr55_7_2ok : Graded 55 7 2 :=
  ⟨1, pr55_7_2, pr55_7_2i, by decide +kernel⟩

private def pr56_7_2 : Nat → Ticket 56 7 2
  | _ => entry 2855 c345_112_54 c289_105_52
private def pr56_7_2i : List AQInterval := [⟨0, 329, 2, 7325933, 8400000, 107119648336, 105214749140, 0⟩]
private theorem pr56_7_2ok : Graded 56 7 2 :=
  ⟨1, pr56_7_2, pr56_7_2i, by decide +kernel⟩

private def pr57_7_2 : Nat → Ticket 57 7 2
  | _ => entry 1384 c345_112_54 c288_105_52
private def pr57_7_2i : List AQInterval := [⟨0, 334, 2, 7457004, 8400000, 120256835926, 117945835938, 0⟩]
private theorem pr57_7_2ok : Graded 57 7 2 :=
  ⟨1, pr57_7_2, pr57_7_2i, by decide +kernel⟩

private def pr58_7_2 : Nat → Ticket 58 7 2
  | _ => entry 7114 c450_136_64 c392_129_62
private def pr58_7_2i : List AQInterval := [⟨0, 445, 3, 7588075, 8400000, 24738760222, 19833893376, 0⟩]
private theorem pr58_7_2ok : Graded 58 7 2 :=
  ⟨1, pr58_7_2, pr58_7_2i, by decide +kernel⟩

private def pr59_7_2 : Nat → Ticket 59 7 2
  | _ => entry 568 c432_136_64 c373_129_62
private def pr59_7_2i : List AQInterval := [⟨0, 449, 3, 7719146, 8400000, 0, 0, 0⟩]
private theorem pr59_7_2ok : Graded 59 7 2 :=
  ⟨1, pr59_7_2, pr59_7_2i, by decide +kernel⟩

private def pr60_7_2 : Nat → Ticket 60 7 2
  | _ => entry 1278 c432_136_64 c372_129_62
private def pr60_7_2i : List AQInterval := [⟨0, 447, 3, 7850217, 8400000, 0, 0, 0⟩]
private theorem pr60_7_2ok : Graded 60 7 2 :=
  ⟨1, pr60_7_2, pr60_7_2i, by decide +kernel⟩

theorem group_7_2 (d : Nat) (h1 : 5 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 7 2) : Graded d 7 2 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact pr5_7_2ok
  | 6 => exact pr6_7_2ok
  | 7 => exact pr7_7_2ok
  | 8 => exact pr8_7_2ok
  | 9 => exact pr9_7_2ok
  | 10 => exact pr10_7_2ok
  | 11 => exact pr11_7_2ok
  | 12 => exact pr12_7_2ok
  | 13 => exact pr13_7_2ok
  | 14 => exact pr14_7_2ok
  | 15 => exact pr15_7_2ok
  | 16 => exact pr16_7_2ok
  | 17 => exact pr17_7_2ok
  | 18 => exact pr18_7_2ok
  | 19 => exact pr19_7_2ok
  | 20 => exact pr20_7_2ok
  | 21 => exact pr21_7_2ok
  | 22 => exact pr22_7_2ok
  | 23 => exact pr23_7_2ok
  | 24 => exact pr24_7_2ok
  | 25 => exact pr25_7_2ok
  | 26 => exact pr26_7_2ok
  | 27 => exact pr27_7_2ok
  | 28 => exact pr28_7_2ok
  | 29 => exact pr29_7_2ok
  | 30 => exact pr30_7_2ok
  | 31 => exact pr31_7_2ok
  | 32 => exact pr32_7_2ok
  | 33 => exact pr33_7_2ok
  | 34 => exact pr34_7_2ok
  | 35 => exact pr35_7_2ok
  | 36 => exact pr36_7_2ok
  | 37 => exact pr37_7_2ok
  | 38 => exact pr38_7_2ok
  | 39 => exact pr39_7_2ok
  | 40 => exact pr40_7_2ok
  | 41 => exact pr41_7_2ok
  | 42 => exact pr42_7_2ok
  | 43 => exact pr43_7_2ok
  | 44 => exact pr44_7_2ok
  | 45 => exact pr45_7_2ok
  | 46 => exact pr46_7_2ok
  | 47 => exact pr47_7_2ok
  | 48 => exact pr48_7_2ok
  | 49 => exact pr49_7_2ok
  | 50 => exact pr50_7_2ok
  | 51 => exact pr51_7_2ok
  | 52 => exact pr52_7_2ok
  | 53 => exact pr53_7_2ok
  | 54 => exact pr54_7_2ok
  | 55 => exact pr55_7_2ok
  | 56 => exact pr56_7_2ok
  | 57 => exact pr57_7_2ok
  | 58 => exact pr58_7_2ok
  | 59 => exact pr59_7_2ok
  | 60 => exact pr60_7_2ok
  | _ + 61 => omega

end
end Koala7049
