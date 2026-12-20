import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr6_7_1 : Nat → Ticket 6 7 1
  | 0 => entry 543 c431_112_54 c425_105_53
  | 1 => entry 4521 c380_112_54 c374_105_53
  | 2 => entry 5967 c380_112_54 c374_105_53
  | _ => entry 5126 c311_112_54 c305_105_53
private def pr6_7_1i : List AQInterval := [⟨0, 352, 7, 772383, 1093008, 0, 0, 0⟩, ⟨1, 310, 6, 1093009, 1374086, 89345617742, 80911464628, 0⟩, ⟨1, 321, 6, 1374087, 1764194, 0, 0, 0⟩, ⟨2, 324, 5, 1764195, 2482853, 103618609223, 98923703063, 0⟩, ⟨3, 228, 0, 2482854, 8400000, 0, 0, 0⟩]
private theorem pr6_7_1ok : Graded 6 7 1 :=
  ⟨4, pr6_7_1, pr6_7_1i, by decide +kernel⟩

private def pr7_7_1 : Nat → Ticket 7 7 1
  | 0 => entry 543 c431_112_54 c424_105_53
  | 1 => entry 3784 c431_112_54 c424_105_53
  | 2 => entry 4994 c431_112_54 c424_105_53
  | 3 => entry 6592 c431_112_54 c424_105_53
  | _ => entry 5126 c311_112_54 c304_105_53
private def pr7_7_1i : List AQInterval := [⟨0, 357, 7, 903454, 1196177, 0, 0, 0⟩, ⟨1, 352, 6, 1196178, 1483093, 89980247151, 82606569397, 0⟩, ⟨2, 361, 6, 1483094, 1895177, 0, 0, 0⟩, ⟨3, 364, 5, 1895178, 2628905, 174946444498, 169665763485, 0⟩, ⟨4, 228, 0, 2628906, 8400000, 0, 0, 0⟩]
private theorem pr7_7_1ok : Graded 7 7 1 :=
  ⟨5, pr7_7_1, pr7_7_1i, by decide +kernel⟩

private def pr8_7_1 : Nat → Ticket 8 7 1
  | 0 => entry 578 c450_128_63 c442_121_62
  | 1 => entry 4895 c404_128_63 c396_121_62
  | 2 => entry 6355 c396_128_63 c388_121_62
  | _ => entry 7751 c356_128_63 c348_121_62
private def pr8_7_1i : List AQInterval := [⟨0, 376, 7, 1034525, 1309286, 147238406470, 133374301297, 0⟩, ⟨0, 387, 7, 1309287, 1595708, 71652813769, 62126189617, 0⟩, ⟨1, 345, 6, 1595709, 1935477, 218765577376, 208119098330, 0⟩, ⟨2, 350, 6, 1935478, 2482010, 0, 0, 0⟩, ⟨3, 270, 1, 2482011, 8400000, 1261113588778, 1259818112349, 0⟩]
private theorem pr8_7_1ok : Graded 8 7 1 :=
  ⟨4, pr8_7_1, pr8_7_1i, by decide +kernel⟩

private def pr9_7_1 : Nat → Ticket 9 7 1
  | 0 => entry 543 c431_112_54 c422_105_53
  | 1 => entry 3784 c431_112_54 c422_105_53
  | 2 => entry 5559 c346_112_54 c337_105_53
  | 3 => entry 6766 c311_112_54 c302_105_53
  | _ => entry 5126 c311_112_54 c302_105_53
private def pr9_7_1i : List AQInterval := [⟨0, 361, 6, 1165596, 1472434, 149588922341, 141433904462, 0⟩, ⟨1, 361, 6, 1472435, 1748331, 46591330846, 42989805141, 0⟩, ⟨2, 297, 5, 1748332, 2195731, 142988725870, 134488158863, 0⟩, ⟨3, 272, 4, 2195732, 3079110, 186953952350, 181395150985, 0⟩, ⟨4, 228, 0, 3079111, 8400000, 0, 0, 0⟩]
private theorem pr9_7_1ok : Graded 9 7 1 :=
  ⟨5, pr9_7_1, pr9_7_1i, by decide +kernel⟩

private def pr10_7_1 : Nat → Ticket 10 7 1
  | 0 => entry 578 c450_128_63 c440_121_62
  | 1 => entry 4815 c396_128_63 c386_121_62
  | 2 => entry 6138 c378_128_63 c368_121_62
  | _ => entry 5872 c356_128_63 c346_121_62
private def pr10_7_1i : List AQInterval := [⟨0, 386, 7, 1296667, 1570563, 69936569881, 60728658946, 0⟩, ⟨0, 397, 7, 1570564, 1828913, 0, 0, 0⟩, ⟨1, 347, 6, 1828914, 2182069, 54175786150, 47635596400, 0⟩, ⟨2, 333, 5, 2182070, 2814313, 220182399549, 211002748274, 0⟩, ⟨3, 273, 1, 2814314, 8400000, 1274319154713, 1272972623266, 0⟩]
private theorem pr10_7_1ok : Graded 10 7 1 :=
  ⟨4, pr10_7_1, pr10_7_1i, by decide +kernel⟩

private def pr11_7_1 : Nat → Ticket 11 7 1
  | 0 => entry 543 c431_112_54 c420_105_53
  | 1 => entry 3784 c431_112_54 c420_105_53
  | 2 => entry 5361 c330_112_54 c319_105_53
  | 3 => entry 6197 c398_112_54 c387_105_53
  | _ => entry 6766 c311_112_54 c300_105_53
private def pr11_7_1i : List AQInterval := [⟨0, 369, 6, 1427738, 1715207, 57479232353, 49601360047, 0⟩, ⟨1, 369, 6, 1715208, 1961607, 0, 0, 0⟩, ⟨2, 291, 5, 1961608, 2371903, 43260722530, 38890714648, 0⟩, ⟨3, 353, 5, 2371904, 3045441, 0, 0, 0⟩, ⟨4, 226, 0, 3045442, 8400000, 988055691080, 987763669710, 0⟩]
private theorem pr11_7_1ok : Graded 11 7 1 :=
  ⟨5, pr11_7_1, pr11_7_1i, by decide +kernel⟩

private def pr12_7_1 : Nat → Ticket 12 7 1
  | 0 => entry 543 c431_112_54 c419_105_53
  | 1 => entry 4695 c398_112_54 c386_105_53
  | 2 => entry 4521 c380_112_54 c368_105_53
  | 3 => entry 5247 c321_112_54 c309_105_53
  | _ => entry 6766 c311_112_54 c299_105_53
private def pr12_7_1i : List AQInterval := [⟨0, 374, 6, 1558809, 1847570, 19229718505, 12165682336, 0⟩, ⟨1, 348, 6, 1847571, 2063479, 0, 0, 0⟩, ⟨2, 332, 5, 2063480, 2479571, 97454586479, 91616776968, 0⟩, ⟨3, 287, 4, 2479572, 3200754, 162834361729, 158071244383, 0⟩, ⟨4, 226, 0, 3200755, 8400000, 1013840464620, 1013534533462, 0⟩]
private theorem pr12_7_1ok : Graded 12 7 1 :=
  ⟨5, pr12_7_1, pr12_7_1i, by decide +kernel⟩

private def pr13_7_1 : Nat → Ticket 13 7 1
  | 0 => entry 586 c450_136_64 c437_129_63
  | 1 => entry 4084 c450_136_64 c437_129_63
  | 2 => entry 5390 c450_136_64 c437_129_63
  | _ => entry 7114 c450_136_64 c437_129_63
private def pr13_7_1i : List AQInterval := [⟨0, 402, 7, 1689880, 1942256, 105752533259, 83622820209, 0⟩, ⟨0, 411, 7, 1942257, 2163925, 23347402152, 12927070436, 0⟩, ⟨1, 411, 7, 2163926, 2392995, 0, 0, 0⟩, ⟨1, 407, 6, 2392996, 2784374, 70649815731, 60378226416, 0⟩, ⟨2, 403, 5, 2784375, 3385419, 399739172544, 387917595664, 0⟩, ⟨3, 345, 1, 3385420, 8400000, 1934163159417, 1931826281748, 0⟩]
private theorem pr13_7_1ok : Graded 13 7 1 :=
  ⟨4, pr13_7_1, pr13_7_1i, by decide +kernel⟩

private def pr14_7_1 : Nat → Ticket 14 7 1
  | 0 => entry 586 c450_136_64 c436_129_63
  | 1 => entry 4084 c450_136_64 c436_129_63
  | 2 => entry 7114 c450_136_64 c436_129_63
  | _ => entry 5390 c450_136_64 c436_129_63
private def pr14_7_1i : List AQInterval := [⟨0, 407, 7, 1820951, 2071728, 19494020487, 8860866152, 0⟩, ⟨0, 417, 7, 2071729, 2277469, 27883047277, 17113647574, 0⟩, ⟨1, 402, 6, 2277470, 2569530, 207451820551, 194644261016, 0⟩, ⟨1, 414, 6, 2569531, 3002853, 0, 0, 0⟩, ⟨2, 409, 5, 3002854, 3884071, 199701332699, 190606861829, 0⟩, ⟨3, 331, 0, 3884072, 8400000, 0, 0, 0⟩]
private theorem pr14_7_1ok : Graded 14 7 1 :=
  ⟨4, pr14_7_1, pr14_7_1i, by decide +kernel⟩

private def pr15_7_1 : Nat → Ticket 15 7 1
  | 0 => entry 586 c450_136_64 c435_129_63
  | 1 => entry 4024 c442_136_64 c427_129_63
  | 2 => entry 5211 c430_136_64 c415_129_63
  | 3 => entry 6743 c420_136_64 c405_129_63
  | _ => entry 6235 c378_136_64 c363_129_63
private def pr15_7_1i : List AQInterval := [⟨0, 412, 7, 1952022, 2184199, 0, 0, 0⟩, ⟨0, 420, 7, 2184200, 2329004, 0, 0, 0⟩, ⟨1, 398, 6, 2329005, 2607232, 172636636231, 158825179547, 0⟩, ⟨2, 398, 6, 2607233, 3034144, 0, 0, 0⟩, ⟨3, 388, 5, 3034145, 3885064, 32559944853, 26136322384, 0⟩, ⟨4, 278, 0, 3885065, 8400000, 0, 0, 0⟩]
private theorem pr15_7_1ok : Graded 15 7 1 :=
  ⟨5, pr15_7_1, pr15_7_1i, by decide +kernel⟩

private def pr16_7_1 : Nat → Ticket 16 7 1
  | 0 => entry 594 c450_144_69 c434_137_68
  | 1 => entry 4020 c433_144_69 c417_137_68
  | 2 => entry 5463 c450_144_69 c434_137_68
  | 3 => entry 7147 c445_144_69 c429_137_68
  | _ => entry 6607 c400_144_69 c384_137_68
private def pr16_7_1i : List AQInterval := [⟨0, 417, 7, 2083093, 2303448, 35384730634, 21019819724, 0⟩, ⟨0, 425, 7, 2303449, 2469207, 21884856526, 7363683773, 0⟩, ⟨1, 396, 6, 2469208, 2742942, 183778566353, 172286184397, 0⟩, ⟨2, 417, 6, 2742943, 3212228, 0, 0, 0⟩, ⟨3, 411, 5, 3212229, 4119118, 126151211156, 117708624651, 0⟩, ⟨4, 294, 0, 4119119, 8400000, 0, 0, 0⟩]
private theorem pr16_7_1ok : Graded 16 7 1 :=
  ⟨5, pr16_7_1, pr16_7_1i, by decide +kernel⟩

private def pr17_7_1 : Nat → Ticket 17 7 1
  | 0 => entry 549 c417_132_66 c400_125_65
  | 1 => entry 4035 c447_132_66 c430_125_65
  | 2 => entry 4862 c397_132_66 c380_125_65
  | _ => entry 6052 c367_132_66 c350_125_65
private def pr17_7_1i : List AQInterval := [⟨0, 383, 6, 2214164, 2352295, 136420214364, 124583429768, 0⟩, ⟨1, 401, 6, 2352296, 2531317, 69577399714, 58459822629, 0⟩, ⟨1, 408, 6, 2531318, 2785031, 0, 0, 0⟩, ⟨2, 364, 5, 2785032, 3268414, 92538780165, 85479728414, 0⟩, ⟨3, 338, 4, 3268415, 4266767, 172463270258, 167454408569, 0⟩, ⟨3, 270, 0, 4266768, 8400000, 0, 0, 0⟩]
private theorem pr17_7_1ok : Graded 17 7 1 :=
  ⟨4, pr17_7_1, pr17_7_1i, by decide +kernel⟩

private def pr18_7_1 : Nat → Ticket 18 7 1
  | 0 => entry 544 c416_128_63 c398_121_62
  | 1 => entry 2964 c434_128_63 c416_121_62
  | 2 => entry 3523 c378_128_63 c360_121_62
  | 3 => entry 4895 c404_128_63 c386_121_62
  | 4 => entry 6138 c378_128_63 c360_121_62
  | _ => entry 5872 c356_128_63 c338_121_62
private def pr18_7_1i : List AQInterval := [⟨0, 389, 6, 2345235, 2566566, 0, 0, 0⟩, ⟨1, 401, 6, 2566567, 2714603, 0, 0, 0⟩, ⟨2, 349, 5, 2714604, 3003700, 95422717677, 88221438913, 0⟩, ⟨3, 376, 5, 3003701, 3539198, 0, 0, 0⟩, ⟨4, 353, 4, 3539199, 4641734, 68798676698, 64325508618, 0⟩, ⟨5, 262, 0, 4641735, 8400000, 0, 0, 0⟩]
private theorem pr18_7_1ok : Graded 18 7 1 :=
  ⟨6, pr18_7_1, pr18_7_1i, by decide +kernel⟩

private def pr19_7_1 : Nat → Ticket 19 7 1
  | 0 => entry 562 c434_128_63 c415_121_62
  | 1 => entry 3049 c450_128_63 c431_121_62
  | 2 => entry 3573 c385_128_63 c366_121_62
  | 3 => entry 4815 c396_128_63 c377_121_62
  | 4 => entry 6138 c378_128_63 c359_121_62
  | _ => entry 5872 c356_128_63 c337_121_62
private def pr19_7_1i : List AQInterval := [⟨0, 407, 6, 2476306, 2687445, 0, 0, 0⟩, ⟨1, 416, 6, 2687446, 2787526, 0, 0, 0⟩, ⟨2, 356, 5, 2787527, 3078384, 82584612954, 76117083096, 0⟩, ⟨3, 372, 5, 3078385, 3570652, 0, 0, 0⟩, ⟨4, 353, 4, 3570653, 4627857, 54262980471, 49783410318, 0⟩, ⟨5, 262, 0, 4627858, 8400000, 0, 0, 0⟩]
private theorem pr19_7_1ok : Graded 19 7 1 :=
  ⟨6, pr19_7_1, pr19_7_1i, by decide +kernel⟩

private def pr20_7_1 : Nat → Ticket 20 7 1
  | 0 => entry 545 c409_136_64 c389_129_63
  | 1 => entry 3049 c442_136_64 c422_129_63
  | 2 => entry 4724 c378_136_64 c358_129_63
  | _ => entry 6235 c378_136_64 c358_129_63
private def pr20_7_1i : List AQInterval := [⟨0, 393, 6, 2607377, 2841124, 27874156758, 19165906400, 0⟩, ⟨1, 416, 6, 2841125, 3036951, 0, 0, 0⟩, ⟨2, 357, 5, 3036952, 3487671, 4667833655, 0, 0⟩, ⟨3, 350, 4, 3487672, 4449647, 225460762926, 219403948674, 0⟩, ⟨3, 300, 1, 4449648, 8400000, 1408408098878, 1406436764187, 0⟩]
private theorem pr20_7_1ok : Graded 20 7 1 :=
  ⟨4, pr20_7_1, pr20_7_1i, by decide +kernel⟩

private def pr21_7_1 : Nat → Ticket 21 7 1
  | 0 => entry 574 c439_135_66 c418_128_65
  | 1 => entry 3557 c375_135_66 c354_128_65
  | 2 => entry 5075 c417_135_66 c396_128_65
  | _ => entry 6197 c375_135_66 c354_128_65
private def pr21_7_1i : List AQInterval := [⟨0, 419, 6, 2738448, 2951268, 0, 0, 0⟩, ⟨1, 353, 5, 2951269, 3182429, 121349466898, 112488943120, 0⟩, ⟨2, 389, 5, 3182430, 3658344, 32337438473, 25991677730, 0⟩, ⟨3, 352, 4, 3658345, 4687995, 57182947876, 52882315330, 0⟩, ⟨3, 273, 0, 4687996, 8400000, 1789379455782, 1788757583292, 0⟩]
private theorem pr21_7_1ok : Graded 21 7 1 :=
  ⟨4, pr21_7_1, pr21_7_1i, by decide +kernel⟩

private def pr22_7_1 : Nat → Ticket 22 7 1
  | 0 => entry 578 c442_136_64 c420_129_63
  | 1 => entry 3666 c390_136_64 c368_129_63
  | 2 => entry 4839 c390_136_64 c368_129_63
  | 3 => entry 6387 c390_136_64 c368_129_63
  | _ => entry 6235 c378_136_64 c356_129_63
private def pr22_7_1i : List AQInterval := [⟨0, 426, 6, 2869519, 3093925, 17684247926, 8816976033, 0⟩, ⟨1, 368, 5, 3093926, 3390532, 109061868387, 100466124935, 0⟩, ⟨2, 376, 5, 3390533, 3873040, 0, 0, 0⟩, ⟨3, 368, 4, 3873041, 4970233, 79138887749, 74076665353, 0⟩, ⟨4, 278, 0, 4970234, 8400000, 1622548707308, 1621923643671, 0⟩]
private theorem pr22_7_1ok : Graded 22 7 1 :=
  ⟨5, pr22_7_1, pr22_7_1i, by decide +kernel⟩

private def pr23_7_1 : Nat → Ticket 23 7 1
  | 0 => entry 499 c367_132_66 c344_125_65
  | 1 => entry 5047 c417_132_66 c394_125_65
  | 2 => entry 6198 c379_132_66 c356_125_65
  | _ => entry 7988 c367_132_66 c344_125_65
private def pr23_7_1i : List AQInterval := [⟨0, 357, 5, 3000590, 3186550, 110207863931, 97121899470, 0⟩, ⟨0, 363, 5, 3186551, 3465529, 18365492683, 12501814778, 0⟩, ⟨1, 397, 5, 3465530, 3899507, 0, 0, 0⟩, ⟨2, 360, 4, 3899508, 4893369, 0, 0, 0⟩, ⟨3, 294, 1, 4893370, 8400000, 1193299029281, 1191643656673, 0⟩]
private theorem pr23_7_1ok : Graded 23 7 1 :=
  ⟨4, pr23_7_1, pr23_7_1i, by decide +kernel⟩

private def pr24_7_1 : Nat → Ticket 24 7 1
  | 0 => entry 514 c378_136_64 c354_129_63
  | 1 => entry 4724 c378_136_64 c354_129_63
  | 2 => entry 6235 c378_136_64 c354_129_63
  | _ => entry 8230 c378_136_64 c354_129_63
private def pr24_7_1i : List AQInterval := [⟨0, 368, 5, 3131661, 3350822, 148039738300, 138257130925, 0⟩, ⟨0, 376, 5, 3350823, 3687984, 46629357849, 33611631621, 0⟩, ⟨1, 355, 4, 3687985, 4386138, 214369121166, 206915961511, 0⟩, ⟨2, 346, 3, 4386139, 5823733, 484054142835, 477142385871, 0⟩, ⟨3, 278, 0, 5823734, 8400000, 0, 0, 0⟩]
private theorem pr24_7_1ok : Graded 24 7 1 :=
  ⟨4, pr24_7_1, pr24_7_1i, by decide +kernel⟩

private def pr25_7_1 : Nat → Ticket 25 7 1
  | 0 => entry 530 c394_136_64 c369_129_63
  | 1 => entry 4423 c439_144_69 c414_137_68
  | 2 => entry 6034 c394_136_64 c369_129_63
  | _ => entry 9051 c394_136_64 c369_129_63
private def pr25_7_1i : List AQInterval := [⟨0, 385, 5, 3262732, 3564062, 144720282430, 135662883498, 0⟩, ⟨1, 417, 5, 3564063, 4010720, 121626246191, 109418918698, 0⟩, ⟨2, 374, 4, 4010721, 4998253, 93787443603, 88277492480, 0⟩, ⟨3, 340, 2, 4998254, 8400000, 937374047916, 932495904813, 0⟩]
private theorem pr25_7_1ok : Graded 25 7 1 :=
  ⟨4, pr25_7_1, pr25_7_1i, by decide +kernel⟩

private def pr26_7_1 : Nat → Ticket 26 7 1
  | 0 => entry 526 c390_136_64 c364_129_63
  | 1 => entry 3579 c378_136_64 c352_129_63
  | 2 => entry 4934 c401_136_64 c375_129_63
  | _ => entry 8230 c378_136_64 c352_129_63
private def pr26_7_1i : List AQInterval := [⟨0, 386, 5, 3393803, 3755613, 12733847233, 6427497216, 0⟩, ⟨1, 357, 4, 3755614, 4246360, 252880237648, 244247997211, 0⟩, ⟨2, 386, 4, 4246361, 5178334, 50970703726, 46073589282, 0⟩, ⟨3, 331, 2, 5178335, 8400000, 679114003630, 676657442739, 0⟩]
private theorem pr26_7_1ok : Graded 26 7 1 :=
  ⟨4, pr26_7_1, pr26_7_1i, by decide +kernel⟩

private def pr27_7_1 : Nat → Ticket 27 7 1
  | 0 => entry 537 c401_136_64 c374_129_63
  | 1 => entry 3579 c378_136_64 c351_129_63
  | 2 => entry 6235 c378_136_64 c351_129_63
  | _ => entry 8230 c378_136_64 c351_129_63
private def pr27_7_1i : List AQInterval := [⟨0, 398, 5, 3524874, 3894083, 8482384358, 1961344818, 0⟩, ⟨1, 360, 4, 3894084, 4455178, 126308228421, 121214562556, 0⟩, ⟨2, 372, 4, 4455179, 5435798, 0, 0, 0⟩, ⟨3, 303, 1, 5435799, 8400000, 1273707779905, 1271741549644, 0⟩]
private theorem pr27_7_1ok : Graded 27 7 1 :=
  ⟨4, pr27_7_1, pr27_7_1i, by decide +kernel⟩

private def pr28_7_1 : Nat → Ticket 28 7 1
  | 0 => entry 484 c356_128_63 c328_121_62
  | 1 => entry 4449 c356_128_63 c328_121_62
  | _ => entry 7751 c356_128_63 c328_121_62
private def pr28_7_1i : List AQInterval := [⟨0, 344, 4, 3655945, 3907448, 168479178804, 160206039794, 0⟩, ⟨0, 353, 4, 3907449, 4388433, 76108960955, 71043066471, 0⟩, ⟨1, 330, 3, 4388434, 5342351, 316219002538, 310462446277, 0⟩, ⟨2, 317, 2, 5342352, 8400000, 474732937482, 472336692553, 0⟩]
private theorem pr28_7_1ok : Graded 28 7 1 :=
  ⟨3, pr28_7_1, pr28_7_1i, by decide +kernel⟩

private def pr29_7_1 : Nat → Ticket 29 7 1
  | 0 => entry 556 c420_136_64 c391_129_63
  | 1 => entry 3579 c378_136_64 c349_129_63
  | 2 => entry 4724 c378_136_64 c349_129_63
  | _ => entry 8230 c378_136_64 c349_129_63
private def pr29_7_1i : List AQInterval := [⟨0, 419, 5, 3787016, 4120931, 1891111200, 0, 0⟩, ⟨1, 365, 4, 4120932, 4713974, 2833776856, 0, 0⟩, ⟨2, 352, 3, 4713975, 5811862, 438819898975, 424513954957, 0⟩, ⟨3, 307, 1, 5811863, 8400000, 1215412839249, 1213713630570, 0⟩]
private theorem pr29_7_1ok : Graded 29 7 1 :=
  ⟨4, pr29_7_1, pr29_7_1i, by decide +kernel⟩

private def pr30_7_1 : Nat → Ticket 30 7 1
  | 0 => entry 556 c420_136_64 c390_129_63
  | 1 => entry 3579 c378_136_64 c348_129_63
  | 2 => entry 4724 c378_136_64 c348_129_63
  | _ => entry 8230 c378_136_64 c348_129_63
private def pr30_7_1i : List AQInterval := [⟨0, 423, 5, 3918087, 4233363, 0, 0, 0⟩, ⟨1, 368, 4, 4233364, 4849219, 0, 0, 0⟩, ⟨2, 355, 3, 4849220, 6085080, 352213057632, 345530253603, 0⟩, ⟨3, 273, 0, 6085081, 8400000, 1693752442689, 1693192039926, 0⟩]
private theorem pr30_7_1ok : Graded 30 7 1 :=
  ⟨4, pr30_7_1, pr30_7_1i, by decide +kernel⟩

private def pr31_7_1 : Nat → Ticket 31 7 1
  | 0 => entry 484 c356_128_63 c325_121_62
  | 1 => entry 4449 c356_128_63 c325_121_62
  | _ => entry 7751 c356_128_63 c325_121_62
private def pr31_7_1i : List AQInterval := [⟨0, 357, 4, 4049158, 4592645, 0, 0, 0⟩, ⟨1, 334, 3, 4592646, 5602918, 254340815021, 248263520470, 0⟩, ⟨2, 319, 2, 5602919, 8400000, 455570378291, 452714422533, 0⟩]
private theorem pr31_7_1ok : Graded 31 7 1 :=
  ⟨3, pr31_7_1, pr31_7_1i, by decide +kernel⟩

private def pr32_7_1 : Nat → Ticket 32 7 1
  | 0 => entry 499 c367_132_66 c335_125_65
  | 1 => entry 4585 c367_132_66 c335_125_65
  | _ => entry 6052 c367_132_66 c335_125_65
private def pr32_7_1i : List AQInterval := [⟨0, 368, 4, 4180229, 4764198, 0, 0, 0⟩, ⟨1, 345, 3, 4764199, 5856652, 277383680440, 270808237814, 0⟩, ⟨2, 332, 2, 5856653, 8400000, 541358394158, 537963354380, 0⟩]
private theorem pr32_7_1ok : Graded 32 7 1 :=
  ⟨3, pr32_7_1, pr32_7_1i, by decide +kernel⟩

private def pr33_7_1 : Nat → Ticket 33 7 1
  | 0 => entry 514 c378_136_64 c345_129_63
  | 1 => entry 4724 c378_136_64 c345_129_63
  | _ => entry 6235 c378_136_64 c345_129_63
private def pr33_7_1i : List AQInterval := [⟨0, 379, 4, 4311300, 4927662, 51434298852, 45927746511, 0⟩, ⟨1, 355, 3, 4927663, 6034859, 333302964313, 325721739991, 0⟩, ⟨2, 342, 2, 6034860, 8400000, 617055552534, 613343880843, 0⟩]
private theorem pr33_7_1ok : Graded 33 7 1 :=
  ⟨3, pr33_7_1, pr33_7_1i, by decide +kernel⟩

private def pr34_7_1 : Nat → Ticket 34 7 1
  | 0 => entry 514 c378_136_64 c344_129_63
  | _ => entry 4724 c378_136_64 c344_129_63
private def pr34_7_1i : List AQInterval := [⟨0, 382, 4, 4442371, 5074024, 0, 0, 0⟩, ⟨1, 358, 3, 5074025, 6293192, 248429085913, 243481160277, 0⟩, ⟨1, 348, 2, 6293193, 8400000, 655265528128, 649483226047, 0⟩]
private theorem pr34_7_1ok : Graded 34 7 1 :=
  ⟨2, pr34_7_1, pr34_7_1i, by decide +kernel⟩

private def pr35_7_1 : Nat → Ticket 35 7 1
  | 0 => entry 544 c400_144_69 c365_137_68
  | _ => entry 5006 c400_144_69 c365_137_68
private def pr35_7_1i : List AQInterval := [⟨0, 401, 4, 4573442, 5246111, 86098246906, 79784770708, 0⟩, ⟨1, 377, 3, 5246112, 6481863, 439063290987, 430622826716, 0⟩, ⟨1, 366, 2, 6481864, 8400000, 845924207366, 837274380345, 0⟩]
private theorem pr35_7_1ok : Graded 35 7 1 :=
  ⟨2, pr35_7_1, pr35_7_1i, by decide +kernel⟩

private def pr36_7_1 : Nat → Ticket 36 7 1
  | 0 => entry 533 c398_135_66 c362_128_65
  | _ => entry 4695 c375_135_66 c339_128_65
private def pr36_7_1i : List AQInterval := [⟨0, 402, 4, 4704513, 5275322, 0, 0, 0⟩, ⟨1, 359, 3, 5275323, 6548305, 89409068879, 85570825134, 0⟩, ⟨1, 349, 2, 6548306, 8400000, 524235859464, 520608208229, 0⟩]
private theorem pr36_7_1ok : Graded 36 7 1 :=
  ⟨2, pr36_7_1, pr36_7_1i, by decide +kernel⟩

private def pr37_7_1 : Nat → Ticket 37 7 1
  | 0 => entry 529 c397_132_66 c360_125_65
  | _ => entry 4585 c367_132_66 c330_125_65
private def pr37_7_1i : List AQInterval := [⟨0, 405, 4, 4835584, 5364088, 0, 0, 0⟩, ⟨1, 354, 3, 5364089, 6567098, 0, 0, 0⟩, ⟨1, 343, 2, 6567099, 8400000, 453020054246, 449317872170, 0⟩]
private theorem pr37_7_1ok : Graded 37 7 1 :=
  ⟨2, pr37_7_1, pr37_7_1i, by decide +kernel⟩

private def pr38_7_1 : Nat → Ticket 38 7 1
  | 0 => entry 541 c406_135_66 c368_128_65
  | _ => entry 4695 c375_135_66 c337_128_65
private def pr38_7_1i : List AQInterval := [⟨0, 414, 4, 4966655, 5511867, 0, 0, 0⟩, ⟨1, 363, 3, 5511868, 6818641, 0, 0, 0⟩, ⟨1, 352, 2, 6818642, 8400000, 424687531290, 421747586333, 0⟩]
private theorem pr38_7_1ok : Graded 38 7 1 :=
  ⟨2, pr38_7_1, pr38_7_1i, by decide +kernel⟩

private def pr39_7_1 : Nat → Ticket 39 7 1
  | 0 => entry 3181 c345_112_54 c306_105_53
  | 1 => entry 4198 c345_112_54 c306_105_53
  | _ => entry 5541 c345_112_54 c306_105_53
private def pr39_7_1i : List AQInterval := [⟨0, 333, 3, 5097726, 5608307, 30589619961, 27955242499, 0⟩, ⟨1, 343, 3, 5608308, 6415072, 0, 0, 0⟩, ⟨2, 321, 2, 6415073, 8400000, 252916848887, 249673016632, 0⟩]
private theorem pr39_7_1ok : Graded 39 7 1 :=
  ⟨3, pr39_7_1, pr39_7_1i, by decide +kernel⟩

private def pr40_7_1 : Nat → Ticket 40 7 1
  | 0 => entry 583 c439_144_69 c399_137_68
  | 1 => entry 6034 c394_136_64 c354_129_63
  | _ => entry 9702 c432_136_64 c392_129_63
private def pr40_7_1i : List AQInterval := [⟨0, 444, 4, 5228797, 5804734, 147460741110, 139833375766, 0⟩, ⟨1, 381, 3, 5804735, 7298279, 57517488131, 53763861777, 0⟩, ⟨2, 394, 2, 7298280, 8400000, 760690267299, 754071030533, 0⟩]
private theorem pr40_7_1ok : Graded 40 7 1 :=
  ⟨3, pr40_7_1, pr40_7_1i, by decide +kernel⟩

private def pr41_7_1 : Nat → Ticket 41 7 1
  | 0 => entry 2712 c378_136_64 c337_129_63
  | 1 => entry 4934 c401_136_64 c360_129_63
  | _ => entry 8230 c378_136_64 c337_129_63
private def pr41_7_1i : List AQInterval := [⟨0, 362, 3, 5359868, 6094416, 175572874120, 171542473076, 0⟩, ⟨1, 392, 3, 6094417, 7486460, 12048773148, 8432887277, 0⟩, ⟨2, 315, 1, 7486461, 8400000, 979174268796, 977387956486, 0⟩]
private theorem pr41_7_1ok : Graded 41 7 1 :=
  ⟨3, pr41_7_1, pr41_7_1i, by decide +kernel⟩

private def pr42_7_1 : Nat → Ticket 42 7 1
  | 0 => entry 484 c356_128_63 c314_121_62
  | _ => entry 4449 c356_128_63 c314_121_62
private def pr42_7_1i : List AQInterval := [⟨0, 359, 3, 5490939, 6497315, 36727998063, 33494418169, 0⟩, ⟨1, 331, 2, 6497316, 8400000, 406421999389, 399260789174, 0⟩]
private theorem pr42_7_1ok : Graded 42 7 1 :=
  ⟨2, pr42_7_1, pr42_7_1i, by decide +kernel⟩

private def pr43_7_1 : Nat → Ticket 43 7 1
  | 0 => entry 484 c356_128_63 c313_121_62
  | _ => entry 4449 c356_128_63 c313_121_62
private def pr43_7_1i : List AQInterval := [⟨0, 361, 3, 5622010, 6630907, 0, 0, 0⟩, ⟨1, 333, 2, 6630908, 8400000, 342051585626, 337385572300, 0⟩]
private theorem pr43_7_1ok : Graded 43 7 1 :=
  ⟨2, pr43_7_1, pr43_7_1i, by decide +kernel⟩

private def pr44_7_1 : Nat → Ticket 44 7 1
  | 0 => entry 514 c378_136_64 c334_129_63
  | _ => entry 6235 c378_136_64 c334_129_63
private def pr44_7_1i : List AQInterval := [⟨0, 379, 3, 5753081, 6787304, 139866346659, 135529475769, 0⟩, ⟨1, 348, 2, 6787305, 8400000, 516793481266, 506940848525, 0⟩]
private theorem pr44_7_1ok : Graded 44 7 1 :=
  ⟨2, pr44_7_1, pr44_7_1i, by decide +kernel⟩

private def pr45_7_1 : Nat → Ticket 45 7 1
  | _ => entry 2943 c311_112_54 c266_105_53
private def pr45_7_1i : List AQInterval := [⟨0, 288, 2, 5884152, 6900673, 187255531383, 184012430998, 0⟩, ⟨0, 305, 2, 6900674, 8400000, 0, 0, 0⟩]
private theorem pr45_7_1ok : Graded 45 7 1 :=
  ⟨1, pr45_7_1, pr45_7_1i, by decide +kernel⟩

private def pr46_7_1 : Nat → Ticket 46 7 1
  | 0 => entry 4023 c394_136_64 c348_129_63
  | _ => entry 6468 c432_136_64 c386_129_63
private def pr46_7_1i : List AQInterval := [⟨0, 384, 3, 6015223, 7006126, 36966575141, 33114792556, 0⟩, ⟨1, 430, 3, 7006127, 8400000, 0, 0, 0⟩]
private theorem pr46_7_1ok : Graded 46 7 1 :=
  ⟨2, pr46_7_1, pr46_7_1i, by decide +kernel⟩

private def pr47_7_1 : Nat → Ticket 47 7 1
  | 0 => entry 514 c378_136_64 c331_129_63
  | _ => entry 3579 c378_136_64 c331_129_63
private def pr47_7_1i : List AQInterval := [⟨0, 386, 3, 6146294, 7266955, 0, 0, 0⟩, ⟨1, 358, 2, 7266956, 8400000, 444986985110, 439925360750, 0⟩]
private theorem pr47_7_1ok : Graded 47 7 1 :=
  ⟨2, pr47_7_1, pr47_7_1i, by decide +kernel⟩

private def pr48_7_1 : Nat → Ticket 48 7 1
  | 0 => entry 514 c378_136_64 c330_129_63
  | _ => entry 3579 c378_136_64 c330_129_63
private def pr48_7_1i : List AQInterval := [⟨0, 388, 3, 6277365, 7370515, 0, 0, 0⟩, ⟨1, 360, 2, 7370516, 8400000, 439324220632, 433008727756, 0⟩]
private theorem pr48_7_1ok : Graded 48 7 1 :=
  ⟨2, pr48_7_1, pr48_7_1i, by decide +kernel⟩

private def pr49_7_1 : Nat → Ticket 49 7 1
  | 0 => entry 530 c394_136_64 c345_129_63
  | _ => entry 4312 c432_136_64 c383_129_63
private def pr49_7_1i : List AQInterval := [⟨0, 401, 3, 6408436, 7441829, 18839560027, 14813013562, 0⟩, ⟨1, 441, 3, 7441830, 8400000, 0, 0, 0⟩]
private theorem pr49_7_1ok : Graded 49 7 1 :=
  ⟨2, pr49_7_1, pr49_7_1i, by decide +kernel⟩

private def pr50_7_1 : Nat → Ticket 50 7 1
  | 0 => entry 530 c394_136_64 c344_129_63
  | _ => entry 4312 c432_136_64 c382_129_63
private def pr50_7_1i : List AQInterval := [⟨0, 403, 3, 6539507, 7556549, 0, 0, 0⟩, ⟨1, 443, 3, 7556550, 8400000, 0, 0, 0⟩]
private theorem pr50_7_1ok : Graded 50 7 1 :=
  ⟨2, pr50_7_1, pr50_7_1i, by decide +kernel⟩

private def pr51_7_1 : Nat → Ticket 51 7 1
  | 0 => entry 551 c415_136_64 c364_129_63
  | _ => entry 3006 c450_144_69 c399_137_68
private def pr51_7_1i : List AQInterval := [⟨0, 421, 3, 6670578, 7502469, 207443351064, 201103722013, 0⟩, ⟨1, 456, 3, 7502470, 8400000, 59173227521, 53784199483, 0⟩]
private theorem pr51_7_1ok : Graded 51 7 1 :=
  ⟨2, pr51_7_1, pr51_7_1i, by decide +kernel⟩

private def pr52_7_1 : Nat → Ticket 52 7 1
  | 0 => entry 530 c394_136_64 c342_129_63
  | _ => entry 4312 c432_136_64 c380_129_63
private def pr52_7_1i : List AQInterval := [⟨0, 408, 3, 6801649, 7812195, 0, 0, 0⟩, ⟨1, 447, 3, 7812196, 8400000, 0, 0, 0⟩]
private theorem pr52_7_1ok : Graded 52 7 1 :=
  ⟨2, pr52_7_1, pr52_7_1i, by decide +kernel⟩

private def pr53_7_1 : Nat → Ticket 53 7 1
  | _ => entry 423 c311_112_54 c258_105_53
private def pr53_7_1i : List AQInterval := [⟨0, 309, 2, 6932720, 8400000, 4272122924, 2976561036, 0⟩]
private theorem pr53_7_1ok : Graded 53 7 1 :=
  ⟨1, pr53_7_1, pr53_7_1i, by decide +kernel⟩

private def pr54_7_1 : Nat → Ticket 54 7 1
  | _ => entry 423 c311_112_54 c257_105_53
private def pr54_7_1i : List AQInterval := [⟨0, 309, 2, 7063791, 8400000, 0, 0, 0⟩]
private theorem pr54_7_1ok : Graded 54 7 1 :=
  ⟨1, pr54_7_1, pr54_7_1i, by decide +kernel⟩

private def pr55_7_1 : Nat → Ticket 55 7 1
  | _ => entry 971 c311_112_54 c256_105_53
private def pr55_7_1i : List AQInterval := [⟨0, 307, 2, 7194862, 8400000, 0, 0, 0⟩]
private theorem pr55_7_1ok : Graded 55 7 1 :=
  ⟨1, pr55_7_1, pr55_7_1i, by decide +kernel⟩

private def pr56_7_1 : Nat → Ticket 56 7 1
  | _ => entry 2855 c345_112_54 c289_105_53
private def pr56_7_1i : List AQInterval := [⟨0, 329, 2, 7325933, 8400000, 107119648336, 105214749140, 0⟩]
private theorem pr56_7_1ok : Graded 56 7 1 :=
  ⟨1, pr56_7_1, pr56_7_1i, by decide +kernel⟩

private def pr57_7_1 : Nat → Ticket 57 7 1
  | _ => entry 1384 c345_112_54 c288_105_53
private def pr57_7_1i : List AQInterval := [⟨0, 334, 2, 7457004, 8400000, 120256835926, 117945835938, 0⟩]
private theorem pr57_7_1ok : Graded 57 7 1 :=
  ⟨1, pr57_7_1, pr57_7_1i, by decide +kernel⟩

private def pr58_7_1 : Nat → Ticket 58 7 1
  | _ => entry 7114 c450_136_64 c392_129_63
private def pr58_7_1i : List AQInterval := [⟨0, 445, 3, 7588075, 8400000, 37709520061, 32800228516, 0⟩]
private theorem pr58_7_1ok : Graded 58 7 1 :=
  ⟨1, pr58_7_1, pr58_7_1i, by decide +kernel⟩

private def pr59_7_1 : Nat → Ticket 59 7 1
  | _ => entry 5390 c450_136_64 c391_129_63
private def pr59_7_1i : List AQInterval := [⟨0, 450, 3, 7719146, 8400000, 22331864198, 18105373229, 0⟩]
private theorem pr59_7_1ok : Graded 59 7 1 :=
  ⟨1, pr59_7_1, pr59_7_1i, by decide +kernel⟩

private def pr60_7_1 : Nat → Ticket 60 7 1
  | _ => entry 1278 c432_136_64 c372_129_63
private def pr60_7_1i : List AQInterval := [⟨0, 447, 3, 7850217, 8400000, 0, 0, 0⟩]
private theorem pr60_7_1ok : Graded 60 7 1 :=
  ⟨1, pr60_7_1, pr60_7_1i, by decide +kernel⟩

theorem group_7_1 (d : Nat) (h1 : 6 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 7 1) : Graded d 7 1 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact pr6_7_1ok
  | 7 => exact pr7_7_1ok
  | 8 => exact pr8_7_1ok
  | 9 => exact pr9_7_1ok
  | 10 => exact pr10_7_1ok
  | 11 => exact pr11_7_1ok
  | 12 => exact pr12_7_1ok
  | 13 => exact pr13_7_1ok
  | 14 => exact pr14_7_1ok
  | 15 => exact pr15_7_1ok
  | 16 => exact pr16_7_1ok
  | 17 => exact pr17_7_1ok
  | 18 => exact pr18_7_1ok
  | 19 => exact pr19_7_1ok
  | 20 => exact pr20_7_1ok
  | 21 => exact pr21_7_1ok
  | 22 => exact pr22_7_1ok
  | 23 => exact pr23_7_1ok
  | 24 => exact pr24_7_1ok
  | 25 => exact pr25_7_1ok
  | 26 => exact pr26_7_1ok
  | 27 => exact pr27_7_1ok
  | 28 => exact pr28_7_1ok
  | 29 => exact pr29_7_1ok
  | 30 => exact pr30_7_1ok
  | 31 => exact pr31_7_1ok
  | 32 => exact pr32_7_1ok
  | 33 => exact pr33_7_1ok
  | 34 => exact pr34_7_1ok
  | 35 => exact pr35_7_1ok
  | 36 => exact pr36_7_1ok
  | 37 => exact pr37_7_1ok
  | 38 => exact pr38_7_1ok
  | 39 => exact pr39_7_1ok
  | 40 => exact pr40_7_1ok
  | 41 => exact pr41_7_1ok
  | 42 => exact pr42_7_1ok
  | 43 => exact pr43_7_1ok
  | 44 => exact pr44_7_1ok
  | 45 => exact pr45_7_1ok
  | 46 => exact pr46_7_1ok
  | 47 => exact pr47_7_1ok
  | 48 => exact pr48_7_1ok
  | 49 => exact pr49_7_1ok
  | 50 => exact pr50_7_1ok
  | 51 => exact pr51_7_1ok
  | 52 => exact pr52_7_1ok
  | 53 => exact pr53_7_1ok
  | 54 => exact pr54_7_1ok
  | 55 => exact pr55_7_1ok
  | 56 => exact pr56_7_1ok
  | 57 => exact pr57_7_1ok
  | 58 => exact pr58_7_1ok
  | 59 => exact pr59_7_1ok
  | 60 => exact pr60_7_1ok
  | _ + 61 => omega

end
end Koala7049
