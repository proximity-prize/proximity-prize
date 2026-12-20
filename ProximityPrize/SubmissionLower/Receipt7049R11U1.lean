import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr10_11_1 : Nat → Ticket 10 11 1
  | 0 => entry 543 c431_112_54 c421_101_53
  | 1 => entry 4994 c431_112_54 c421_101_53
  | 2 => entry 7619 c364_112_54 c354_101_53
  | _ => entry 8931 c311_112_54 c301_101_53
private def pr10_11_1i : List AQInterval := [⟨0, 350, 4, 1282627, 1917273, 10336103718, 7673475804, 0⟩, ⟨1, 354, 4, 1917274, 2493340, 0, 0, 0⟩, ⟨2, 303, 3, 2493341, 3924992, 89990816671, 87172749864, 0⟩, ⟨3, 228, 0, 3924993, 8400000, 0, 0, 0⟩]
private theorem pr10_11_1ok : Graded 10 11 1 :=
  ⟨4, pr10_11_1, pr10_11_1i, by decide +kernel⟩

private def pr11_11_1 : Nat → Ticket 11 11 1
  | 0 => entry 543 c431_112_54 c420_101_53
  | 1 => entry 4994 c431_112_54 c420_101_53
  | 2 => entry 7076 c330_112_54 c319_101_53
  | _ => entry 6766 c311_112_54 c300_101_53
private def pr11_11_1i : List AQInterval := [⟨0, 353, 4, 1413698, 2033571, 0, 0, 0⟩, ⟨1, 357, 4, 2033572, 2578110, 0, 0, 0⟩, ⟨2, 280, 3, 2578111, 3837123, 48722120229, 46536471806, 0⟩, ⟨3, 228, 0, 3837124, 8400000, 109675071155, 109665731906, 0⟩]
private theorem pr11_11_1ok : Graded 11 11 1 :=
  ⟨4, pr11_11_1, pr11_11_1i, by decide +kernel⟩

private def pr12_11_1 : Nat → Ticket 12 11 1
  | 0 => entry 543 c431_112_54 c419_101_53
  | 1 => entry 4994 c431_112_54 c419_101_53
  | 2 => entry 5967 c380_112_54 c368_101_53
  | _ => entry 8931 c311_112_54 c299_101_53
private def pr12_11_1i : List AQInterval := [⟨0, 356, 4, 1544769, 2142889, 0, 0, 0⟩, ⟨1, 359, 4, 2142890, 2621854, 0, 0, 0⟩, ⟨2, 319, 3, 2621855, 3814728, 139164646042, 135060611917, 0⟩, ⟨3, 226, 0, 3814729, 8400000, 916919556875, 916634357245, 0⟩]
private theorem pr12_11_1ok : Graded 12 11 1 :=
  ⟨4, pr12_11_1, pr12_11_1i, by decide +kernel⟩

private def pr13_11_1 : Nat → Ticket 13 11 1
  | 0 => entry 543 c431_112_54 c418_101_53
  | 1 => entry 3784 c431_112_54 c418_101_53
  | 2 => entry 6197 c398_112_54 c385_101_53
  | _ => entry 8931 c311_112_54 c298_101_53
private def pr13_11_1i : List AQInterval := [⟨0, 359, 4, 1675840, 2244490, 0, 0, 0⟩, ⟨1, 363, 4, 2244491, 2623687, 0, 0, 0⟩, ⟨2, 331, 3, 2623688, 3714643, 188548737664, 183906621466, 0⟩, ⟨3, 243, 1, 3714644, 8400000, 574753927458, 573903477376, 0⟩]
private theorem pr13_11_1ok : Graded 13 11 1 :=
  ⟨4, pr13_11_1, pr13_11_1i, by decide +kernel⟩

private def pr14_11_1 : Nat → Ticket 14 11 1
  | 0 => entry 586 c450_136_64 c436_125_63
  | 1 => entry 5311 c442_136_64 c428_125_63
  | 2 => entry 7114 c450_136_64 c436_125_63
  | _ => entry 8230 c378_136_64 c364_125_63
private def pr14_11_1i : List AQInterval := [⟨0, 386, 5, 1806911, 2209561, 0, 0, 0⟩, ⟨0, 397, 5, 2209562, 2448944, 0, 0, 0⟩, ⟨1, 374, 4, 2448945, 3113681, 180960873730, 173136643515, 0⟩, ⟨2, 395, 4, 3113682, 4165307, 0, 0, 0⟩, ⟨3, 275, 0, 4165308, 8400000, 1758310197184, 1757698379522, 0⟩]
private theorem pr14_11_1ok : Graded 14 11 1 :=
  ⟨4, pr14_11_1, pr14_11_1i, by decide +kernel⟩

private def pr15_11_1 : Nat → Ticket 15 11 1
  | 0 => entry 578 c450_128_63 c435_117_62
  | 1 => entry 4024 c450_128_63 c435_117_62
  | 2 => entry 7010 c450_128_63 c435_117_62
  | 3 => entry 8528 c404_128_63 c389_117_62
  | _ => entry 13504 c356_128_63 c341_117_62
private def pr15_11_1i : List AQInterval := [⟨0, 379, 4, 1937982, 2485871, 181260069639, 172991413932, 0⟩, ⟨1, 382, 4, 2485872, 3080114, 0, 0, 0⟩, ⟨2, 394, 4, 3080115, 3928274, 0, 0, 0⟩, ⟨3, 335, 2, 3928275, 7075109, 661129970762, 658405380879, 0⟩, ⟨4, 262, 0, 7075110, 8400000, 0, 0, 0⟩]
private theorem pr15_11_1ok : Graded 15 11 1 :=
  ⟨5, pr15_11_1, pr15_11_1i, by decide +kernel⟩

private def pr16_11_1 : Nat → Ticket 16 11 1
  | 0 => entry 578 c450_128_63 c434_117_62
  | 1 => entry 5163 c434_128_63 c418_117_62
  | 2 => entry 6138 c378_128_63 c362_117_62
  | _ => entry 7751 c356_128_63 c340_117_62
private def pr16_11_1i : List AQInterval := [⟨0, 382, 4, 2069053, 2632549, 131468615542, 124196309743, 0⟩, ⟨1, 372, 4, 2632550, 3247978, 0, 0, 0⟩, ⟨2, 327, 3, 3247979, 4290896, 288726913632, 278897595968, 0⟩, ⟨3, 281, 1, 4290897, 8400000, 945623310693, 944234374178, 0⟩]
private theorem pr16_11_1ok : Graded 16 11 1 :=
  ⟨4, pr16_11_1, pr16_11_1i, by decide +kernel⟩

private def pr17_11_1 : Nat → Ticket 17 11 1
  | 0 => entry 578 c450_128_63 c433_117_62
  | 1 => entry 5163 c434_128_63 c417_117_62
  | 2 => entry 6225 c385_128_63 c368_117_62
  | _ => entry 7751 c356_128_63 c339_117_62
private def pr17_11_1i : List AQInterval := [⟨0, 385, 4, 2200124, 2771279, 87194984442, 80729915179, 0⟩, ⟨1, 375, 4, 2771280, 3353791, 0, 0, 0⟩, ⟨2, 334, 3, 3353792, 4480750, 255102149214, 247252729481, 0⟩, ⟨3, 283, 1, 4480751, 8400000, 924170112021, 922914385961, 0⟩]
private theorem pr17_11_1ok : Graded 17 11 1 :=
  ⟨4, pr17_11_1, pr17_11_1i, by decide +kernel⟩

private def pr18_11_1 : Nat → Ticket 18 11 1
  | 0 => entry 578 c450_128_63 c432_117_62
  | 1 => entry 5163 c434_128_63 c416_117_62
  | 2 => entry 6225 c385_128_63 c367_117_62
  | _ => entry 10231 c356_128_63 c338_117_62
private def pr18_11_1i : List AQInterval := [⟨0, 388, 4, 2331195, 2903921, 46951167638, 41155274508, 0⟩, ⟨1, 378, 4, 2903922, 3451776, 0, 0, 0⟩, ⟨2, 336, 3, 3451777, 4617732, 224699459185, 218625629719, 0⟩, ⟨3, 283, 1, 4617733, 8400000, 890149324855, 888916672706, 0⟩]
private theorem pr18_11_1ok : Graded 18 11 1 :=
  ⟨4, pr18_11_1, pr18_11_1i, by decide +kernel⟩

private def pr19_11_1 : Nat → Ticket 19 11 1
  | 0 => entry 578 c450_128_63 c431_117_62
  | 1 => entry 5163 c434_128_63 c415_117_62
  | 2 => entry 6355 c396_128_63 c377_117_62
  | _ => entry 10231 c356_128_63 c337_117_62
private def pr19_11_1i : List AQInterval := [⟨0, 391, 4, 2462266, 3032663, 36559718697, 31155087491, 0⟩, ⟨1, 381, 4, 3032664, 3542824, 0, 0, 0⟩, ⟨2, 345, 3, 3542825, 4728696, 215803232445, 210193211532, 0⟩, ⟨3, 283, 1, 4728697, 8400000, 895787882569, 894452043501, 0⟩]
private theorem pr19_11_1ok : Graded 19 11 1 :=
  ⟨4, pr19_11_1, pr19_11_1i, by decide +kernel⟩

private def pr20_11_1 : Nat → Ticket 20 11 1
  | 0 => entry 578 c442_136_64 c422_125_63
  | 1 => entry 4024 c442_136_64 c422_125_63
  | 2 => entry 5390 c450_136_64 c430_125_63
  | 3 => entry 6512 c401_136_64 c381_125_63
  | _ => entry 8230 c378_136_64 c358_125_63
private def pr20_11_1i : List AQInterval := [⟨0, 387, 4, 2593337, 2925519, 300277509015, 276652656126, 0⟩, ⟨1, 385, 4, 2925520, 3390091, 59438705350, 51351882530, 0⟩, ⟨2, 401, 4, 3390092, 4070651, 0, 0, 0⟩, ⟨3, 360, 3, 4070652, 5598279, 200467103102, 195657490010, 0⟩, ⟨4, 278, 0, 5598280, 8400000, 0, 0, 0⟩]
private theorem pr20_11_1ok : Graded 20 11 1 :=
  ⟨5, pr20_11_1, pr20_11_1i, by decide +kernel⟩

private def pr21_11_1 : Nat → Ticket 21 11 1
  | 0 => entry 586 c450_136_64 c429_125_63
  | 1 => entry 4084 c450_136_64 c429_125_63
  | 2 => entry 5390 c450_136_64 c429_125_63
  | 3 => entry 7114 c450_136_64 c429_125_63
  | _ => entry 9390 c450_136_64 c429_125_63
private def pr21_11_1i : List AQInterval := [⟨0, 396, 4, 2724408, 3174916, 202741686652, 193670936270, 0⟩, ⟨1, 397, 4, 3174917, 3707294, 0, 0, 0⟩, ⟨2, 409, 4, 3707295, 4368522, 0, 0, 0⟩, ⟨3, 400, 3, 4368523, 5985305, 300494003969, 293541273669, 0⟩, ⟨4, 331, 0, 5985306, 8400000, 0, 0, 0⟩]
private theorem pr21_11_1ok : Graded 21 11 1 :=
  ⟨5, pr21_11_1, pr21_11_1i, by decide +kernel⟩

private def pr22_11_1 : Nat → Ticket 22 11 1
  | 0 => entry 586 c450_136_64 c428_125_63
  | 1 => entry 4084 c450_136_64 c428_125_63
  | 2 => entry 5390 c450_136_64 c428_125_63
  | 3 => entry 7114 c450_136_64 c428_125_63
  | _ => entry 9390 c450_136_64 c428_125_63
private def pr22_11_1i : List AQInterval := [⟨0, 399, 4, 2855479, 3332754, 138308034507, 130551918003, 0⟩, ⟨1, 400, 4, 3332755, 3825577, 0, 0, 0⟩, ⟨2, 412, 4, 3825578, 4453265, 0, 0, 0⟩, ⟨3, 401, 3, 4453266, 6064492, 257963466499, 251502728183, 0⟩, ⟨4, 331, 0, 6064493, 8400000, 0, 0, 0⟩]
private theorem pr22_11_1ok : Graded 22 11 1 :=
  ⟨5, pr22_11_1, pr22_11_1i, by decide +kernel⟩

private def pr23_11_1 : Nat → Ticket 23 11 1
  | 0 => entry 586 c450_136_64 c427_125_63
  | 1 => entry 4084 c450_136_64 c427_125_63
  | 2 => entry 5390 c450_136_64 c427_125_63
  | 3 => entry 7114 c450_136_64 c427_125_63
  | _ => entry 9390 c450_136_64 c427_125_63
private def pr23_11_1i : List AQInterval := [⟨0, 402, 4, 2986550, 3478261, 82619829668, 75884579856, 0⟩, ⟨1, 404, 4, 3478262, 3979503, 0, 0, 0⟩, ⟨2, 415, 4, 3979504, 4531054, 0, 0, 0⟩, ⟨3, 403, 3, 4531055, 6137542, 270317842655, 263460885617, 0⟩, ⟨4, 331, 0, 6137543, 8400000, 0, 0, 0⟩]
private theorem pr23_11_1ok : Graded 23 11 1 :=
  ⟨5, pr23_11_1, pr23_11_1i, by decide +kernel⟩

private def pr24_11_1 : Nat → Ticket 24 11 1
  | 0 => entry 586 c450_136_64 c426_125_63
  | 1 => entry 4084 c450_136_64 c426_125_63
  | 2 => entry 6235 c378_136_64 c354_125_63
  | _ => entry 8230 c378_136_64 c354_125_63
private def pr24_11_1i : List AQInterval := [⟨0, 405, 4, 3117621, 3615983, 32931704796, 27014982893, 0⟩, ⟨1, 407, 4, 3615984, 4081027, 0, 0, 0⟩, ⟨2, 341, 3, 4081028, 5248160, 151857740023, 147076934481, 0⟩, ⟨3, 333, 2, 5248161, 8400000, 438415506008, 435634253428, 0⟩]
private theorem pr24_11_1ok : Graded 24 11 1 :=
  ⟨4, pr24_11_1, pr24_11_1i, by decide +kernel⟩

private def pr25_11_1 : Nat → Ticket 25 11 1
  | 0 => entry 586 c450_136_64 c425_125_63
  | 1 => entry 4084 c450_136_64 c425_125_63
  | 2 => entry 6235 c378_136_64 c353_125_63
  | _ => entry 8230 c378_136_64 c353_125_63
private def pr25_11_1i : List AQInterval := [⟨0, 408, 4, 3248692, 3746904, 7223873343, 0, 0⟩, ⟨1, 410, 4, 3746905, 4170901, 0, 0, 0⟩, ⟨2, 342, 3, 4170902, 5330122, 105676839670, 101576192281, 0⟩, ⟨3, 334, 2, 5330123, 8400000, 453295097598, 450231954274, 0⟩]
private theorem pr25_11_1ok : Graded 25 11 1 :=
  ⟨4, pr25_11_1, pr25_11_1i, by decide +kernel⟩

private def pr26_11_1 : Nat → Ticket 26 11 1
  | 0 => entry 466 c354_112_54 c328_101_53
  | 1 => entry 4695 c398_112_54 c372_101_53
  | 2 => entry 6766 c311_112_54 c285_101_53
  | _ => entry 8931 c311_112_54 c285_101_53
private def pr26_11_1i : List AQInterval := [⟨0, 321, 3, 3379763, 3823961, 62483009405, 58733448956, 0⟩, ⟨1, 351, 3, 3823962, 4511217, 0, 0, 0⟩, ⟨2, 273, 2, 4511218, 6221220, 191408881550, 186869628369, 0⟩, ⟨3, 228, 0, 6221221, 8400000, 713025123666, 712790619178, 0⟩]
private theorem pr26_11_1ok : Graded 26 11 1 :=
  ⟨4, pr26_11_1, pr26_11_1i, by decide +kernel⟩

private def pr27_11_1 : Nat → Ticket 27 11 1
  | 0 => entry 466 c354_112_54 c327_101_53
  | 1 => entry 4695 c398_112_54 c371_101_53
  | 2 => entry 6766 c311_112_54 c284_101_53
  | _ => entry 8931 c311_112_54 c284_101_53
private def pr27_11_1i : List AQInterval := [⟨0, 323, 3, 3510834, 3975357, 28350452909, 25410067292, 0⟩, ⟨1, 353, 3, 3975358, 4596460, 0, 0, 0⟩, ⟨2, 274, 2, 4596461, 6369861, 166344380818, 163384579106, 0⟩, ⟨3, 228, 0, 6369862, 8400000, 731471451550, 731230151031, 0⟩]
private theorem pr27_11_1ok : Graded 27 11 1 :=
  ⟨4, pr27_11_1, pr27_11_1i, by decide +kernel⟩

private def pr28_11_1 : Nat → Ticket 28 11 1
  | 0 => entry 466 c354_112_54 c326_101_53
  | 1 => entry 4695 c398_112_54 c370_101_53
  | 2 => entry 6766 c311_112_54 c283_101_53
  | _ => entry 8931 c311_112_54 c283_101_53
private def pr28_11_1i : List AQInterval := [⟨0, 326, 3, 3641905, 4144730, 6254461535, 3864308260, 0⟩, ⟨1, 356, 3, 4144731, 4733917, 0, 0, 0⟩, ⟨2, 276, 2, 4733918, 6651963, 126977348050, 124981382028, 0⟩, ⟨3, 228, 0, 6651964, 8400000, 457338676288, 457192954583, 0⟩]
private theorem pr28_11_1ok : Graded 28 11 1 :=
  ⟨4, pr28_11_1, pr28_11_1i, by decide +kernel⟩

private def pr29_11_1 : Nat → Ticket 29 11 1
  | 0 => entry 476 c364_112_54 c335_101_53
  | 1 => entry 4695 c398_112_54 c369_101_53
  | 2 => entry 6766 c311_112_54 c282_101_53
  | _ => entry 8931 c311_112_54 c282_101_53
private def pr29_11_1i : List AQInterval := [⟨0, 335, 3, 3772976, 4255006, 0, 0, 0⟩, ⟨1, 358, 3, 4255007, 4805035, 0, 0, 0⟩, ⟨2, 276, 2, 4805036, 6699642, 102570531536, 100858220704, 0⟩, ⟨3, 228, 0, 6699643, 8400000, 708937186719, 708703156594, 0⟩]
private theorem pr29_11_1ok : Graded 29 11 1 :=
  ⟨4, pr29_11_1, pr29_11_1i, by decide +kernel⟩

private def pr30_11_1 : Nat → Ticket 30 11 1
  | 0 => entry 492 c380_112_54 c350_101_53
  | 1 => entry 4695 c398_112_54 c368_101_53
  | 2 => entry 5126 c311_112_54 c281_101_53
  | _ => entry 6766 c311_112_54 c281_101_53
private def pr30_11_1i : List AQInterval := [⟨0, 349, 3, 3904047, 4361217, 15176319218, 11925887684, 0⟩, ⟨1, 360, 3, 4361218, 4867965, 0, 0, 0⟩, ⟨2, 278, 2, 4867966, 6360833, 123555518539, 121238420974, 0⟩, ⟨3, 263, 1, 6360834, 8400000, 409397163958, 408373741458, 0⟩]
private theorem pr30_11_1ok : Graded 30 11 1 :=
  ⟨4, pr30_11_1, pr30_11_1i, by decide +kernel⟩

private def pr31_11_1 : Nat → Ticket 31 11 1
  | 0 => entry 492 c380_112_54 c349_101_53
  | 1 => entry 4695 c398_112_54 c367_101_53
  | 2 => entry 5126 c311_112_54 c280_101_53
  | _ => entry 8931 c311_112_54 c280_101_53
private def pr31_11_1i : List AQInterval := [⟨0, 351, 3, 4035118, 4453275, 0, 0, 0⟩, ⟨1, 361, 3, 4453276, 4869999, 0, 0, 0⟩, ⟨2, 277, 2, 4870000, 6200649, 131962015398, 129665961264, 0⟩, ⟨3, 257, 1, 6200650, 8400000, 394121699805, 393169477560, 0⟩]
private theorem pr31_11_1ok : Graded 31 11 1 :=
  ⟨4, pr31_11_1, pr31_11_1i, by decide +kernel⟩

private def pr32_11_1 : Nat → Ticket 32 11 1
  | 0 => entry 492 c380_112_54 c348_101_53
  | 1 => entry 4695 c398_112_54 c366_101_53
  | 2 => entry 5126 c311_112_54 c279_101_53
  | _ => entry 8931 c311_112_54 c279_101_53
private def pr32_11_1i : List AQInterval := [⟨0, 353, 3, 4166189, 4513757, 0, 0, 0⟩, ⟨1, 362, 3, 4513758, 4857991, 0, 0, 0⟩, ⟨1, 369, 3, 4857992, 5130543, 0, 0, 0⟩, ⟨2, 282, 2, 5130544, 6811493, 71921263229, 70314368067, 0⟩, ⟨3, 266, 1, 6811494, 8400000, 314331945306, 313584797606, 0⟩]
private theorem pr32_11_1ok : Graded 32 11 1 :=
  ⟨4, pr32_11_1, pr32_11_1i, by decide +kernel⟩

private def pr33_11_1 : Nat → Ticket 33 11 1
  | 0 => entry 495 c367_128_63 c334_117_62
  | 1 => entry 4815 c396_128_63 c363_117_62
  | 2 => entry 6815 c434_128_63 c401_117_62
  | _ => entry 7751 c356_128_63 c323_117_62
private def pr33_11_1i : List AQInterval := [⟨0, 346, 3, 4297260, 4762157, 89685993442, 84497176580, 0⟩, ⟨1, 365, 3, 4762158, 5506443, 0, 0, 0⟩, ⟨2, 406, 3, 5506444, 6665150, 0, 0, 0⟩, ⟨3, 336, 2, 6665151, 8400000, 0, 0, 0⟩]
private theorem pr33_11_1ok : Graded 33 11 1 :=
  ⟨4, pr33_11_1, pr33_11_1i, by decide +kernel⟩

private def pr34_11_1 : Nat → Ticket 34 11 1
  | 0 => entry 495 c367_128_63 c333_117_62
  | 1 => entry 5006 c416_128_63 c382_117_62
  | 2 => entry 5872 c356_128_63 c322_117_62
  | _ => entry 10231 c356_128_63 c322_117_62
private def pr34_11_1i : List AQInterval := [⟨0, 349, 3, 4428331, 4993017, 36558513429, 32590792596, 0⟩, ⟨1, 384, 3, 4993018, 5823930, 0, 0, 0⟩, ⟨2, 323, 2, 5823931, 8030762, 196023795530, 193093932889, 0⟩, ⟨3, 262, 0, 8030763, 8400000, 0, 0, 0⟩]
private theorem pr34_11_1ok : Graded 34 11 1 :=
  ⟨4, pr34_11_1, pr34_11_1i, by decide +kernel⟩

private def pr35_11_1 : Nat → Ticket 35 11 1
  | 0 => entry 506 c378_128_63 c343_117_62
  | 1 => entry 4895 c404_128_63 c369_117_62
  | 2 => entry 5872 c356_128_63 c321_117_62
  | _ => entry 10231 c356_128_63 c321_117_62
private def pr35_11_1i : List AQInterval := [⟨0, 359, 3, 4559402, 5156511, 22550408701, 18574724890, 0⟩, ⟨1, 378, 3, 5156512, 5891501, 0, 0, 0⟩, ⟨2, 324, 2, 5891502, 8096870, 191014187130, 187951838736, 0⟩, ⟨3, 262, 0, 8096871, 8400000, 0, 0, 0⟩]
private theorem pr35_11_1ok : Graded 35 11 1 :=
  ⟨4, pr35_11_1, pr35_11_1i, by decide +kernel⟩

private def pr36_11_1 : Nat → Ticket 36 11 1
  | 0 => entry 513 c385_128_63 c349_117_62
  | 1 => entry 5163 c434_128_63 c398_117_62
  | _ => entry 5872 c356_128_63 c320_117_62
private def pr36_11_1i : List AQInterval := [⟨0, 366, 3, 4690473, 5290667, 3874137118, 498324940, 0⟩, ⟨1, 402, 3, 5290668, 6099163, 0, 0, 0⟩, ⟨2, 327, 2, 6099164, 8400000, 129699864804, 127428462861, 0⟩]
private theorem pr36_11_1ok : Graded 36 11 1 :=
  ⟨3, pr36_11_1, pr36_11_1i, by decide +kernel⟩

private def pr37_11_1 : Nat → Ticket 37 11 1
  | 0 => entry 514 c378_136_64 c341_125_63
  | 1 => entry 3948 c430_136_64 c393_125_63
  | _ => entry 6235 c378_136_64 c341_125_63
private def pr37_11_1i : List AQInterval := [⟨0, 363, 3, 4821544, 5449347, 52497267485, 48384237778, 0⟩, ⟨1, 404, 3, 5449348, 6346212, 0, 0, 0⟩, ⟨2, 346, 2, 6346213, 8400000, 300294634025, 296574914735, 0⟩]
private theorem pr37_11_1ok : Graded 37 11 1 :=
  ⟨3, pr37_11_1, pr37_11_1i, by decide +kernel⟩

private def pr38_11_1 : Nat → Ticket 38 11 1
  | 0 => entry 526 c390_136_64 c352_125_63
  | 1 => entry 5390 c450_136_64 c412_125_63
  | _ => entry 4724 c378_136_64 c340_125_63
private def pr38_11_1i : List AQInterval := [⟨0, 375, 3, 4952615, 5657450, 62142924587, 57885187613, 0⟩, ⟨1, 420, 3, 5657451, 6680396, 0, 0, 0⟩, ⟨2, 352, 2, 6680397, 8400000, 216219821752, 212994208931, 0⟩]
private theorem pr38_11_1ok : Graded 38 11 1 :=
  ⟨3, pr38_11_1, pr38_11_1i, by decide +kernel⟩

private def pr39_11_1 : Nat → Ticket 39 11 1
  | 0 => entry 526 c390_136_64 c351_125_63
  | 1 => entry 5311 c442_136_64 c403_125_63
  | _ => entry 4724 c378_136_64 c339_125_63
private def pr39_11_1i : List AQInterval := [⟨0, 377, 3, 5083686, 5807694, 8848942678, 5115285551, 0⟩, ⟨1, 417, 3, 5807695, 6787757, 0, 0, 0⟩, ⟨2, 353, 2, 6787758, 8400000, 172895899908, 170011210280, 0⟩]
private theorem pr39_11_1ok : Graded 39 11 1 :=
  ⟨3, pr39_11_1, pr39_11_1i, by decide +kernel⟩

private def pr40_11_1 : Nat → Ticket 40 11 1
  | 0 => entry 537 c401_136_64 c361_125_63
  | 1 => entry 5390 c450_136_64 c410_125_63
  | _ => entry 4724 c378_136_64 c338_125_63
private def pr40_11_1i : List AQInterval := [⟨0, 387, 3, 5214757, 5936010, 12960309731, 9086715146, 0⟩, ⟨1, 425, 3, 5936011, 6908213, 0, 0, 0⟩, ⟨2, 355, 2, 6908214, 8400000, 156194165242, 153206862823, 0⟩]
private theorem pr40_11_1ok : Graded 40 11 1 :=
  ⟨3, pr40_11_1, pr40_11_1i, by decide +kernel⟩

private def pr41_11_1 : Nat → Ticket 41 11 1
  | 0 => entry 544 c416_128_63 c375_117_62
  | 1 => entry 4024 c450_128_63 c409_117_62
  | _ => entry 5872 c356_128_63 c315_117_62
private def pr41_11_1i : List AQInterval := [⟨0, 400, 3, 5345828, 5839329, 0, 0, 0⟩, ⟨1, 424, 3, 5839330, 6301085, 0, 0, 0⟩, ⟨2, 327, 2, 6301086, 8400000, 80073455390, 77965368107, 0⟩]
private theorem pr41_11_1ok : Graded 41 11 1 :=
  ⟨3, pr41_11_1, pr41_11_1i, by decide +kernel⟩

private def pr42_11_1 : Nat → Ticket 42 11 1
  | 0 => entry 545 c409_136_64 c367_125_63
  | 1 => entry 5211 c430_136_64 c388_125_63
  | _ => entry 4724 c378_136_64 c336_125_63
private def pr42_11_1i : List AQInterval := [⟨0, 397, 3, 5476899, 6166463, 0, 0, 0⟩, ⟨1, 414, 3, 6166464, 6945205, 0, 0, 0⟩, ⟨2, 355, 2, 6945206, 8400000, 157313029037, 154296978049, 0⟩]
private theorem pr42_11_1ok : Graded 42 11 1 :=
  ⟨3, pr42_11_1, pr42_11_1i, by decide +kernel⟩

private def pr43_11_1 : Nat → Ticket 43 11 1
  | 0 => entry 568 c432_136_64 c389_125_63
  | 1 => entry 5328 c356_112_54 c313_101_53
  | _ => entry 6468 c432_136_64 c389_125_63
private def pr43_11_1i : List AQInterval := [⟨0, 416, 3, 5607970, 6214758, 83767441964, 78599349316, 0⟩, ⟨1, 326, 2, 6214759, 7689868, 94151371926, 91968239018, 0⟩, ⟨2, 402, 2, 7689869, 8400000, 386439448055, 379733945492, 0⟩]
private theorem pr43_11_1ok : Graded 43 11 1 :=
  ⟨3, pr43_11_1, pr43_11_1i, by decide +kernel⟩

private def pr44_11_1 : Nat → Ticket 44 11 1
  | 0 => entry 423 c311_112_54 c267_101_53
  | _ => entry 5772 c364_112_54 c320_101_53
private def pr44_11_1i : List AQInterval := [⟨0, 297, 2, 5739041, 6637196, 78430847796, 75304617169, 0⟩, ⟨1, 336, 2, 6637197, 8400000, 11525387403, 9849913104, 0⟩]
private theorem pr44_11_1ok : Graded 44 11 1 :=
  ⟨2, pr44_11_1, pr44_11_1i, by decide +kernel⟩

private def pr45_11_1 : Nat → Ticket 45 11 1
  | 0 => entry 423 c311_112_54 c266_101_53
  | _ => entry 5441 c337_112_54 c292_101_53
private def pr45_11_1i : List AQInterval := [⟨0, 298, 2, 5870112, 6841605, 37372040908, 35665023039, 0⟩, ⟨1, 320, 2, 6841606, 8400000, 0, 0, 0⟩]
private theorem pr45_11_1ok : Graded 45 11 1 :=
  ⟨2, pr45_11_1, pr45_11_1i, by decide +kernel⟩

private def pr46_11_1 : Nat → Ticket 46 11 1
  | 0 => entry 423 c311_112_54 c265_101_53
  | _ => entry 5361 c330_112_54 c284_101_53
private def pr46_11_1i : List AQInterval := [⟨0, 300, 2, 6001183, 7049601, 13315678756, 11821890061, 0⟩, ⟨1, 318, 2, 7049602, 8400000, 0, 0, 0⟩]
private theorem pr46_11_1ok : Graded 46 11 1 :=
  ⟨2, pr46_11_1, pr46_11_1i, by decide +kernel⟩

private def pr47_11_1 : Nat → Ticket 47 11 1
  | 0 => entry 433 c321_112_54 c274_101_53
  | _ => entry 4062 c330_112_54 c283_101_53
private def pr47_11_1i : List AQInterval := [⟨0, 309, 2, 6132254, 7162042, 36435716357, 34875156614, 0⟩, ⟨1, 321, 2, 7162043, 8400000, 0, 0, 0⟩]
private theorem pr47_11_1ok : Graded 47 11 1 :=
  ⟨2, pr47_11_1, pr47_11_1i, by decide +kernel⟩

private def pr48_11_1 : Nat → Ticket 48 11 1
  | 0 => entry 433 c321_112_54 c273_101_53
  | _ => entry 6766 c311_112_54 c263_101_53
private def pr48_11_1i : List AQInterval := [⟨0, 310, 2, 6263325, 7311100, 5913219159, 4524845191, 0⟩, ⟨1, 304, 2, 7311101, 8400000, 0, 0, 0⟩]
private theorem pr48_11_1ok : Graded 48 11 1 :=
  ⟨2, pr48_11_1, pr48_11_1i, by decide +kernel⟩

private def pr49_11_1 : Nat → Ticket 49 11 1
  | _ => entry 2554 c356_128_63 c307_117_62
private def pr49_11_1i : List AQInterval := [⟨0, 328, 2, 6394396, 7212731, 189479502250, 185292351545, 0⟩, ⟨0, 342, 2, 7212732, 8400000, 0, 0, 0⟩]
private theorem pr49_11_1ok : Graded 49 11 1 :=
  ⟨1, pr49_11_1, pr49_11_1i, by decide +kernel⟩

private def pr50_11_1 : Nat → Ticket 50 11 1
  | _ => entry 2554 c356_128_63 c306_117_62
private def pr50_11_1i : List AQInterval := [⟨0, 330, 2, 6525467, 7535074, 127585044641, 124766532999, 0⟩, ⟨0, 346, 2, 7535075, 8400000, 0, 0, 0⟩]
private theorem pr50_11_1ok : Graded 50 11 1 :=
  ⟨1, pr50_11_1, pr50_11_1i, by decide +kernel⟩

private def pr51_11_1 : Nat → Ticket 51 11 1
  | 0 => entry 457 c345_112_54 c294_101_53
  | _ => entry 2544 c345_112_54 c294_101_53
private def pr51_11_1i : List AQInterval := [⟨0, 331, 2, 6656538, 7483976, 58113436583, 56013426042, 0⟩, ⟨1, 336, 2, 7483977, 8400000, 0, 0, 0⟩]
private theorem pr51_11_1ok : Graded 51 11 1 :=
  ⟨2, pr51_11_1, pr51_11_1i, by decide +kernel⟩

private def pr52_11_1 : Nat → Ticket 52 11 1
  | 0 => entry 457 c345_112_54 c293_101_53
  | _ => entry 2840 c345_112_54 c293_101_53
private def pr52_11_1i : List AQInterval := [⟨0, 333, 2, 6787609, 7685541, 35261204001, 33469456904, 0⟩, ⟨1, 338, 2, 7685542, 8400000, 0, 0, 0⟩]
private theorem pr52_11_1ok : Graded 52 11 1 :=
  ⟨2, pr52_11_1, pr52_11_1i, by decide +kernel⟩

private def pr53_11_1 : Nat → Ticket 53 11 1
  | _ => entry 2712 c378_136_64 c325_125_63
private def pr53_11_1i : List AQInterval := [⟨0, 350, 2, 6918680, 7974091, 238671970619, 233274389362, 0⟩, ⟨0, 367, 2, 7974092, 8400000, 0, 0, 0⟩]
private theorem pr53_11_1ok : Graded 53 11 1 :=
  ⟨1, pr53_11_1, pr53_11_1i, by decide +kernel⟩

private def pr54_11_1 : Nat → Ticket 54 11 1
  | _ => entry 484 c356_128_63 c302_117_62
private def pr54_11_1i : List AQInterval := [⟨0, 344, 2, 7049751, 8400000, 38032638363, 35714967853, 0⟩]
private theorem pr54_11_1ok : Graded 54 11 1 :=
  ⟨1, pr54_11_1, pr54_11_1i, by decide +kernel⟩

private def pr55_11_1 : Nat → Ticket 55 11 1
  | _ => entry 514 c378_136_64 c323_125_63
private def pr55_11_1i : List AQInterval := [⟨0, 361, 2, 7180822, 8400000, 237272304287, 232501216313, 0⟩]
private theorem pr55_11_1ok : Graded 55 11 1 :=
  ⟨1, pr55_11_1, pr55_11_1i, by decide +kernel⟩

private def pr56_11_1 : Nat → Ticket 56 11 1
  | _ => entry 4023 c394_136_64 c338_125_63
private def pr56_11_1i : List AQInterval := [⟨0, 365, 2, 7311893, 8400000, 243859193856, 239353054358, 0⟩]
private theorem pr56_11_1ok : Graded 56 11 1 :=
  ⟨1, pr56_11_1, pr56_11_1i, by decide +kernel⟩

private def pr57_11_1 : Nat → Ticket 57 11 1
  | _ => entry 514 c378_136_64 c321_125_63
private def pr57_11_1i : List AQInterval := [⟨0, 361, 2, 7442964, 8400000, 81249013666, 78599839412, 0⟩]
private theorem pr57_11_1ok : Graded 57 11 1 :=
  ⟨1, pr57_11_1, pr57_11_1i, by decide +kernel⟩

private def pr58_11_1 : Nat → Ticket 58 11 1
  | _ => entry 514 c378_136_64 c320_125_63
private def pr58_11_1i : List AQInterval := [⟨0, 362, 2, 7574035, 8400000, 34062128350, 31607930437, 0⟩]
private theorem pr58_11_1ok : Graded 58 11 1 :=
  ⟨1, pr58_11_1, pr58_11_1i, by decide +kernel⟩

private def pr59_11_1 : Nat → Ticket 59 11 1
  | _ => entry 514 c378_136_64 c319_125_63
private def pr59_11_1i : List AQInterval := [⟨0, 364, 2, 7705106, 8400000, 637372695, 0, 0⟩]
private theorem pr59_11_1ok : Graded 59 11 1 :=
  ⟨1, pr59_11_1, pr59_11_1i, by decide +kernel⟩

private def pr60_11_1 : Nat → Ticket 60 11 1
  | _ => entry 514 c378_136_64 c318_125_63
private def pr60_11_1i : List AQInterval := [⟨0, 365, 2, 7836177, 8400000, 0, 0, 0⟩]
private theorem pr60_11_1ok : Graded 60 11 1 :=
  ⟨1, pr60_11_1, pr60_11_1i, by decide +kernel⟩

theorem group_11_1 (d : Nat) (h1 : 10 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 11 1) : Graded d 11 1 := by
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
  | 10 => exact pr10_11_1ok
  | 11 => exact pr11_11_1ok
  | 12 => exact pr12_11_1ok
  | 13 => exact pr13_11_1ok
  | 14 => exact pr14_11_1ok
  | 15 => exact pr15_11_1ok
  | 16 => exact pr16_11_1ok
  | 17 => exact pr17_11_1ok
  | 18 => exact pr18_11_1ok
  | 19 => exact pr19_11_1ok
  | 20 => exact pr20_11_1ok
  | 21 => exact pr21_11_1ok
  | 22 => exact pr22_11_1ok
  | 23 => exact pr23_11_1ok
  | 24 => exact pr24_11_1ok
  | 25 => exact pr25_11_1ok
  | 26 => exact pr26_11_1ok
  | 27 => exact pr27_11_1ok
  | 28 => exact pr28_11_1ok
  | 29 => exact pr29_11_1ok
  | 30 => exact pr30_11_1ok
  | 31 => exact pr31_11_1ok
  | 32 => exact pr32_11_1ok
  | 33 => exact pr33_11_1ok
  | 34 => exact pr34_11_1ok
  | 35 => exact pr35_11_1ok
  | 36 => exact pr36_11_1ok
  | 37 => exact pr37_11_1ok
  | 38 => exact pr38_11_1ok
  | 39 => exact pr39_11_1ok
  | 40 => exact pr40_11_1ok
  | 41 => exact pr41_11_1ok
  | 42 => exact pr42_11_1ok
  | 43 => exact pr43_11_1ok
  | 44 => exact pr44_11_1ok
  | 45 => exact pr45_11_1ok
  | 46 => exact pr46_11_1ok
  | 47 => exact pr47_11_1ok
  | 48 => exact pr48_11_1ok
  | 49 => exact pr49_11_1ok
  | 50 => exact pr50_11_1ok
  | 51 => exact pr51_11_1ok
  | 52 => exact pr52_11_1ok
  | 53 => exact pr53_11_1ok
  | 54 => exact pr54_11_1ok
  | 55 => exact pr55_11_1ok
  | 56 => exact pr56_11_1ok
  | 57 => exact pr57_11_1ok
  | 58 => exact pr58_11_1ok
  | 59 => exact pr59_11_1ok
  | 60 => exact pr60_11_1ok
  | _ + 61 => omega

end
end Koala7049
