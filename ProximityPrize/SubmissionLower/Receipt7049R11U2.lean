import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_11_2 : Nat → Ticket 9 11 2
  | 0 => entry 543 c431_112_54 c422_101_52
  | 1 => entry 4695 c398_112_54 c389_101_52
  | 2 => entry 7619 c364_112_54 c355_101_52
  | _ => entry 8931 c311_112_54 c302_101_52
private def pr9_11_2i : List AQInterval := [⟨0, 348, 4, 1151500, 1792335, 9020748510, 6419739840, 0⟩, ⟨1, 329, 4, 1792336, 2368840, 0, 0, 0⟩, ⟨2, 303, 3, 2368841, 3789636, 163153843301, 161534967029, 0⟩, ⟨3, 228, 0, 3789637, 8400000, 0, 0, 0⟩]
private theorem pr9_11_2ok : Graded 9 11 2 :=
  ⟨4, pr9_11_2, pr9_11_2i, by decide +kernel⟩

private def pr10_11_2 : Nat → Ticket 10 11 2
  | 0 => entry 543 c431_112_54 c421_101_52
  | 1 => entry 4994 c431_112_54 c421_101_52
  | 2 => entry 7619 c364_112_54 c354_101_52
  | _ => entry 8931 c311_112_54 c301_101_52
private def pr10_11_2i : List AQInterval := [⟨0, 351, 4, 1282571, 1917273, 10994709570, 8361916680, 0⟩, ⟨1, 355, 4, 1917274, 2493340, 0, 0, 0⟩, ⟨2, 305, 3, 2493341, 3924992, 136138253021, 134536328333, 0⟩, ⟨3, 228, 0, 3924993, 8400000, 0, 0, 0⟩]
private theorem pr10_11_2ok : Graded 10 11 2 :=
  ⟨4, pr10_11_2, pr10_11_2i, by decide +kernel⟩

private def pr11_11_2 : Nat → Ticket 11 11 2
  | 0 => entry 543 c431_112_54 c420_101_52
  | 1 => entry 4994 c431_112_54 c420_101_52
  | 2 => entry 7076 c330_112_54 c319_101_52
  | _ => entry 6766 c311_112_54 c300_101_52
private def pr11_11_2i : List AQInterval := [⟨0, 354, 4, 1413642, 2033571, 0, 0, 0⟩, ⟨1, 358, 4, 2033572, 2578110, 0, 0, 0⟩, ⟨2, 282, 3, 2578111, 3837123, 90503827586, 89096846114, 0⟩, ⟨3, 229, 0, 3837124, 8400000, 981444600000, 981110908836, 0⟩]
private theorem pr11_11_2ok : Graded 11 11 2 :=
  ⟨4, pr11_11_2, pr11_11_2i, by decide +kernel⟩

private def pr12_11_2 : Nat → Ticket 12 11 2
  | 0 => entry 543 c431_112_54 c419_101_52
  | 1 => entry 4994 c431_112_54 c419_101_52
  | 2 => entry 5967 c380_112_54 c368_101_52
  | _ => entry 8931 c311_112_54 c299_101_52
private def pr12_11_2i : List AQInterval := [⟨0, 357, 4, 1544713, 2142889, 0, 0, 0⟩, ⟨1, 360, 4, 2142890, 2621854, 0, 0, 0⟩, ⟨2, 320, 3, 2621855, 3814728, 166887856986, 165158795418, 0⟩, ⟨3, 226, 0, 3814729, 8400000, 962811450000, 962484094107, 0⟩]
private theorem pr12_11_2ok : Graded 12 11 2 :=
  ⟨4, pr12_11_2, pr12_11_2i, by decide +kernel⟩

private def pr13_11_2 : Nat → Ticket 13 11 2
  | 0 => entry 543 c431_112_54 c418_101_52
  | 1 => entry 3784 c431_112_54 c418_101_52
  | 2 => entry 6197 c398_112_54 c385_101_52
  | 3 => entry 8931 c311_112_54 c298_101_52
  | _ => entry 6697 c398_112_54 c385_101_52
private def pr13_11_2i : List AQInterval := [⟨0, 360, 4, 1675784, 2244490, 0, 0, 0⟩, ⟨1, 364, 4, 2244491, 2623687, 0, 0, 0⟩, ⟨4, 331, 3, 2623688, 3714643, 220514720685, 218658522237, 0⟩, ⟨3, 243, 1, 3714644, 8400000, 623050258949, 622406121928, 0⟩]
private theorem pr13_11_2ok : Graded 13 11 2 :=
  ⟨5, pr13_11_2, pr13_11_2i, by decide +kernel⟩

private def pr14_11_2 : Nat → Ticket 14 11 2
  | 0 => entry 586 c450_136_64 c436_125_62
  | 1 => entry 5311 c442_136_64 c428_125_62
  | 2 => entry 7114 c450_136_64 c436_125_62
  | _ => entry 8230 c378_136_64 c364_125_62
private def pr14_11_2i : List AQInterval := [⟨0, 387, 5, 1806855, 2209561, 0, 0, 0⟩, ⟨0, 398, 5, 2209562, 2448944, 0, 0, 0⟩, ⟨1, 375, 4, 2448945, 3113681, 207331140549, 203537744229, 0⟩, ⟨2, 396, 4, 3113682, 4165307, 0, 0, 0⟩, ⟨3, 275, 0, 4165308, 8400000, 1795197900000, 1794587532714, 0⟩]
private theorem pr14_11_2ok : Graded 14 11 2 :=
  ⟨4, pr14_11_2, pr14_11_2i, by decide +kernel⟩

private def pr15_11_2 : Nat → Ticket 15 11 2
  | 0 => entry 578 c450_128_63 c435_117_61
  | 1 => entry 4024 c450_128_63 c435_117_61
  | 2 => entry 7010 c450_128_63 c435_117_61
  | 3 => entry 8528 c404_128_63 c389_117_61
  | 4 => entry 13504 c356_128_63 c341_117_61
  | _ => entry 9028 c404_128_63 c389_117_61
private def pr15_11_2i : List AQInterval := [⟨0, 380, 4, 1937926, 2485871, 212804447408, 209134521357, 0⟩, ⟨1, 383, 4, 2485872, 3080114, 0, 0, 0⟩, ⟨2, 395, 4, 3080115, 3928274, 0, 0, 0⟩, ⟨5, 335, 2, 3928275, 7075109, 697299503694, 695547272724, 0⟩, ⟨4, 262, 0, 7075110, 8400000, 0, 0, 0⟩]
private theorem pr15_11_2ok : Graded 15 11 2 :=
  ⟨6, pr15_11_2, pr15_11_2i, by decide +kernel⟩

private def pr16_11_2 : Nat → Ticket 16 11 2
  | 0 => entry 578 c450_128_63 c434_117_61
  | 1 => entry 5163 c434_128_63 c418_117_61
  | 2 => entry 6138 c378_128_63 c362_117_61
  | 3 => entry 7751 c356_128_63 c340_117_61
  | _ => entry 6188 c378_128_63 c362_117_61
private def pr16_11_2i : List AQInterval := [⟨0, 383, 4, 2068997, 2632549, 169195514250, 165553872000, 0⟩, ⟨1, 373, 4, 2632550, 3247978, 0, 0, 0⟩, ⟨4, 326, 3, 3247979, 4290896, 250110266052, 247960653231, 0⟩, ⟨3, 281, 1, 4290897, 8400000, 1005940182194, 1004944735260, 0⟩]
private theorem pr16_11_2ok : Graded 16 11 2 :=
  ⟨5, pr16_11_2, pr16_11_2i, by decide +kernel⟩

private def pr17_11_2 : Nat → Ticket 17 11 2
  | 0 => entry 578 c450_128_63 c433_117_61
  | 1 => entry 5163 c434_128_63 c417_117_61
  | 2 => entry 6225 c385_128_63 c368_117_61
  | 3 => entry 7751 c356_128_63 c339_117_61
  | _ => entry 6725 c385_128_63 c368_117_61
private def pr17_11_2i : List AQInterval := [⟨0, 386, 4, 2200068, 2771279, 125610081103, 121996723453, 0⟩, ⟨1, 376, 4, 2771280, 3353791, 0, 0, 0⟩, ⟨4, 334, 3, 3353792, 4480750, 278434714867, 276194624085, 0⟩, ⟨3, 283, 1, 4480751, 8400000, 972776982194, 971792810748, 0⟩]
private theorem pr17_11_2ok : Graded 17 11 2 :=
  ⟨5, pr17_11_2, pr17_11_2i, by decide +kernel⟩

private def pr18_11_2 : Nat → Ticket 18 11 2
  | 0 => entry 578 c450_128_63 c432_117_61
  | 1 => entry 5163 c434_128_63 c416_117_61
  | 2 => entry 6225 c385_128_63 c367_117_61
  | 3 => entry 10231 c356_128_63 c338_117_61
  | _ => entry 6425 c385_128_63 c367_117_61
private def pr18_11_2i : List AQInterval := [⟨0, 389, 4, 2331139, 2903921, 82048147966, 78463074916, 0⟩, ⟨1, 379, 4, 2903922, 3451776, 0, 0, 0⟩, ⟨4, 336, 3, 3451777, 4617732, 241271827349, 239054345070, 0⟩, ⟨3, 283, 1, 4617733, 8400000, 972664182194, 971680049100, 0⟩]
private theorem pr18_11_2ok : Graded 18 11 2 :=
  ⟨5, pr18_11_2, pr18_11_2i, by decide +kernel⟩

private def pr19_11_2 : Nat → Ticket 19 11 2
  | 0 => entry 578 c450_128_63 c431_117_61
  | 1 => entry 5163 c434_128_63 c415_117_61
  | 2 => entry 6355 c396_128_63 c377_117_61
  | 3 => entry 10231 c356_128_63 c337_117_61
  | _ => entry 6555 c396_128_63 c377_117_61
private def pr19_11_2i : List AQInterval := [⟨0, 392, 4, 2462210, 3032663, 38507364839, 34950576389, 0⟩, ⟨1, 382, 4, 3032664, 3542824, 0, 0, 0⟩, ⟨4, 345, 3, 3542825, 4728696, 227456100632, 225182018792, 0⟩, ⟨3, 283, 1, 4728697, 8400000, 949063136263, 948090278657, 0⟩]
private theorem pr19_11_2ok : Graded 19 11 2 :=
  ⟨5, pr19_11_2, pr19_11_2i, by decide +kernel⟩

private def pr20_11_2 : Nat → Ticket 20 11 2
  | 0 => entry 578 c450_128_63 c430_117_61
  | 1 => entry 4024 c450_128_63 c430_117_61
  | 2 => entry 6355 c396_128_63 c376_117_61
  | 3 => entry 8528 c404_128_63 c384_117_61
  | 4 => entry 13504 c356_128_63 c336_117_61
  | _ => entry 9028 c404_128_63 c384_117_61
private def pr20_11_2i : List AQInterval := [⟨0, 394, 4, 2593281, 3115676, 0, 0, 0⟩, ⟨1, 397, 4, 3115677, 3570406, 0, 0, 0⟩, ⟨3, 345, 3, 3570407, 4686343, 182629888197, 180401061717, 0⟩, ⟨5, 344, 2, 4686344, 7844333, 567278712086, 565577393396, 0⟩, ⟨4, 262, 0, 7844334, 8400000, 0, 0, 0⟩]
private theorem pr20_11_2ok : Graded 20 11 2 :=
  ⟨6, pr20_11_2, pr20_11_2i, by decide +kernel⟩

private def pr21_11_2 : Nat → Ticket 21 11 2
  | 0 => entry 586 c450_136_64 c429_125_62
  | 1 => entry 4084 c450_136_64 c429_125_62
  | 2 => entry 5390 c450_136_64 c429_125_62
  | 3 => entry 7114 c450_136_64 c429_125_62
  | _ => entry 9390 c450_136_64 c429_125_62
private def pr21_11_2i : List AQInterval := [⟨0, 399, 4, 2724352, 3174916, 276733238162, 272554788561, 0⟩, ⟨1, 398, 4, 3174917, 3707294, 0, 0, 0⟩, ⟨2, 410, 4, 3707295, 4368522, 0, 0, 0⟩, ⟨4, 400, 3, 4368523, 5985305, 433124813590, 430032108310, 0⟩, ⟨4, 331, 0, 5985306, 8400000, 0, 0, 0⟩]
private theorem pr21_11_2ok : Graded 21 11 2 :=
  ⟨5, pr21_11_2, pr21_11_2i, by decide +kernel⟩

private def pr22_11_2 : Nat → Ticket 22 11 2
  | 0 => entry 586 c450_136_64 c428_125_62
  | 1 => entry 4084 c450_136_64 c428_125_62
  | 2 => entry 5390 c450_136_64 c428_125_62
  | 3 => entry 7114 c450_136_64 c428_125_62
  | _ => entry 9390 c450_136_64 c428_125_62
private def pr22_11_2i : List AQInterval := [⟨0, 400, 4, 2855423, 3332754, 161310768945, 157276057846, 0⟩, ⟨1, 401, 4, 3332755, 3825577, 0, 0, 0⟩, ⟨2, 413, 4, 3825578, 4453265, 0, 0, 0⟩, ⟨4, 401, 3, 4453266, 6064492, 437817749460, 434712158707, 0⟩, ⟨4, 331, 0, 6064493, 8400000, 0, 0, 0⟩]
private theorem pr22_11_2ok : Graded 22 11 2 :=
  ⟨5, pr22_11_2, pr22_11_2i, by decide +kernel⟩

private def pr23_11_2 : Nat → Ticket 23 11 2
  | 0 => entry 586 c450_136_64 c427_125_62
  | 1 => entry 4084 c450_136_64 c427_125_62
  | 2 => entry 5390 c450_136_64 c427_125_62
  | 3 => entry 7114 c450_136_64 c427_125_62
  | _ => entry 9390 c450_136_64 c427_125_62
private def pr23_11_2i : List AQInterval := [⟨0, 403, 4, 2986494, 3478261, 110926787732, 106924218006, 0⟩, ⟨1, 405, 4, 3478262, 3979503, 0, 0, 0⟩, ⟨2, 416, 4, 3979504, 4531054, 0, 0, 0⟩, ⟨4, 403, 3, 4531055, 6137542, 395224013590, 392144194582, 0⟩, ⟨4, 331, 0, 6137543, 8400000, 0, 0, 0⟩]
private theorem pr23_11_2ok : Graded 23 11 2 :=
  ⟨5, pr23_11_2, pr23_11_2i, by decide +kernel⟩

private def pr24_11_2 : Nat → Ticket 24 11 2
  | 0 => entry 586 c450_136_64 c426_125_62
  | 1 => entry 4084 c450_136_64 c426_125_62
  | 2 => entry 6235 c378_136_64 c354_125_62
  | _ => entry 8230 c378_136_64 c354_125_62
private def pr24_11_2i : List AQInterval := [⟨0, 406, 4, 3117565, 3615983, 60554556541, 56584141771, 0⟩, ⟨1, 408, 4, 3615984, 4081027, 0, 0, 0⟩, ⟨3, 341, 3, 4081028, 5248160, 279360373574, 276927175678, 0⟩, ⟨3, 332, 2, 5248161, 8400000, 417393377353, 415755218015, 0⟩]
private theorem pr24_11_2ok : Graded 24 11 2 :=
  ⟨4, pr24_11_2, pr24_11_2i, by decide +kernel⟩

private def pr25_11_2 : Nat → Ticket 25 11 2
  | 0 => entry 586 c450_136_64 c425_125_62
  | 1 => entry 4084 c450_136_64 c425_125_62
  | 2 => entry 6235 c378_136_64 c353_125_62
  | _ => entry 8230 c378_136_64 c353_125_62
private def pr25_11_2i : List AQInterval := [⟨0, 409, 4, 3248636, 3746904, 10196425371, 6258177542, 0⟩, ⟨1, 411, 4, 3746905, 4170901, 0, 0, 0⟩, ⟨2, 344, 3, 4170902, 5330122, 189620964791, 187251209892, 0⟩, ⟨3, 333, 2, 5330123, 8400000, 423947518072, 422299714005, 0⟩]
private theorem pr25_11_2ok : Graded 25 11 2 :=
  ⟨4, pr25_11_2, pr25_11_2i, by decide +kernel⟩

private def pr26_11_2 : Nat → Ticket 26 11 2
  | 0 => entry 466 c354_112_54 c328_101_52
  | 1 => entry 4695 c398_112_54 c372_101_52
  | 2 => entry 6766 c311_112_54 c285_101_52
  | 3 => entry 8931 c311_112_54 c285_101_52
  | _ => entry 966 c354_112_54 c328_101_52
private def pr26_11_2i : List AQInterval := [⟨4, 321, 3, 3379707, 3823961, 77021586627, 75386712777, 0⟩, ⟨1, 352, 3, 3823962, 4511217, 14929699891, 13166735155, 0⟩, ⟨2, 271, 2, 4511218, 6221220, 143172709054, 142292314125, 0⟩, ⟨3, 229, 0, 6221221, 8400000, 900332000000, 900025887120, 0⟩]
private theorem pr26_11_2ok : Graded 26 11 2 :=
  ⟨5, pr26_11_2, pr26_11_2i, by decide +kernel⟩

private def pr27_11_2 : Nat → Ticket 27 11 2
  | 0 => entry 466 c354_112_54 c327_101_52
  | 1 => entry 4695 c398_112_54 c371_101_52
  | 2 => entry 6766 c311_112_54 c284_101_52
  | _ => entry 8931 c311_112_54 c284_101_52
private def pr27_11_2i : List AQInterval := [⟨0, 325, 3, 3510778, 3975357, 54231277145, 52596575879, 0⟩, ⟨1, 354, 3, 3975358, 4596460, 0, 0, 0⟩, ⟨3, 274, 2, 4596461, 6369861, 205837764761, 204900673591, 0⟩, ⟨3, 229, 0, 6369862, 8400000, 894099800000, 893795806068, 0⟩]
private theorem pr27_11_2ok : Graded 27 11 2 :=
  ⟨4, pr27_11_2, pr27_11_2i, by decide +kernel⟩

private def pr28_11_2 : Nat → Ticket 28 11 2
  | 0 => entry 466 c354_112_54 c326_101_52
  | 1 => entry 4695 c398_112_54 c370_101_52
  | 2 => entry 6766 c311_112_54 c283_101_52
  | _ => entry 8931 c311_112_54 c283_101_52
private def pr28_11_2i : List AQInterval := [⟨0, 328, 3, 3641849, 4144730, 29302477145, 27676251671, 0⟩, ⟨1, 357, 3, 4144731, 4733917, 0, 0, 0⟩, ⟨3, 276, 2, 4733918, 6651963, 187141164761, 186210430435, 0⟩, ⟨3, 229, 0, 6651964, 8400000, 881687100000, 881387326386, 0⟩]
private theorem pr28_11_2ok : Graded 28 11 2 :=
  ⟨4, pr28_11_2, pr28_11_2i, by decide +kernel⟩

private def pr29_11_2 : Nat → Ticket 29 11 2
  | 0 => entry 476 c364_112_54 c335_101_52
  | 1 => entry 4695 c398_112_54 c369_101_52
  | 2 => entry 6766 c311_112_54 c282_101_52
  | _ => entry 8931 c311_112_54 c282_101_52
private def pr29_11_2i : List AQInterval := [⟨0, 336, 3, 3772920, 4255006, 14175477415, 12514660833, 0⟩, ⟨1, 359, 3, 4255007, 4805035, 0, 0, 0⟩, ⟨3, 276, 2, 4805036, 6699642, 186821564761, 185890939099, 0⟩, ⟨3, 229, 0, 6699643, 8400000, 881635400000, 881335643964, 0⟩]
private theorem pr29_11_2ok : Graded 29 11 2 :=
  ⟨4, pr29_11_2, pr29_11_2i, by decide +kernel⟩

private def pr30_11_2 : Nat → Ticket 30 11 2
  | 0 => entry 492 c380_112_54 c350_101_52
  | 1 => entry 4695 c398_112_54 c368_101_52
  | 2 => entry 5126 c311_112_54 c281_101_52
  | 3 => entry 6766 c311_112_54 c281_101_52
  | _ => entry 1992 c380_112_54 c350_101_52
private def pr30_11_2i : List AQInterval := [⟨4, 349, 3, 3903991, 4361217, 40375500451, 38604331583, 0⟩, ⟨1, 361, 3, 4361218, 4867965, 0, 0, 0⟩, ⟨3, 278, 2, 4867966, 6360833, 168124964761, 167200695943, 0⟩, ⟨3, 263, 1, 6360834, 8400000, 461193993355, 460592427853, 0⟩]
private theorem pr30_11_2ok : Graded 30 11 2 :=
  ⟨5, pr30_11_2, pr30_11_2i, by decide +kernel⟩

private def pr31_11_2 : Nat → Ticket 31 11 2
  | 0 => entry 492 c380_112_54 c349_101_52
  | 1 => entry 4695 c398_112_54 c367_101_52
  | 2 => entry 5126 c311_112_54 c280_101_52
  | 3 => entry 8931 c311_112_54 c280_101_52
  | _ => entry 992 c380_112_54 c349_101_52
private def pr31_11_2i : List AQInterval := [⟨4, 351, 3, 4035062, 4453275, 13338760080, 11584478077, 0⟩, ⟨1, 362, 3, 4453276, 4869999, 0, 0, 0⟩, ⟨3, 277, 2, 4870000, 6200649, 164191071043, 163273159069, 0⟩, ⟨3, 257, 1, 6200650, 8400000, 448320708949, 447735979975, 0⟩]
private theorem pr31_11_2ok : Graded 31 11 2 :=
  ⟨5, pr31_11_2, pr31_11_2i, by decide +kernel⟩

private def pr32_11_2 : Nat → Ticket 32 11 2
  | 0 => entry 492 c380_112_54 c348_101_52
  | 1 => entry 4695 c398_112_54 c366_101_52
  | 2 => entry 5126 c311_112_54 c279_101_52
  | 3 => entry 8931 c311_112_54 c279_101_52
  | 4 => entry 992 c380_112_54 c348_101_52
  | _ => entry 4895 c398_112_54 c366_101_52
private def pr32_11_2i : List AQInterval := [⟨4, 353, 3, 4166133, 4513757, 0, 0, 0⟩, ⟨1, 363, 3, 4513758, 4857991, 0, 0, 0⟩, ⟨5, 369, 3, 4857992, 5130543, 0, 0, 0⟩, ⟨3, 282, 2, 5130544, 6811493, 156210452249, 155280237273, 0⟩, ⟨3, 267, 1, 6811494, 8400000, 429003690265, 428410600555, 0⟩]
private theorem pr32_11_2ok : Graded 32 11 2 :=
  ⟨6, pr32_11_2, pr32_11_2i, by decide +kernel⟩

private def pr33_11_2 : Nat → Ticket 33 11 2
  | 0 => entry 495 c367_128_63 c334_117_61
  | 1 => entry 4815 c396_128_63 c363_117_61
  | 2 => entry 6815 c434_128_63 c401_117_61
  | 3 => entry 7751 c356_128_63 c323_117_61
  | _ => entry 1995 c367_128_63 c334_117_61
private def pr33_11_2i : List AQInterval := [⟨4, 343, 3, 4297204, 4762157, 87497295024, 85386169234, 0⟩, ⟨1, 366, 3, 4762158, 5506443, 0, 0, 0⟩, ⟨2, 407, 3, 5506444, 6665150, 0, 0, 0⟩, ⟨3, 336, 2, 6665151, 8400000, 0, 0, 0⟩]
private theorem pr33_11_2ok : Graded 33 11 2 :=
  ⟨5, pr33_11_2, pr33_11_2i, by decide +kernel⟩

private def pr34_11_2 : Nat → Ticket 34 11 2
  | 0 => entry 495 c367_128_63 c333_117_61
  | 1 => entry 5006 c416_128_63 c382_117_61
  | 2 => entry 5872 c356_128_63 c322_117_61
  | _ => entry 10231 c356_128_63 c322_117_61
private def pr34_11_2i : List AQInterval := [⟨2, 341, 3, 4428275, 4993017, 75878926392, 73796813890, 0⟩, ⟨1, 385, 3, 4993018, 5823930, 0, 0, 0⟩, ⟨3, 323, 2, 5823931, 8030762, 322907160329, 321487274208, 0⟩, ⟨3, 262, 0, 8030763, 8400000, 0, 0, 0⟩]
private theorem pr34_11_2ok : Graded 34 11 2 :=
  ⟨4, pr34_11_2, pr34_11_2i, by decide +kernel⟩

private def pr35_11_2 : Nat → Ticket 35 11 2
  | 0 => entry 506 c378_128_63 c343_117_61
  | 1 => entry 4895 c404_128_63 c369_117_61
  | 2 => entry 5872 c356_128_63 c321_117_61
  | _ => entry 10231 c356_128_63 c321_117_61
private def pr35_11_2i : List AQInterval := [⟨0, 361, 3, 4559346, 5156511, 62737543489, 60513758699, 0⟩, ⟨1, 379, 3, 5156512, 5891501, 0, 0, 0⟩, ⟨3, 324, 2, 5891502, 8096870, 327569552222, 326141603392, 0⟩, ⟨3, 262, 0, 8096871, 8400000, 0, 0, 0⟩]
private theorem pr35_11_2ok : Graded 35 11 2 :=
  ⟨4, pr35_11_2, pr35_11_2i, by decide +kernel⟩

private def pr36_11_2 : Nat → Ticket 36 11 2
  | 0 => entry 513 c385_128_63 c349_117_61
  | 1 => entry 5163 c434_128_63 c398_117_61
  | _ => entry 5872 c356_128_63 c320_117_61
private def pr36_11_2i : List AQInterval := [⟨0, 368, 3, 4690417, 5290667, 43906941312, 41647869486, 0⟩, ⟨1, 403, 3, 5290668, 6099163, 0, 0, 0⟩, ⟨2, 328, 2, 6099164, 8400000, 172394401166, 171058317361, 0⟩]
private theorem pr36_11_2ok : Graded 36 11 2 :=
  ⟨3, pr36_11_2, pr36_11_2i, by decide +kernel⟩

private def pr37_11_2 : Nat → Ticket 37 11 2
  | 0 => entry 514 c378_136_64 c341_125_62
  | 1 => entry 3948 c430_136_64 c393_125_62
  | _ => entry 6235 c378_136_64 c341_125_62
private def pr37_11_2i : List AQInterval := [⟨0, 366, 3, 4821488, 5449347, 120848038485, 118360797827, 0⟩, ⟨1, 405, 3, 5449348, 6346212, 45318684160, 42574018486, 0⟩, ⟨2, 347, 2, 6346213, 8400000, 428891826297, 427169013708, 0⟩]
private theorem pr37_11_2ok : Graded 37 11 2 :=
  ⟨3, pr37_11_2, pr37_11_2i, by decide +kernel⟩

private def pr38_11_2 : Nat → Ticket 38 11 2
  | 0 => entry 532 c404_128_63 c366_117_61
  | 1 => entry 4024 c450_128_63 c412_117_61
  | 2 => entry 5872 c356_128_63 c318_117_61
  | 3 => entry 2032 c404_128_63 c366_117_61
  | _ => entry 4524 c450_128_63 c412_117_61
private def pr38_11_2i : List AQInterval := [⟨3, 385, 3, 4952559, 5555485, 59217012009, 56809471601, 0⟩, ⟨4, 420, 3, 5555486, 6210329, 51029279956, 48359213716, 0⟩, ⟨2, 329, 2, 6210330, 8400000, 177221292961, 175877012215, 0⟩]
private theorem pr38_11_2ok : Graded 38 11 2 :=
  ⟨5, pr38_11_2, pr38_11_2i, by decide +kernel⟩

private def pr39_11_2 : Nat → Ticket 39 11 2
  | 0 => entry 526 c390_136_64 c351_125_62
  | 1 => entry 5311 c442_136_64 c403_125_62
  | _ => entry 4724 c378_136_64 c339_125_62
private def pr39_11_2i : List AQInterval := [⟨0, 379, 3, 5083630, 5807694, 78472734734, 75917005394, 0⟩, ⟨1, 418, 3, 5807695, 6787757, 0, 0, 0⟩, ⟨2, 354, 2, 6787758, 8400000, 390962799196, 389231228768, 0⟩]
private theorem pr39_11_2ok : Graded 39 11 2 :=
  ⟨3, pr39_11_2, pr39_11_2i, by decide +kernel⟩

private def pr40_11_2 : Nat → Ticket 40 11 2
  | 0 => entry 544 c416_128_63 c376_117_61
  | 1 => entry 4024 c450_128_63 c410_117_61
  | 2 => entry 5872 c356_128_63 c316_117_61
  | 3 => entry 2044 c416_128_63 c376_117_61
  | _ => entry 4524 c450_128_63 c410_117_61
private def pr40_11_2i : List AQInterval := [⟨3, 398, 3, 5214701, 5745098, 60384834712, 57875187697, 0⟩, ⟨4, 423, 3, 5745099, 6294706, 17750929956, 15092178355, 0⟩, ⟨2, 329, 2, 6294707, 8400000, 141275709389, 139956776119, 0⟩]
private theorem pr40_11_2ok : Graded 40 11 2 :=
  ⟨5, pr40_11_2, pr40_11_2i, by decide +kernel⟩

private def pr41_11_2 : Nat → Ticket 41 11 2
  | 0 => entry 544 c400_144_69 c359_133_67
  | 1 => entry 5463 c450_144_69 c409_133_67
  | _ => entry 5006 c400_144_69 c359_133_67
private def pr41_11_2i : List AQInterval := [⟨0, 390, 3, 5345772, 6115783, 73057936440, 70185811090, 0⟩, ⟨1, 429, 3, 6115784, 7202826, 0, 0, 0⟩, ⟨2, 375, 2, 7202827, 8400000, 465598439438, 463554046128, 0⟩]
private theorem pr41_11_2ok : Graded 41 11 2 :=
  ⟨3, pr41_11_2, pr41_11_2i, by decide +kernel⟩

private def pr42_11_2 : Nat → Ticket 42 11 2
  | 0 => entry 545 c409_136_64 c367_125_62
  | 1 => entry 5211 c430_136_64 c388_125_62
  | _ => entry 4724 c378_136_64 c336_125_62
private def pr42_11_2i : List AQInterval := [⟨0, 398, 3, 5476843, 6166463, 11857137305, 9206261447, 0⟩, ⟨1, 415, 3, 6166464, 6945205, 0, 0, 0⟩, ⟨2, 356, 2, 6945206, 8400000, 360422199196, 358701012572, 0⟩]
private theorem pr42_11_2ok : Graded 42 11 2 :=
  ⟨3, pr42_11_2, pr42_11_2i, by decide +kernel⟩

private def pr43_11_2 : Nat → Ticket 43 11 2
  | 0 => entry 568 c432_136_64 c389_125_62
  | 1 => entry 5328 c356_112_54 c313_101_52
  | 2 => entry 6468 c432_136_64 c389_125_62
  | _ => entry 5528 c356_112_54 c313_101_52
private def pr43_11_2i : List AQInterval := [⟨2, 415, 3, 5607914, 6214758, 137203501470, 134281625586, 0⟩, ⟨3, 326, 2, 6214759, 7689868, 101025218352, 99966831791, 0⟩, ⟨2, 402, 2, 7689869, 8400000, 478502283505, 476448762419, 0⟩]
private theorem pr43_11_2ok : Graded 43 11 2 :=
  ⟨4, pr43_11_2, pr43_11_2i, by decide +kernel⟩

private def pr44_11_2 : Nat → Ticket 44 11 2
  | 0 => entry 423 c311_112_54 c267_101_52
  | 1 => entry 5772 c364_112_54 c320_101_52
  | _ => entry 1923 c311_112_54 c267_101_52
private def pr44_11_2i : List AQInterval := [⟨2, 297, 2, 5738985, 6637196, 97173709069, 96229065751, 0⟩, ⟨1, 337, 2, 6637197, 8400000, 36400198772, 35348141090, 0⟩]
private theorem pr44_11_2ok : Graded 44 11 2 :=
  ⟨3, pr44_11_2, pr44_11_2i, by decide +kernel⟩

private def pr45_11_2 : Nat → Ticket 45 11 2
  | 0 => entry 423 c311_112_54 c266_101_52
  | _ => entry 5441 c337_112_54 c292_101_52
private def pr45_11_2i : List AQInterval := [⟨0, 299, 2, 5870056, 6841605, 55089921301, 54169359843, 0⟩, ⟨1, 320, 2, 6841606, 8400000, 0, 0, 0⟩]
private theorem pr45_11_2ok : Graded 45 11 2 :=
  ⟨2, pr45_11_2, pr45_11_2i, by decide +kernel⟩

private def pr46_11_2 : Nat → Ticket 46 11 2
  | 0 => entry 423 c311_112_54 c265_101_52
  | _ => entry 5361 c330_112_54 c284_101_52
private def pr46_11_2i : List AQInterval := [⟨0, 302, 2, 6001127, 7049601, 39450665175, 38530525589, 0⟩, ⟨1, 318, 2, 7049602, 8400000, 0, 0, 0⟩]
private theorem pr46_11_2ok : Graded 46 11 2 :=
  ⟨2, pr46_11_2, pr46_11_2i, by decide +kernel⟩

private def pr47_11_2 : Nat → Ticket 47 11 2
  | 0 => entry 433 c321_112_54 c274_101_52
  | _ => entry 4062 c330_112_54 c283_101_52
private def pr47_11_2i : List AQInterval := [⟨1, 309, 2, 6132198, 7162042, 90682954031, 89696542189, 0⟩, ⟨1, 321, 2, 7162043, 8400000, 0, 0, 0⟩]
private theorem pr47_11_2ok : Graded 47 11 2 :=
  ⟨2, pr47_11_2, pr47_11_2i, by decide +kernel⟩

private def pr48_11_2 : Nat → Ticket 48 11 2
  | 0 => entry 594 c450_144_69 c402_133_67
  | _ => entry 5541 c345_112_54 c297_101_52
private def pr48_11_2i : List AQInterval := [⟨0, 442, 3, 6263269, 6987065, 57488588095, 54143677666, 0⟩, ⟨1, 326, 2, 6987066, 8400000, 0, 0, 0⟩]
private theorem pr48_11_2ok : Graded 48 11 2 :=
  ⟨2, pr48_11_2, pr48_11_2i, by decide +kernel⟩

private def pr49_11_2 : Nat → Ticket 49 11 2
  | 0 => entry 2554 c356_128_63 c307_117_61
  | _ => entry 4054 c356_128_63 c307_117_61
private def pr49_11_2i : List AQInterval := [⟨1, 328, 2, 6394340, 7212731, 232279418457, 230896840043, 0⟩, ⟨0, 342, 2, 7212732, 8400000, 0, 0, 0⟩]
private theorem pr49_11_2ok : Graded 49 11 2 :=
  ⟨2, pr49_11_2, pr49_11_2i, by decide +kernel⟩

private def pr50_11_2 : Nat → Ticket 50 11 2
  | _ => entry 2554 c356_128_63 c306_117_61
private def pr50_11_2i : List AQInterval := [⟨0, 331, 2, 6525411, 7535074, 145594992961, 144261465157, 0⟩, ⟨0, 346, 2, 7535075, 8400000, 0, 0, 0⟩]
private theorem pr50_11_2ok : Graded 50 11 2 :=
  ⟨1, pr50_11_2, pr50_11_2i, by decide +kernel⟩

private def pr51_11_2 : Nat → Ticket 51 11 2
  | 0 => entry 457 c345_112_54 c294_101_52
  | _ => entry 2544 c345_112_54 c294_101_52
private def pr51_11_2i : List AQInterval := [⟨1, 331, 2, 6656482, 7483976, 88577250383, 87508739693, 0⟩, ⟨1, 336, 2, 7483977, 8400000, 0, 0, 0⟩]
private theorem pr51_11_2ok : Graded 51 11 2 :=
  ⟨2, pr51_11_2, pr51_11_2i, by decide +kernel⟩

private def pr52_11_2 : Nat → Ticket 52 11 2
  | 0 => entry 457 c345_112_54 c293_101_52
  | _ => entry 2840 c345_112_54 c293_101_52
private def pr52_11_2i : List AQInterval := [⟨1, 333, 2, 6787553, 7685541, 93620337836, 92540087439, 0⟩, ⟨1, 338, 2, 7685542, 8400000, 0, 0, 0⟩]
private theorem pr52_11_2ok : Graded 52 11 2 :=
  ⟨2, pr52_11_2, pr52_11_2i, by decide +kernel⟩

private def pr53_11_2 : Nat → Ticket 53 11 2
  | 0 => entry 2712 c378_136_64 c325_125_62
  | _ => entry 3212 c378_136_64 c325_125_62
private def pr53_11_2i : List AQInterval := [⟨1, 350, 2, 6918624, 7974091, 273110371931, 271476985819, 0⟩, ⟨0, 367, 2, 7974092, 8400000, 0, 0, 0⟩]
private theorem pr53_11_2ok : Graded 53 11 2 :=
  ⟨2, pr53_11_2, pr53_11_2i, by decide +kernel⟩

private def pr54_11_2 : Nat → Ticket 54 11 2
  | _ => entry 484 c356_128_63 c302_117_61
private def pr54_11_2i : List AQInterval := [⟨0, 346, 2, 7049695, 8400000, 78591736075, 77235537445, 0⟩]
private theorem pr54_11_2ok : Graded 54 11 2 :=
  ⟨1, pr54_11_2, pr54_11_2i, by decide +kernel⟩

private def pr55_11_2 : Nat → Ticket 55 11 2
  | 0 => entry 514 c378_136_64 c323_125_62
  | _ => entry 714 c378_136_64 c323_125_62
private def pr55_11_2i : List AQInterval := [⟨1, 361, 2, 7180766, 8400000, 254495958205, 252817984697, 0⟩]
private theorem pr55_11_2ok : Graded 55 11 2 :=
  ⟨2, pr55_11_2, pr55_11_2i, by decide +kernel⟩

private def pr56_11_2 : Nat → Ticket 56 11 2
  | _ => entry 514 c378_136_64 c322_125_62
private def pr56_11_2i : List AQInterval := [⟨0, 360, 2, 7311837, 8400000, 171891153611, 170277545146, 0⟩]
private theorem pr56_11_2ok : Graded 56 11 2 :=
  ⟨1, pr56_11_2, pr56_11_2i, by decide +kernel⟩

private def pr57_11_2 : Nat → Ticket 57 11 2
  | _ => entry 514 c378_136_64 c321_125_62
private def pr57_11_2i : List AQInterval := [⟨0, 362, 2, 7442908, 8400000, 181453285380, 179821858416, 0⟩]
private theorem pr57_11_2ok : Graded 57 11 2 :=
  ⟨1, pr57_11_2, pr57_11_2i, by decide +kernel⟩

private def pr58_11_2 : Nat → Ticket 58 11 2
  | _ => entry 514 c378_136_64 c320_125_62
private def pr58_11_2i : List AQInterval := [⟨0, 363, 2, 7573979, 8400000, 185142776298, 183502838386, 0⟩]
private theorem pr58_11_2ok : Graded 58 11 2 :=
  ⟨1, pr58_11_2, pr58_11_2i, by decide +kernel⟩

private def pr59_11_2 : Nat → Ticket 59 11 2
  | _ => entry 514 c378_136_64 c319_125_62
private def pr59_11_2i : List AQInterval := [⟨0, 365, 2, 7705050, 8400000, 193694408205, 192037107224, 0⟩]
private theorem pr59_11_2ok : Graded 59 11 2 :=
  ⟨1, pr59_11_2, pr59_11_2i, by decide +kernel⟩

private def pr60_11_2 : Nat → Ticket 60 11 2
  | _ => entry 466 c354_112_54 c294_101_52
private def pr60_11_2i : List AQInterval := [⟨0, 351, 2, 7836121, 8400000, 0, 0, 0⟩]
private theorem pr60_11_2ok : Graded 60 11 2 :=
  ⟨1, pr60_11_2, pr60_11_2i, by decide +kernel⟩

theorem group_11_2 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 11 2) : Graded d 11 2 := by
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
  | 9 => exact pr9_11_2ok
  | 10 => exact pr10_11_2ok
  | 11 => exact pr11_11_2ok
  | 12 => exact pr12_11_2ok
  | 13 => exact pr13_11_2ok
  | 14 => exact pr14_11_2ok
  | 15 => exact pr15_11_2ok
  | 16 => exact pr16_11_2ok
  | 17 => exact pr17_11_2ok
  | 18 => exact pr18_11_2ok
  | 19 => exact pr19_11_2ok
  | 20 => exact pr20_11_2ok
  | 21 => exact pr21_11_2ok
  | 22 => exact pr22_11_2ok
  | 23 => exact pr23_11_2ok
  | 24 => exact pr24_11_2ok
  | 25 => exact pr25_11_2ok
  | 26 => exact pr26_11_2ok
  | 27 => exact pr27_11_2ok
  | 28 => exact pr28_11_2ok
  | 29 => exact pr29_11_2ok
  | 30 => exact pr30_11_2ok
  | 31 => exact pr31_11_2ok
  | 32 => exact pr32_11_2ok
  | 33 => exact pr33_11_2ok
  | 34 => exact pr34_11_2ok
  | 35 => exact pr35_11_2ok
  | 36 => exact pr36_11_2ok
  | 37 => exact pr37_11_2ok
  | 38 => exact pr38_11_2ok
  | 39 => exact pr39_11_2ok
  | 40 => exact pr40_11_2ok
  | 41 => exact pr41_11_2ok
  | 42 => exact pr42_11_2ok
  | 43 => exact pr43_11_2ok
  | 44 => exact pr44_11_2ok
  | 45 => exact pr45_11_2ok
  | 46 => exact pr46_11_2ok
  | 47 => exact pr47_11_2ok
  | 48 => exact pr48_11_2ok
  | 49 => exact pr49_11_2ok
  | 50 => exact pr50_11_2ok
  | 51 => exact pr51_11_2ok
  | 52 => exact pr52_11_2ok
  | 53 => exact pr53_11_2ok
  | 54 => exact pr54_11_2ok
  | 55 => exact pr55_11_2ok
  | 56 => exact pr56_11_2ok
  | 57 => exact pr57_11_2ok
  | 58 => exact pr58_11_2ok
  | 59 => exact pr59_11_2ok
  | 60 => exact pr60_11_2ok
  | _ + 61 => omega

end
end Koala7049
