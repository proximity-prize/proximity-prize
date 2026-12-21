import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr7_11_4 : Nat → Ticket 7 11 4
  | 0 => entry 543 c431_112_54 c424_101_50
  | 1 => entry 4994 c431_112_54 c424_101_50
  | 2 => entry 7876 c380_112_54 c373_101_50
  | _ => entry 8931 c311_112_54 c304_101_50
private def pr7_11_4i : List AQInterval := [⟨0, 342, 4, 889358, 1538282, 72658722550, 70015334920, 0⟩, ⟨1, 347, 4, 1538283, 2239827, 0, 0, 0⟩, ⟨2, 312, 3, 2239828, 3826529, 181535455650, 179840297250, 0⟩, ⟨3, 228, 0, 3826530, 8400000, 0, 0, 0⟩]
private theorem pr7_11_4ok : Graded 7 11 4 :=
  ⟨4, pr7_11_4, pr7_11_4i, by decide +kernel⟩

private def pr8_11_4 : Nat → Ticket 8 11 4
  | 0 => entry 543 c431_112_54 c423_101_50
  | 1 => entry 4994 c431_112_54 c423_101_50
  | 2 => entry 7619 c364_112_54 c356_101_50
  | _ => entry 8931 c311_112_54 c303_101_50
private def pr8_11_4i : List AQInterval := [⟨0, 345, 4, 1020429, 1667381, 40839735530, 38217537380, 0⟩, ⟨1, 350, 4, 1667382, 2342877, 0, 0, 0⟩, ⟨2, 303, 3, 2342878, 3837853, 163153843301, 161534967029, 0⟩, ⟨3, 228, 0, 3837854, 8400000, 0, 0, 0⟩]
private theorem pr8_11_4ok : Graded 8 11 4 :=
  ⟨4, pr8_11_4, pr8_11_4i, by decide +kernel⟩

private def pr9_11_4 : Nat → Ticket 9 11 4
  | 0 => entry 543 c431_112_54 c422_101_50
  | 1 => entry 4695 c398_112_54 c389_101_50
  | 2 => entry 7619 c364_112_54 c355_101_50
  | _ => entry 8931 c311_112_54 c302_101_50
private def pr9_11_4i : List AQInterval := [⟨0, 348, 4, 1151500, 1792335, 9020748510, 6419739840, 0⟩, ⟨1, 329, 4, 1792336, 2368840, 0, 0, 0⟩, ⟨2, 303, 3, 2368841, 3789636, 163153843301, 161534967029, 0⟩, ⟨3, 228, 0, 3789637, 8400000, 0, 0, 0⟩]
private theorem pr9_11_4ok : Graded 9 11 4 :=
  ⟨4, pr9_11_4, pr9_11_4i, by decide +kernel⟩

private def pr10_11_4 : Nat → Ticket 10 11 4
  | 0 => entry 543 c431_112_54 c421_101_50
  | 1 => entry 4994 c431_112_54 c421_101_50
  | 2 => entry 7619 c364_112_54 c354_101_50
  | _ => entry 8931 c311_112_54 c301_101_50
private def pr10_11_4i : List AQInterval := [⟨0, 351, 4, 1282571, 1917273, 10994709570, 8361916680, 0⟩, ⟨1, 355, 4, 1917274, 2493340, 0, 0, 0⟩, ⟨2, 305, 3, 2493341, 3924992, 136138253021, 134536328333, 0⟩, ⟨3, 228, 0, 3924993, 8400000, 0, 0, 0⟩]
private theorem pr10_11_4ok : Graded 10 11 4 :=
  ⟨4, pr10_11_4, pr10_11_4i, by decide +kernel⟩

private def pr11_11_4 : Nat → Ticket 11 11 4
  | 0 => entry 543 c431_112_54 c420_101_50
  | 1 => entry 4994 c431_112_54 c420_101_50
  | 2 => entry 7076 c330_112_54 c319_101_50
  | _ => entry 6766 c311_112_54 c300_101_50
private def pr11_11_4i : List AQInterval := [⟨0, 354, 4, 1413642, 2033571, 0, 0, 0⟩, ⟨1, 358, 4, 2033572, 2578110, 0, 0, 0⟩, ⟨2, 282, 3, 2578111, 3837123, 90503827586, 89096846114, 0⟩, ⟨3, 229, 0, 3837124, 8400000, 981444600000, 981110908836, 0⟩]
private theorem pr11_11_4ok : Graded 11 11 4 :=
  ⟨4, pr11_11_4, pr11_11_4i, by decide +kernel⟩

private def pr12_11_4 : Nat → Ticket 12 11 4
  | 0 => entry 543 c431_112_54 c419_101_50
  | 1 => entry 4994 c431_112_54 c419_101_50
  | 2 => entry 5967 c380_112_54 c368_101_50
  | _ => entry 8931 c311_112_54 c299_101_50
private def pr12_11_4i : List AQInterval := [⟨0, 357, 4, 1544713, 2142889, 0, 0, 0⟩, ⟨1, 360, 4, 2142890, 2621854, 0, 0, 0⟩, ⟨2, 320, 3, 2621855, 3814728, 166887856986, 165158795418, 0⟩, ⟨3, 226, 0, 3814729, 8400000, 962811450000, 962484094107, 0⟩]
private theorem pr12_11_4ok : Graded 12 11 4 :=
  ⟨4, pr12_11_4, pr12_11_4i, by decide +kernel⟩

private def pr13_11_4 : Nat → Ticket 13 11 4
  | 0 => entry 543 c431_112_54 c418_101_50
  | 1 => entry 3784 c431_112_54 c418_101_50
  | 2 => entry 6197 c398_112_54 c385_101_50
  | 3 => entry 8931 c311_112_54 c298_101_50
  | _ => entry 6697 c398_112_54 c385_101_50
private def pr13_11_4i : List AQInterval := [⟨0, 360, 4, 1675784, 2244490, 0, 0, 0⟩, ⟨1, 364, 4, 2244491, 2623687, 0, 0, 0⟩, ⟨4, 331, 3, 2623688, 3714643, 220514720685, 218658522237, 0⟩, ⟨3, 243, 1, 3714644, 8400000, 623050258949, 622406121928, 0⟩]
private theorem pr13_11_4ok : Graded 13 11 4 :=
  ⟨5, pr13_11_4, pr13_11_4i, by decide +kernel⟩

private def pr14_11_4 : Nat → Ticket 14 11 4
  | 0 => entry 578 c450_128_63 c436_117_59
  | 1 => entry 3912 c434_128_63 c420_117_59
  | 2 => entry 6815 c434_128_63 c420_117_59
  | 3 => entry 8217 c385_128_63 c371_117_59
  | _ => entry 13504 c356_128_63 c342_117_59
private def pr14_11_4i : List AQInterval := [⟨0, 377, 4, 1806855, 2326917, 256439230580, 252741022326, 0⟩, ⟨1, 368, 4, 2326918, 2903619, 42227752721, 38939667971, 0⟩, ⟨2, 379, 4, 2903620, 3733105, 0, 0, 0⟩, ⟨3, 318, 2, 3733106, 6588373, 610857247451, 609249267941, 0⟩, ⟨4, 262, 0, 6588374, 8400000, 0, 0, 0⟩]
private theorem pr14_11_4ok : Graded 14 11 4 :=
  ⟨5, pr14_11_4, pr14_11_4i, by decide +kernel⟩

private def pr15_11_4 : Nat → Ticket 15 11 4
  | 0 => entry 585 c450_135_66 c435_124_62
  | 1 => entry 3092 c450_135_66 c435_124_62
  | 2 => entry 5163 c427_135_66 c412_124_62
  | 3 => entry 7109 c450_135_66 c435_124_62
  | 4 => entry 8363 c387_135_66 c372_124_62
  | _ => entry 7804 c450_135_66 c435_124_62
private def pr15_11_4i : List AQInterval := [⟨0, 391, 5, 1937926, 2244219, 0, 0, 0⟩, ⟨1, 391, 5, 2244220, 2306129, 0, 0, 0⟩, ⟨5, 367, 4, 2306130, 2541538, 254147885041, 250374120151, 0⟩, ⟨2, 366, 4, 2541539, 3170034, 81545329113, 78025262703, 0⟩, ⟨3, 397, 4, 3170035, 4141038, 0, 0, 0⟩, ⟨4, 302, 1, 4141039, 8400000, 1281258959280, 1280031745617, 0⟩]
private theorem pr15_11_4ok : Graded 15 11 4 :=
  ⟨6, pr15_11_4, pr15_11_4i, by decide +kernel⟩

private def pr16_11_4 : Nat → Ticket 16 11 4
  | 0 => entry 578 c450_128_63 c434_117_59
  | 1 => entry 5163 c434_128_63 c418_117_59
  | 2 => entry 6138 c378_128_63 c362_117_59
  | 3 => entry 7751 c356_128_63 c340_117_59
  | _ => entry 6188 c378_128_63 c362_117_59
private def pr16_11_4i : List AQInterval := [⟨0, 383, 4, 2068997, 2632549, 169195514250, 165553872000, 0⟩, ⟨1, 373, 4, 2632550, 3247978, 0, 0, 0⟩, ⟨4, 326, 3, 3247979, 4290896, 250110266052, 247960653231, 0⟩, ⟨3, 281, 1, 4290897, 8400000, 1005940182194, 1004944735260, 0⟩]
private theorem pr16_11_4ok : Graded 16 11 4 :=
  ⟨5, pr16_11_4, pr16_11_4i, by decide +kernel⟩

private def pr17_11_4 : Nat → Ticket 17 11 4
  | 0 => entry 578 c450_128_63 c433_117_59
  | 1 => entry 5163 c434_128_63 c417_117_59
  | 2 => entry 6225 c385_128_63 c368_117_59
  | 3 => entry 7751 c356_128_63 c339_117_59
  | _ => entry 6725 c385_128_63 c368_117_59
private def pr17_11_4i : List AQInterval := [⟨0, 386, 4, 2200068, 2771279, 125610081103, 121996723453, 0⟩, ⟨1, 376, 4, 2771280, 3353791, 0, 0, 0⟩, ⟨4, 334, 3, 3353792, 4480750, 278434714867, 276194624085, 0⟩, ⟨3, 283, 1, 4480751, 8400000, 972776982194, 971792810748, 0⟩]
private theorem pr17_11_4ok : Graded 17 11 4 :=
  ⟨5, pr17_11_4, pr17_11_4i, by decide +kernel⟩

private def pr18_11_4 : Nat → Ticket 18 11 4
  | 0 => entry 578 c450_128_63 c432_117_59
  | 1 => entry 5163 c434_128_63 c416_117_59
  | 2 => entry 6225 c385_128_63 c367_117_59
  | 3 => entry 10231 c356_128_63 c338_117_59
  | _ => entry 6425 c385_128_63 c367_117_59
private def pr18_11_4i : List AQInterval := [⟨0, 389, 4, 2331139, 2903921, 82048147966, 78463074916, 0⟩, ⟨1, 379, 4, 2903922, 3451776, 0, 0, 0⟩, ⟨4, 336, 3, 3451777, 4617732, 241271827349, 239054345070, 0⟩, ⟨3, 283, 1, 4617733, 8400000, 972664182194, 971680049100, 0⟩]
private theorem pr18_11_4ok : Graded 18 11 4 :=
  ⟨5, pr18_11_4, pr18_11_4i, by decide +kernel⟩

private def pr19_11_4 : Nat → Ticket 19 11 4
  | 0 => entry 578 c450_128_63 c431_117_59
  | 1 => entry 5163 c434_128_63 c415_117_59
  | 2 => entry 6355 c396_128_63 c377_117_59
  | 3 => entry 10231 c356_128_63 c337_117_59
  | _ => entry 6555 c396_128_63 c377_117_59
private def pr19_11_4i : List AQInterval := [⟨0, 392, 4, 2462210, 3032663, 38507364839, 34950576389, 0⟩, ⟨1, 382, 4, 3032664, 3542824, 0, 0, 0⟩, ⟨4, 345, 3, 3542825, 4728696, 227456100632, 225182018792, 0⟩, ⟨3, 283, 1, 4728697, 8400000, 949063136263, 948090278657, 0⟩]
private theorem pr19_11_4ok : Graded 19 11 4 :=
  ⟨5, pr19_11_4, pr19_11_4i, by decide +kernel⟩

private def pr20_11_4 : Nat → Ticket 20 11 4
  | 0 => entry 582 c450_132_66 c430_121_62
  | 1 => entry 4055 c450_132_66 c430_121_62
  | 2 => entry 6313 c389_132_66 c369_121_62
  | _ => entry 10798 c379_132_66 c359_121_62
private def pr20_11_4i : List AQInterval := [⟨0, 394, 4, 2593281, 3106983, 100420186890, 96620267534, 0⟩, ⟨1, 397, 4, 3106984, 3631214, 0, 0, 0⟩, ⟨3, 333, 3, 3631215, 4726592, 276101078723, 273792953091, 0⟩, ⟨3, 326, 2, 4726593, 8400000, 445522959709, 443941037986, 0⟩]
private theorem pr20_11_4ok : Graded 20 11 4 :=
  ⟨4, pr20_11_4, pr20_11_4i, by decide +kernel⟩

private def pr21_11_4 : Nat → Ticket 21 11 4
  | 0 => entry 582 c450_132_66 c429_121_62
  | 1 => entry 4055 c450_132_66 c429_121_62
  | 2 => entry 6313 c389_132_66 c368_121_62
  | 3 => entry 8181 c379_132_66 c358_121_62
  | _ => entry 13918 c367_132_66 c346_121_62
private def pr21_11_4i : List AQInterval := [⟨0, 397, 4, 2724352, 3238110, 53575304765, 49805594800, 0⟩, ⟨1, 399, 4, 3238111, 3691123, 0, 0, 0⟩, ⟨3, 334, 3, 3691124, 4756124, 280074915607, 277754959182, 0⟩, ⟨4, 318, 2, 4756125, 7767753, 557077462354, 555459726255, 0⟩, ⟨4, 270, 0, 7767754, 8400000, 0, 0, 0⟩]
private theorem pr21_11_4ok : Graded 21 11 4 :=
  ⟨5, pr21_11_4, pr21_11_4i, by decide +kernel⟩

private def pr22_11_4 : Nat → Ticket 22 11 4
  | 0 => entry 578 c450_128_63 c428_117_59
  | 1 => entry 4024 c450_128_63 c428_117_59
  | 2 => entry 6225 c385_128_63 c363_117_59
  | 3 => entry 7751 c356_128_63 c334_117_59
  | 4 => entry 13504 c356_128_63 c334_117_59
  | _ => entry 6725 c385_128_63 c363_117_59
private def pr22_11_4i : List AQInterval := [⟨0, 400, 4, 2855423, 3340576, 0, 0, 0⟩, ⟨1, 402, 4, 3340577, 3696007, 0, 0, 0⟩, ⟨5, 339, 3, 3696008, 4762983, 207760827348, 205554738810, 0⟩, ⟨4, 310, 2, 4762984, 7467062, 469638818457, 468175537847, 0⟩, ⟨4, 262, 0, 7467063, 8400000, 0, 0, 0⟩]
private theorem pr22_11_4ok : Graded 22 11 4 :=
  ⟨6, pr22_11_4, pr22_11_4i, by decide +kernel⟩

private def pr23_11_4 : Nat → Ticket 23 11 4
  | 0 => entry 586 c450_136_64 c427_125_60
  | 1 => entry 4084 c450_136_64 c427_125_60
  | 2 => entry 5390 c450_136_64 c427_125_60
  | 3 => entry 7114 c450_136_64 c427_125_60
  | _ => entry 9390 c450_136_64 c427_125_60
private def pr23_11_4i : List AQInterval := [⟨0, 403, 4, 2986494, 3482740, 93407537731, 89410924550, 0⟩, ⟨1, 405, 4, 3482741, 3961777, 0, 0, 0⟩, ⟨2, 416, 4, 3961778, 4501623, 0, 0, 0⟩, ⟨4, 402, 3, 4501624, 6098716, 377138427734, 374076058886, 0⟩, ⟨4, 331, 0, 6098717, 8400000, 0, 0, 0⟩]
private theorem pr23_11_4ok : Graded 23 11 4 :=
  ⟨5, pr23_11_4, pr23_11_4i, by decide +kernel⟩

private def pr24_11_4 : Nat → Ticket 24 11 4
  | 0 => entry 586 c450_136_64 c426_125_60
  | 1 => entry 4084 c450_136_64 c426_125_60
  | 2 => entry 5390 c450_136_64 c426_125_60
  | 3 => entry 7114 c450_136_64 c426_125_60
  | _ => entry 9390 c450_136_64 c426_125_60
private def pr24_11_4i : List AQInterval := [⟨0, 406, 4, 3117565, 3615841, 43176306540, 39211800375, 0⟩, ⟨1, 408, 4, 3615842, 4058446, 0, 0, 0⟩, ⟨2, 418, 4, 4058447, 4534136, 0, 0, 0⟩, ⟨4, 402, 3, 4534137, 6083663, 377138427734, 374076058886, 0⟩, ⟨4, 332, 0, 6083664, 8400000, 2237550150000, 2236789382949, 0⟩]
private theorem pr24_11_4ok : Graded 24 11 4 :=
  ⟨5, pr24_11_4, pr24_11_4i, by decide +kernel⟩

private def pr25_11_4 : Nat → Ticket 25 11 4
  | 0 => entry 586 c450_136_64 c425_125_60
  | 1 => entry 4084 c450_136_64 c425_125_60
  | 2 => entry 5390 c450_136_64 c425_125_60
  | 3 => entry 7114 c450_136_64 c425_125_60
  | _ => entry 9390 c450_136_64 c425_125_60
private def pr25_11_4i : List AQInterval := [⟨0, 409, 4, 3248636, 3738710, 0, 0, 0⟩, ⟨1, 410, 4, 3738711, 4109796, 0, 0, 0⟩, ⟨2, 419, 4, 4109797, 4529296, 0, 0, 0⟩, ⟨4, 401, 3, 4529297, 5988160, 372562991891, 369513490139, 0⟩, ⟨4, 362, 1, 5988161, 8400000, 1499054361780, 1497555345096, 0⟩]
private theorem pr25_11_4ok : Graded 25 11 4 :=
  ⟨5, pr25_11_4, pr25_11_4i, by decide +kernel⟩

private def pr26_11_4 : Nat → Ticket 26 11 4
  | 0 => entry 466 c354_112_54 c328_101_50
  | 1 => entry 4695 c398_112_54 c372_101_50
  | 2 => entry 6766 c311_112_54 c285_101_50
  | 3 => entry 8931 c311_112_54 c285_101_50
  | _ => entry 966 c354_112_54 c328_101_50
private def pr26_11_4i : List AQInterval := [⟨4, 321, 3, 3379707, 3823961, 77021586627, 75386712777, 0⟩, ⟨1, 352, 3, 3823962, 4511217, 14929699891, 13166735155, 0⟩, ⟨2, 271, 2, 4511218, 6221220, 143172709054, 142292314125, 0⟩, ⟨3, 229, 0, 6221221, 8400000, 900332000000, 900025887120, 0⟩]
private theorem pr26_11_4ok : Graded 26 11 4 :=
  ⟨5, pr26_11_4, pr26_11_4i, by decide +kernel⟩

private def pr27_11_4 : Nat → Ticket 27 11 4
  | 0 => entry 466 c354_112_54 c327_101_50
  | 1 => entry 4695 c398_112_54 c371_101_50
  | 2 => entry 6766 c311_112_54 c284_101_50
  | _ => entry 8931 c311_112_54 c284_101_50
private def pr27_11_4i : List AQInterval := [⟨0, 325, 3, 3510778, 3975357, 54231277145, 52596575879, 0⟩, ⟨1, 354, 3, 3975358, 4596460, 0, 0, 0⟩, ⟨3, 274, 2, 4596461, 6369861, 205837764761, 204900673591, 0⟩, ⟨3, 229, 0, 6369862, 8400000, 894099800000, 893795806068, 0⟩]
private theorem pr27_11_4ok : Graded 27 11 4 :=
  ⟨4, pr27_11_4, pr27_11_4i, by decide +kernel⟩

private def pr28_11_4 : Nat → Ticket 28 11 4
  | 0 => entry 466 c354_112_54 c326_101_50
  | 1 => entry 4695 c398_112_54 c370_101_50
  | 2 => entry 6766 c311_112_54 c283_101_50
  | _ => entry 8931 c311_112_54 c283_101_50
private def pr28_11_4i : List AQInterval := [⟨0, 328, 3, 3641849, 4144730, 29302477145, 27676251671, 0⟩, ⟨1, 357, 3, 4144731, 4733917, 0, 0, 0⟩, ⟨3, 276, 2, 4733918, 6651963, 187141164761, 186210430435, 0⟩, ⟨3, 229, 0, 6651964, 8400000, 881687100000, 881387326386, 0⟩]
private theorem pr28_11_4ok : Graded 28 11 4 :=
  ⟨4, pr28_11_4, pr28_11_4i, by decide +kernel⟩

private def pr29_11_4 : Nat → Ticket 29 11 4
  | 0 => entry 476 c364_112_54 c335_101_50
  | 1 => entry 4695 c398_112_54 c369_101_50
  | 2 => entry 6766 c311_112_54 c282_101_50
  | _ => entry 8931 c311_112_54 c282_101_50
private def pr29_11_4i : List AQInterval := [⟨0, 336, 3, 3772920, 4255006, 14175477415, 12514660833, 0⟩, ⟨1, 359, 3, 4255007, 4805035, 0, 0, 0⟩, ⟨3, 276, 2, 4805036, 6699642, 186821564761, 185890939099, 0⟩, ⟨3, 229, 0, 6699643, 8400000, 881635400000, 881335643964, 0⟩]
private theorem pr29_11_4ok : Graded 29 11 4 :=
  ⟨4, pr29_11_4, pr29_11_4i, by decide +kernel⟩

private def pr30_11_4 : Nat → Ticket 30 11 4
  | 0 => entry 492 c380_112_54 c350_101_50
  | 1 => entry 4695 c398_112_54 c368_101_50
  | 2 => entry 5126 c311_112_54 c281_101_50
  | 3 => entry 6766 c311_112_54 c281_101_50
  | _ => entry 1992 c380_112_54 c350_101_50
private def pr30_11_4i : List AQInterval := [⟨4, 349, 3, 3903991, 4361217, 40375500451, 38604331583, 0⟩, ⟨1, 361, 3, 4361218, 4867965, 0, 0, 0⟩, ⟨3, 278, 2, 4867966, 6360833, 168124964761, 167200695943, 0⟩, ⟨3, 263, 1, 6360834, 8400000, 461193993355, 460592427853, 0⟩]
private theorem pr30_11_4ok : Graded 30 11 4 :=
  ⟨5, pr30_11_4, pr30_11_4i, by decide +kernel⟩

private def pr31_11_4 : Nat → Ticket 31 11 4
  | 0 => entry 492 c380_112_54 c349_101_50
  | 1 => entry 4695 c398_112_54 c367_101_50
  | 2 => entry 5126 c311_112_54 c280_101_50
  | 3 => entry 8931 c311_112_54 c280_101_50
  | _ => entry 992 c380_112_54 c349_101_50
private def pr31_11_4i : List AQInterval := [⟨4, 351, 3, 4035062, 4453275, 13338760080, 11584478077, 0⟩, ⟨1, 362, 3, 4453276, 4869999, 0, 0, 0⟩, ⟨3, 277, 2, 4870000, 6200649, 164191071043, 163273159069, 0⟩, ⟨3, 257, 1, 6200650, 8400000, 448320708949, 447735979975, 0⟩]
private theorem pr31_11_4ok : Graded 31 11 4 :=
  ⟨5, pr31_11_4, pr31_11_4i, by decide +kernel⟩

private def pr32_11_4 : Nat → Ticket 32 11 4
  | 0 => entry 492 c380_112_54 c348_101_50
  | 1 => entry 4695 c398_112_54 c366_101_50
  | 2 => entry 5126 c311_112_54 c279_101_50
  | 3 => entry 8931 c311_112_54 c279_101_50
  | 4 => entry 992 c380_112_54 c348_101_50
  | _ => entry 4895 c398_112_54 c366_101_50
private def pr32_11_4i : List AQInterval := [⟨4, 353, 3, 4166133, 4513757, 0, 0, 0⟩, ⟨1, 363, 3, 4513758, 4857991, 0, 0, 0⟩, ⟨5, 369, 3, 4857992, 5130543, 0, 0, 0⟩, ⟨3, 282, 2, 5130544, 6811493, 156210452249, 155280237273, 0⟩, ⟨3, 267, 1, 6811494, 8400000, 429003690265, 428410600555, 0⟩]
private theorem pr32_11_4ok : Graded 32 11 4 :=
  ⟨6, pr32_11_4, pr32_11_4i, by decide +kernel⟩

private def pr33_11_4 : Nat → Ticket 33 11 4
  | 0 => entry 495 c367_128_63 c334_117_59
  | 1 => entry 4815 c396_128_63 c363_117_59
  | 2 => entry 6815 c434_128_63 c401_117_59
  | 3 => entry 7751 c356_128_63 c323_117_59
  | _ => entry 1995 c367_128_63 c334_117_59
private def pr33_11_4i : List AQInterval := [⟨4, 343, 3, 4297204, 4762157, 87497295024, 85386169234, 0⟩, ⟨1, 366, 3, 4762158, 5506443, 0, 0, 0⟩, ⟨2, 407, 3, 5506444, 6665150, 0, 0, 0⟩, ⟨3, 336, 2, 6665151, 8400000, 0, 0, 0⟩]
private theorem pr33_11_4ok : Graded 33 11 4 :=
  ⟨5, pr33_11_4, pr33_11_4i, by decide +kernel⟩

private def pr34_11_4 : Nat → Ticket 34 11 4
  | 0 => entry 495 c367_128_63 c333_117_59
  | 1 => entry 5006 c416_128_63 c382_117_59
  | 2 => entry 5872 c356_128_63 c322_117_59
  | _ => entry 10231 c356_128_63 c322_117_59
private def pr34_11_4i : List AQInterval := [⟨2, 341, 3, 4428275, 4993017, 75878926392, 73796813890, 0⟩, ⟨1, 385, 3, 4993018, 5823930, 0, 0, 0⟩, ⟨3, 323, 2, 5823931, 8030762, 322907160329, 321487274208, 0⟩, ⟨3, 262, 0, 8030763, 8400000, 0, 0, 0⟩]
private theorem pr34_11_4ok : Graded 34 11 4 :=
  ⟨4, pr34_11_4, pr34_11_4i, by decide +kernel⟩

private def pr35_11_4 : Nat → Ticket 35 11 4
  | 0 => entry 510 c375_135_66 c340_124_62
  | 1 => entry 3845 c417_135_66 c382_124_62
  | 2 => entry 7109 c450_135_66 c415_124_62
  | 3 => entry 10797 c375_135_66 c340_124_62
  | _ => entry 6333 c375_135_66 c340_124_62
private def pr35_11_4i : List AQInterval := [⟨0, 353, 3, 4559346, 4830169, 139032461474, 136637307164, 0⟩, ⟨4, 344, 3, 4830170, 5018759, 54813324100, 52576742526, 0⟩, ⟨1, 387, 3, 5018760, 5786322, 38050335566, 35469063794, 0⟩, ⟨2, 423, 3, 5786323, 7104820, 0, 0, 0⟩, ⟨3, 311, 1, 7104821, 8400000, 929950442886, 928869525324, 0⟩]
private theorem pr35_11_4ok : Graded 35 11 4 :=
  ⟨5, pr35_11_4, pr35_11_4i, by decide +kernel⟩

private def pr36_11_4 : Nat → Ticket 36 11 4
  | 0 => entry 513 c385_128_63 c349_117_59
  | 1 => entry 5163 c434_128_63 c398_117_59
  | _ => entry 5872 c356_128_63 c320_117_59
private def pr36_11_4i : List AQInterval := [⟨0, 368, 3, 4690417, 5290667, 43906941312, 41647869486, 0⟩, ⟨1, 403, 3, 5290668, 6099163, 0, 0, 0⟩, ⟨2, 328, 2, 6099164, 8400000, 172394401166, 171058317361, 0⟩]
private theorem pr36_11_4ok : Graded 36 11 4 :=
  ⟨3, pr36_11_4, pr36_11_4i, by decide +kernel⟩

private def pr37_11_4 : Nat → Ticket 37 11 4
  | 0 => entry 510 c375_135_66 c338_124_62
  | 1 => entry 5163 c427_135_66 c390_124_62
  | _ => entry 4695 c375_135_66 c338_124_62
private def pr37_11_4i : List AQInterval := [⟨0, 362, 3, 4821488, 5456854, 29137061475, 26779271600, 0⟩, ⟨1, 401, 3, 5456855, 6384690, 0, 0, 0⟩, ⟨2, 346, 2, 6384691, 8400000, 321360590287, 319725465551, 0⟩]
private theorem pr37_11_4ok : Graded 37 11 4 :=
  ⟨3, pr37_11_4, pr37_11_4i, by decide +kernel⟩

private def pr38_11_4 : Nat → Ticket 38 11 4
  | 0 => entry 529 c397_132_66 c359_121_62
  | 1 => entry 5326 c447_132_66 c409_121_62
  | _ => entry 4585 c367_132_66 c329_121_62
private def pr38_11_4i : List AQInterval := [⟨0, 383, 3, 4952559, 5625940, 85346532202, 82826391920, 0⟩, ⟨1, 418, 3, 5625941, 6487863, 0, 0, 0⟩, ⟨2, 343, 2, 6487864, 8400000, 278947886510, 277404064303, 0⟩]
private theorem pr38_11_4ok : Graded 38 11 4 :=
  ⟨3, pr38_11_4, pr38_11_4i, by decide +kernel⟩

private def pr39_11_4 : Nat → Ticket 39 11 4
  | 0 => entry 529 c397_132_66 c358_121_62
  | 1 => entry 5326 c447_132_66 c408_121_62
  | _ => entry 4585 c367_132_66 c328_121_62
private def pr39_11_4i : List AQInterval := [⟨0, 383, 3, 5083630, 5733804, 0, 0, 0⟩, ⟨1, 420, 3, 5733805, 6565781, 0, 0, 0⟩, ⟨2, 344, 2, 6565782, 8400000, 284002727940, 282450339654, 0⟩]
private theorem pr39_11_4ok : Graded 39 11 4 :=
  ⟨3, pr39_11_4, pr39_11_4i, by decide +kernel⟩

private def pr40_11_4 : Nat → Ticket 40 11 4
  | 0 => entry 541 c406_135_66 c366_124_62
  | 1 => entry 4081 c450_135_66 c410_124_62
  | _ => entry 4695 c375_135_66 c335_124_62
private def pr40_11_4i : List AQInterval := [⟨0, 392, 3, 5214701, 5882007, 56516569615, 53876325251, 0⟩, ⟨1, 427, 3, 5882008, 6693317, 6997041211, 4111237780, 0⟩, ⟨2, 351, 2, 6693318, 8400000, 349934195430, 348253515709, 0⟩]
private theorem pr40_11_4ok : Graded 40 11 4 :=
  ⟨3, pr40_11_4, pr40_11_4i, by decide +kernel⟩

private def pr41_11_4 : Nat → Ticket 41 11 4
  | 0 => entry 552 c417_135_66 c376_124_62
  | 1 => entry 4081 c450_135_66 c409_124_62
  | _ => entry 3557 c375_135_66 c334_124_62
private def pr41_11_4i : List AQInterval := [⟨0, 401, 3, 5345772, 5987524, 45619533160, 42913916214, 0⟩, ⟨1, 428, 3, 5987525, 6718664, 0, 0, 0⟩, ⟨2, 352, 2, 6718665, 8400000, 315896804355, 314234827626, 0⟩]
private theorem pr41_11_4ok : Graded 41 11 4 :=
  ⟨3, pr41_11_4, pr41_11_4i, by decide +kernel⟩

private def pr42_11_4 : Nat → Ticket 42 11 4
  | 0 => entry 540 c408_132_66 c366_121_62
  | 1 => entry 5326 c447_132_66 c405_121_62
  | _ => entry 3474 c367_132_66 c325_121_62
private def pr42_11_4i : List AQInterval := [⟨0, 397, 3, 5476843, 6018172, 0, 0, 0⟩, ⟨1, 424, 3, 6018173, 6667604, 0, 0, 0⟩, ⟨2, 345, 2, 6667605, 8400000, 212734303718, 211226743327, 0⟩]
private theorem pr42_11_4ok : Graded 42 11 4 :=
  ⟨3, pr42_11_4, pr42_11_4i, by decide +kernel⟩

private def pr43_11_4 : Nat → Ticket 43 11 4
  | 0 => entry 568 c432_136_64 c389_125_60
  | 1 => entry 5328 c356_112_54 c313_101_50
  | 2 => entry 6468 c432_136_64 c389_125_60
  | _ => entry 5828 c356_112_54 c313_101_50
private def pr43_11_4i : List AQInterval := [⟨2, 416, 3, 5607914, 6221965, 128475587586, 125545585872, 0⟩, ⟨3, 326, 2, 6221966, 7704656, 101025218352, 99966831791, 0⟩, ⟨2, 402, 2, 7704657, 8400000, 428632952177, 426611305598, 0⟩]
private theorem pr43_11_4ok : Graded 43 11 4 :=
  ⟨4, pr43_11_4, pr43_11_4i, by decide +kernel⟩

private def pr44_11_4 : Nat → Ticket 44 11 4
  | 0 => entry 423 c311_112_54 c267_101_50
  | 1 => entry 5772 c364_112_54 c320_101_50
  | _ => entry 1923 c311_112_54 c267_101_50
private def pr44_11_4i : List AQInterval := [⟨2, 297, 2, 5738985, 6637196, 97173709069, 96229065751, 0⟩, ⟨1, 337, 2, 6637197, 8400000, 36400198772, 35348141090, 0⟩]
private theorem pr44_11_4ok : Graded 44 11 4 :=
  ⟨3, pr44_11_4, pr44_11_4i, by decide +kernel⟩

private def pr45_11_4 : Nat → Ticket 45 11 4
  | 0 => entry 423 c311_112_54 c266_101_50
  | _ => entry 5441 c337_112_54 c292_101_50
private def pr45_11_4i : List AQInterval := [⟨0, 299, 2, 5870056, 6841605, 55089921301, 54169359843, 0⟩, ⟨1, 320, 2, 6841606, 8400000, 0, 0, 0⟩]
private theorem pr45_11_4ok : Graded 45 11 4 :=
  ⟨2, pr45_11_4, pr45_11_4i, by decide +kernel⟩

private def pr46_11_4 : Nat → Ticket 46 11 4
  | 0 => entry 423 c311_112_54 c265_101_50
  | _ => entry 5361 c330_112_54 c284_101_50
private def pr46_11_4i : List AQInterval := [⟨0, 302, 2, 6001127, 7049601, 39450665175, 38530525589, 0⟩, ⟨1, 318, 2, 7049602, 8400000, 0, 0, 0⟩]
private theorem pr46_11_4ok : Graded 46 11 4 :=
  ⟨2, pr46_11_4, pr46_11_4i, by decide +kernel⟩

private def pr47_11_4 : Nat → Ticket 47 11 4
  | 0 => entry 433 c321_112_54 c274_101_50
  | _ => entry 4062 c330_112_54 c283_101_50
private def pr47_11_4i : List AQInterval := [⟨1, 309, 2, 6132198, 7162042, 90682954031, 89696542189, 0⟩, ⟨1, 321, 2, 7162043, 8400000, 0, 0, 0⟩]
private theorem pr47_11_4ok : Graded 47 11 4 :=
  ⟨2, pr47_11_4, pr47_11_4i, by decide +kernel⟩

private def pr48_11_4 : Nat → Ticket 48 11 4
  | 0 => entry 433 c321_112_54 c273_101_50
  | _ => entry 6766 c311_112_54 c263_101_50
private def pr48_11_4i : List AQInterval := [⟨0, 311, 2, 6263269, 7311100, 20989031121, 20047959333, 0⟩, ⟨1, 304, 2, 7311101, 8400000, 0, 0, 0⟩]
private theorem pr48_11_4ok : Graded 48 11 4 :=
  ⟨2, pr48_11_4, pr48_11_4i, by decide +kernel⟩

private def pr49_11_4 : Nat → Ticket 49 11 4
  | 0 => entry 2554 c356_128_63 c307_117_59
  | _ => entry 4054 c356_128_63 c307_117_59
private def pr49_11_4i : List AQInterval := [⟨1, 328, 2, 6394340, 7212731, 232279418457, 230896840043, 0⟩, ⟨0, 342, 2, 7212732, 8400000, 0, 0, 0⟩]
private theorem pr49_11_4ok : Graded 49 11 4 :=
  ⟨2, pr49_11_4, pr49_11_4i, by decide +kernel⟩

private def pr50_11_4 : Nat → Ticket 50 11 4
  | _ => entry 2554 c356_128_63 c306_117_59
private def pr50_11_4i : List AQInterval := [⟨0, 331, 2, 6525411, 7535074, 145594992961, 144261465157, 0⟩, ⟨0, 346, 2, 7535075, 8400000, 0, 0, 0⟩]
private theorem pr50_11_4ok : Graded 50 11 4 :=
  ⟨1, pr50_11_4, pr50_11_4i, by decide +kernel⟩

private def pr51_11_4 : Nat → Ticket 51 11 4
  | _ => entry 2632 c367_132_66 c316_121_62
private def pr51_11_4i : List AQInterval := [⟨0, 340, 2, 6656482, 7627421, 214193679691, 212706375548, 0⟩, ⟨0, 355, 2, 7627422, 8400000, 0, 0, 0⟩]
private theorem pr51_11_4ok : Graded 51 11 4 :=
  ⟨1, pr51_11_4, pr51_11_4i, by decide +kernel⟩

private def pr52_11_4 : Nat → Ticket 52 11 4
  | 0 => entry 2695 c375_135_66 c323_124_62
  | _ => entry 3195 c375_135_66 c323_124_62
private def pr52_11_4i : List AQInterval := [⟨1, 346, 2, 6787553, 7763296, 269505508386, 267902475485, 0⟩, ⟨0, 362, 2, 7763297, 8400000, 0, 0, 0⟩]
private theorem pr52_11_4ok : Graded 52 11 4 :=
  ⟨2, pr52_11_4, pr52_11_4i, by decide +kernel⟩

private def pr53_11_4 : Nat → Ticket 53 11 4
  | _ => entry 2712 c378_136_64 c325_125_60
private def pr53_11_4i : List AQInterval := [⟨0, 352, 2, 6918624, 7995953, 276940853612, 275291528249, 0⟩, ⟨0, 367, 2, 7995954, 8400000, 0, 0, 0⟩]
private theorem pr53_11_4ok : Graded 53 11 4 :=
  ⟨1, pr53_11_4, pr53_11_4i, by decide +kernel⟩

private def pr54_11_4 : Nat → Ticket 54 11 4
  | 0 => entry 499 c367_132_66 c313_121_62
  | _ => entry 999 c367_132_66 c313_121_62
private def pr54_11_4i : List AQInterval := [⟨1, 353, 2, 7049695, 8400000, 169327419394, 167807192456, 0⟩]
private theorem pr54_11_4ok : Graded 54 11 4 :=
  ⟨2, pr54_11_4, pr54_11_4i, by decide +kernel⟩

private def pr55_11_4 : Nat → Ticket 55 11 4
  | _ => entry 484 c356_128_63 c301_117_59
private def pr55_11_4i : List AQInterval := [⟨0, 344, 2, 7180766, 8400000, 0, 0, 0⟩]
private theorem pr55_11_4ok : Graded 55 11 4 :=
  ⟨1, pr55_11_4, pr55_11_4i, by decide +kernel⟩

private def pr56_11_4 : Nat → Ticket 56 11 4
  | _ => entry 484 c356_128_63 c300_117_59
private def pr56_11_4i : List AQInterval := [⟨0, 344, 2, 7311837, 8400000, 0, 0, 0⟩]
private theorem pr56_11_4ok : Graded 56 11 4 :=
  ⟨1, pr56_11_4, pr56_11_4i, by decide +kernel⟩

private def pr57_11_4 : Nat → Ticket 57 11 4
  | _ => entry 484 c356_128_63 c299_117_59
private def pr57_11_4i : List AQInterval := [⟨0, 345, 2, 7442908, 8400000, 0, 0, 0⟩]
private theorem pr57_11_4ok : Graded 57 11 4 :=
  ⟨1, pr57_11_4, pr57_11_4i, by decide +kernel⟩

private def pr58_11_4 : Nat → Ticket 58 11 4
  | _ => entry 514 c378_136_64 c320_125_60
private def pr58_11_4i : List AQInterval := [⟨0, 363, 2, 7573979, 8400000, 177930626298, 176293140517, 0⟩]
private theorem pr58_11_4ok : Graded 58 11 4 :=
  ⟨1, pr58_11_4, pr58_11_4i, by decide +kernel⟩

private def pr59_11_4 : Nat → Ticket 59 11 4
  | _ => entry 514 c378_136_64 c319_125_60
private def pr59_11_4i : List AQInterval := [⟨0, 364, 2, 7705050, 8400000, 0, 0, 0⟩]
private theorem pr59_11_4ok : Graded 59 11 4 :=
  ⟨1, pr59_11_4, pr59_11_4i, by decide +kernel⟩

private def pr60_11_4 : Nat → Ticket 60 11 4
  | _ => entry 514 c378_136_64 c318_125_60
private def pr60_11_4i : List AQInterval := [⟨0, 365, 2, 7836121, 8400000, 0, 0, 0⟩]
private theorem pr60_11_4ok : Graded 60 11 4 :=
  ⟨1, pr60_11_4, pr60_11_4i, by decide +kernel⟩

theorem group_11_4 (d : Nat) (h1 : 7 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 11 4) : Graded d 11 4 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact pr7_11_4ok
  | 8 => exact pr8_11_4ok
  | 9 => exact pr9_11_4ok
  | 10 => exact pr10_11_4ok
  | 11 => exact pr11_11_4ok
  | 12 => exact pr12_11_4ok
  | 13 => exact pr13_11_4ok
  | 14 => exact pr14_11_4ok
  | 15 => exact pr15_11_4ok
  | 16 => exact pr16_11_4ok
  | 17 => exact pr17_11_4ok
  | 18 => exact pr18_11_4ok
  | 19 => exact pr19_11_4ok
  | 20 => exact pr20_11_4ok
  | 21 => exact pr21_11_4ok
  | 22 => exact pr22_11_4ok
  | 23 => exact pr23_11_4ok
  | 24 => exact pr24_11_4ok
  | 25 => exact pr25_11_4ok
  | 26 => exact pr26_11_4ok
  | 27 => exact pr27_11_4ok
  | 28 => exact pr28_11_4ok
  | 29 => exact pr29_11_4ok
  | 30 => exact pr30_11_4ok
  | 31 => exact pr31_11_4ok
  | 32 => exact pr32_11_4ok
  | 33 => exact pr33_11_4ok
  | 34 => exact pr34_11_4ok
  | 35 => exact pr35_11_4ok
  | 36 => exact pr36_11_4ok
  | 37 => exact pr37_11_4ok
  | 38 => exact pr38_11_4ok
  | 39 => exact pr39_11_4ok
  | 40 => exact pr40_11_4ok
  | 41 => exact pr41_11_4ok
  | 42 => exact pr42_11_4ok
  | 43 => exact pr43_11_4ok
  | 44 => exact pr44_11_4ok
  | 45 => exact pr45_11_4ok
  | 46 => exact pr46_11_4ok
  | 47 => exact pr47_11_4ok
  | 48 => exact pr48_11_4ok
  | 49 => exact pr49_11_4ok
  | 50 => exact pr50_11_4ok
  | 51 => exact pr51_11_4ok
  | 52 => exact pr52_11_4ok
  | 53 => exact pr53_11_4ok
  | 54 => exact pr54_11_4ok
  | 55 => exact pr55_11_4ok
  | 56 => exact pr56_11_4ok
  | 57 => exact pr57_11_4ok
  | 58 => exact pr58_11_4ok
  | 59 => exact pr59_11_4ok
  | 60 => exact pr60_11_4ok
  | _ + 61 => omega

end
end Koala7049
