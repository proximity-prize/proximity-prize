import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R35
import ProximityPrize.SubmissionLower.Bundle7049R4
import ProximityPrize.SubmissionLower.Bundle7049R5
import ProximityPrize.SubmissionLower.Bundle7049R9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr2_4_2 : Nat → Ticket 2 4 2
  | 0 => entry 543 c431_112_54 c429_108_52
  | 1 => entry 3784 c431_112_54 c429_108_52
  | 2 => entry 4695 c398_112_54 c396_108_52
  | _ => entry 2943 c311_112_54 c309_108_52
private def pr2_4_2i : List AQInterval := [⟨0, 341, 13, 258622, 401303, 15099827195, 6567118430, 0⟩, ⟨0, 352, 13, 401304, 541328, 0, 0, 0⟩, ⟨1, 349, 12, 541329, 669487, 58364206590, 50519424840, 0⟩, ⟨2, 329, 11, 669488, 842313, 80216304321, 73800479739, 0⟩, ⟨2, 336, 10, 842314, 1079021, 140539132526, 134644684208, 0⟩, ⟨3, 228, 0, 1079022, 8400000, 0, 0, 0⟩]
private theorem pr2_4_2ok : Graded 2 4 2 :=
  ⟨4, pr2_4_2, pr2_4_2i, by decide +kernel⟩

private def pr3_4_2 : Nat → Ticket 3 4 2
  | 0 => entry 582 c450_132_66 c447_128_64
  | 1 => entry 9324 c450_132_66 c447_128_64
  | 2 => entry 4035 c447_132_66 c444_128_64
  | 3 => entry 5326 c447_132_66 c444_128_64
  | _ => entry 4585 c367_132_66 c364_128_64
private def pr3_4_2i : List AQInterval := [⟨0, 379, 15, 389693, 590353, 102135929665, 87263499470, 0⟩, ⟨1, 360, 13, 590354, 725887, 255515069111, 243818008736, 0⟩, ⟨2, 377, 13, 725888, 839335, 124450635910, 112611809764, 0⟩, ⟨3, 384, 13, 839336, 997254, 0, 0, 0⟩, ⟨3, 386, 11, 997255, 1218883, 392514712714, 382124261833, 0⟩, ⟨4, 266, 0, 1218884, 8400000, 1944004600000, 1943343638436, 0⟩]
private theorem pr3_4_2ok : Graded 3 4 2 :=
  ⟨5, pr3_4_2, pr3_4_2i, by decide +kernel⟩

private def pr4_4_2 : Nat → Ticket 4 4 2
  | 0 => entry 466 c370_96_46 c366_92_44
  | 1 => entry 4014 c341_96_46 c337_92_44
  | 2 => entry 4283 c370_96_46 c366_92_44
  | 3 => entry 5298 c341_96_46 c337_92_44
  | _ => entry 4406 c267_96_46 c263_92_44
private def pr4_4_2i : List AQInterval := [⟨0,307,10,520764,673915,64864018740,60542335605,0⟩, ⟨1,283,10,673916,777589,0,0,0⟩, ⟨1,285,9,777590,904003,91302650129,87875958854,0⟩, ⟨2,313,9,904004,1083917,60759290232,57015475857,0⟩, ⟨3,294,8,1083918,1374661,95918570268,92905900818,0⟩, ⟨4,193,0,1374662,8400000,724916250000,724669778475,0⟩]
private theorem pr4_4_2ok : Graded 4 4 2 :=
  ⟨5, pr4_4_2, pr4_4_2i, by decide +kernel⟩

private def pr5_4_2 : Nat → Ticket 5 4 2
  | 0 => entry 466 c370_96_46 c365_92_44
  | 1 => entry 4014 c341_96_46 c336_92_44
  | 2 => entry 4283 c370_96_46 c365_92_44
  | 3 => entry 5298 c341_96_46 c336_92_44
  | 4 => entry 6161 c289_96_46 c284_92_44
  | _ => entry 5815 c267_96_46 c262_92_44
private def pr5_4_2i : List AQInterval := [⟨2, 313, 10, 651835, 791998, 69091525074, 64653616203, 0⟩, ⟨2, 318, 10, 791999, 875995, 8548594775, 4226911640, 0⟩, ⟨1, 290, 9, 875996, 1004352, 34977936412, 31639334887, 0⟩, ⟨2, 318, 9, 1004353, 1176933, 4458076525, 802351900, 0⟩, ⟨3, 298, 8, 1176934, 1454292, 42994296973, 40060908298, 0⟩, ⟨4, 229, 3, 1454293, 2491630, 463087528490, 462033991859, 0⟩, ⟨5, 196, 0, 2491631, 8400000, 0, 0, 0⟩]
private theorem pr5_4_2ok : Graded 5 4 2 :=
  ⟨6, pr5_4_2, pr5_4_2i, by decide +kernel⟩

private def pr6_4_2 : Nat → Ticket 6 4 2
  | 0 => entry 466 c370_96_46 c364_92_44
  | 1 => entry 3245 c370_96_46 c364_92_44
  | 2 => entry 4014 c341_96_46 c335_92_44
  | 3 => entry 4761 c297_96_46 c291_92_44
  | 4 => entry 4947 c312_96_46 c306_92_44
  | 5 => entry 5815 c267_96_46 c261_92_44
  | 6 => entry 4315 c370_96_46 c364_92_44
  | _ => entry 4997 c312_96_46 c306_92_44
private def pr6_4_2i : List AQInterval := [⟨1, 319, 10, 782906, 884639, 9234770816, 4893711132, 0⟩, ⟨1, 317, 10, 884640, 922158, 0, 0, 0⟩, ⟨6, 316, 10, 922159, 943634, 0, 0, 0⟩, ⟨2, 293, 9, 943635, 1041622, 38350121696, 34958666321, 0⟩, ⟨2, 298, 9, 1041623, 1156808, 0, 0, 0⟩, ⟨3, 265, 8, 1156809, 1360005, 52039927542, 49487438946, 0⟩, ⟨7, 277, 7, 1360006, 1681318, 74564997591, 72260569731, 0⟩, ⟨5, 191, 0, 1681319, 8400000, 704365500000, 704126015730, 0⟩]
private theorem pr6_4_2ok : Graded 6 4 2 :=
  ⟨8, pr6_4_2, pr6_4_2i, by decide +kernel⟩

private def pr7_4_2 : Nat → Ticket 7 4 2
  | 0 => entry 510 c398_112_54 c391_108_52
  | 1 => entry 3557 c398_112_54 c391_108_52
  | 2 => entry 4373 c364_112_54 c357_108_52
  | 3 => entry 5361 c330_112_54 c323_108_52
  | 4 => entry 5126 c311_112_54 c304_108_52
  | 5 => entry 4057 c398_112_54 c391_108_52
  | _ => entry 5561 c330_112_54 c323_108_52
private def pr7_4_2i : List AQInterval := [⟨1, 350, 11, 913977, 1011611, 8331797529, 1655337549, 0⟩, ⟨1, 350, 11, 1011612, 1060671, 8331797529, 1655337549, 0⟩, ⟨1, 353, 11, 1060672, 1103115, 12542890730, 0, 0⟩, ⟨5, 347, 10, 1103116, 1169348, 64281600075, 58387151757, 0⟩, ⟨1, 354, 10, 1169349, 1272623, 77326223030, 71245930508, 0⟩, ⟨2, 327, 9, 1272624, 1445071, 92116392621, 87325125201, 0⟩, ⟨3, 302, 8, 1445072, 1738521, 103778418621, 100042660563, 0⟩, ⟨6, 285, 5, 1738522, 2397256, 430836729327, 428396575337, 0⟩, ⟨4, 228, 0, 2397257, 8400000, 0, 0, 0⟩]
private theorem pr7_4_2ok : Graded 7 4 2 :=
  ⟨7, pr7_4_2, pr7_4_2i, by decide +kernel⟩

private def pr8_4_2 : Nat → Ticket 8 4 2
  | 0 => entry 636 c494_142_58 c486_138_56
  | 1 => entry 631 c494_137_68 c486_133_66
  | 2 => entry 631 c494_137_63 c486_133_61
  | 3 => entry 707 c550_157_78 c542_153_76
  | 4 => entry 2540 c508_142_58 c500_138_56
  | 5 => entry 2321 c522_142_58 c514_138_56
  | 6 => entry 2674 c522_142_58 c514_138_56
  | 7 => entry 2647 c508_147_60 c500_143_58
  | 8 => entry 2486 c522_147_60 c514_143_58
  | 9 => entry 3031 c508_152_62 c500_148_60
  | 10 => entry 2873 c508_152_62 c500_148_60
  | 11 => entry 2858 c508_152_62 c500_148_60
  | 12 => entry 3155 c395_123_60 c387_119_58
  | 13 => entry 2782 c299_96_46 c291_92_44
  | 14 => entry 3099 c275_90_42 c267_86_40
  | 15 => entry 3407 c299_96_46 c291_92_44
  | 16 => entry 3966 c275_90_42 c267_86_40
  | 17 => entry 4844 c275_90_42 c267_86_40
  | 18 => entry 3855 c299_96_46 c291_92_44
  | 19 => entry 3631 c522_147_60 c514_143_58
  | 20 => entry 3358 c508_152_62 c500_148_60
  | 21 => entry 3655 c395_123_60 c387_119_58
  | 22 => entry 5044 c275_90_42 c267_86_40
  | 23 => entry 732 c570_162_75 c562_158_73
  | 24 => entry 1073 c570_158_73 c562_154_71
  | 25 => entry 1318 c560_158_79 c552_154_77
  | _ => entry 3936 c570_162_75 c562_158_73
private def pr8_4_2i : List AQInterval := [⟨23, 514, 16, 1045048, 1075220, 0, 0, 0⟩, ⟨24, 507, 15, 1075221, 1082380, 0, 0, 0⟩, ⟨25, 501, 15, 1082381, 1111811, 0, 0, 0⟩, ⟨26, 505, 15, 1111812, 1140801, 79032945426, 52795208445, 0⟩, ⟨4, 453, 13, 1140802, 1156450, 27386272049, 11854021262, 0⟩, ⟨4, 453, 13, 1156451, 1173879, 27386272049, 11854021262, 0⟩, ⟨19, 463, 13, 1173880, 1192754, 147911181219, 130827178150, 0⟩, ⟨4, 456, 13, 1192755, 1213900, 34995376750, 19304494900, 0⟩, ⟨7, 457, 13, 1213901, 1239054, 131557951645, 114815429191, 0⟩, ⟨20, 458, 13, 1239055, 1276381, 233866245847, 216045605527, 0⟩, ⟨21, 362, 11, 1276382, 1298250, 0, 0, 0⟩, ⟨15, 272, 8, 1298251, 1355888, 2924946122, 404002046, 0⟩, ⟨16, 250, 7, 1355889, 1446345, 41839494519, 40023139005, 0⟩, ⟨18, 271, 7, 1446346, 1598039, 63125298668, 60905520863, 0⟩, ⟨16, 251, 6, 1598040, 1876393, 60625760428, 59095378199, 0⟩, ⟨22, 238, 4, 1876394, 2618919, 203595707008, 202533333437, 0⟩, ⟨18, 220, 0, 2618920, 8400000, 0, 0, 0⟩]
private theorem pr8_4_2ok : Graded 8 4 2 :=
  ⟨27, pr8_4_2, pr8_4_2i, by decide +kernel⟩

private def pr14_4_2 : Nat → Ticket 14 4 2
  | 0 => entry 704 c522_182_91 c508_178_89
  | 1 => entry 3450 c345_112_54 c331_108_52
  | 2 => entry 3703 c275_90_42 c261_86_40
  | 3 => entry 4281 c299_96_46 c285_92_44
  | 4 => entry 5462 c275_90_42 c261_86_40
  | 5 => entry 16315 c299_96_46 c285_92_44
  | 6 => entry 2204 c522_182_91 c508_178_89
  | _ => entry 860 c528_182_81 c514_178_79
private def pr14_4_2i : List AQInterval := [⟨7, 521, 13, 1831474, 1876426, 15950430141, 0, 0⟩, ⟨6, 517, 13, 1876427, 1926631, 24511545411, 0, 0⟩, ⟨6, 525, 13, 1926632, 2008569, 83049202150, 56895372154, 0⟩, ⟨6, 518, 12, 2008570, 2088311, 190955144619, 167435260470, 0⟩, ⟨1, 330, 7, 2088312, 2216927, 123434045621, 119872977727, 0⟩, ⟨4, 258, 5, 2216928, 2504270, 79574109705, 78276408262, 0⟩, ⟨3, 285, 5, 2504271, 2967952, 48546732466, 46998115460, 0⟩, ⟨5, 213, 1, 2967953, 8277298, 554580842847, 554106919992, 0⟩, ⟨5, 220, 0, 8277299, 8400000, 0, 0, 0⟩]
private theorem pr14_4_2ok : Graded 14 4 2 :=
  ⟨8, pr14_4_2, pr14_4_2i, by decide +kernel⟩

private def pr15_4_2 : Nat → Ticket 15 4 2
  | 0 => entry 704 c522_182_91 c507_178_89
  | 1 => entry 3113 c275_90_42 c260_86_40
  | 2 => entry 3517 c275_90_42 c260_86_40
  | 3 => entry 4724 c275_90_42 c260_86_40
  | 4 => entry 3710 c299_96_46 c284_92_44
  | 5 => entry 1204 c522_182_91 c507_178_89
  | _ => entry 1340 c550_190_95 c535_186_93
private def pr15_4_2i : List AQInterval := [⟨6, 546, 13, 1962545, 2022402, 0, 0, 0⟩, ⟨5, 521, 12, 2022403, 2132052, 207282651079, 183522677018, 0⟩, ⟨5, 529, 12, 2132053, 2259993, 0, 0, 0⟩, ⟨2, 259, 5, 2259994, 2435403, 81766649301, 80459889595, 0⟩, ⟨2, 266, 5, 2435404, 2766337, 20396430572, 19135521481, 0⟩, ⟨3, 259, 4, 2766338, 3479805, 59000232193, 58007143108, 0⟩, ⟨4, 220, 0, 3479806, 8400000, 0, 0, 0⟩]
private theorem pr15_4_2ok : Graded 15 4 2 :=
  ⟨7, pr15_4_2, pr15_4_2i, by decide +kernel⟩

private def pr16_4_2 : Nat → Ticket 16 4 2
  | 0 => entry 510 c375_135_66 c359_131_64
  | 1 => entry 3557 c375_135_66 c359_131_64
  | 2 => entry 4695 c375_135_66 c359_131_64
  | _ => entry 6336 c387_135_66 c371_131_64
private def pr16_4_2i : List AQInterval := [⟨3, 386, 9, 2093616, 2210976, 14412870401, 7153367337, 0⟩, ⟨1, 370, 8, 2210977, 2371990, 93994747510, 87888397201, 0⟩, ⟨1, 364, 7, 2371991, 2610558, 248628063619, 243241059402, 0⟩, ⟨3, 363, 6, 2610559, 3051812, 356183790090, 351500466771, 0⟩, ⟨3, 365, 5, 3051813, 3931966, 458268684002, 454264887811, 0⟩, ⟨2, 276, 0, 3931967, 8400000, 0, 0, 0⟩]
private theorem pr16_4_2ok : Graded 16 4 2 :=
  ⟨4, pr16_4_2, pr16_4_2i, by decide +kernel⟩

private def pr17_4_2 : Nat → Ticket 17 4 2
  | 0 => entry 423 c311_112_54 c294_108_52
  | 1 => entry 3884 c311_112_54 c294_108_52
  | _ => entry 6766 c311_112_54 c294_108_52
private def pr17_4_2i : List AQInterval := [⟨1, 320, 7, 2224687, 2389035, 296796241, 0, 0⟩, ⟨1, 305, 6, 2389036, 2664079, 90969925559, 88322716312, 0⟩, ⟨1, 299, 5, 2664080, 3121070, 167719160510, 165513232571, 0⟩, ⟨2, 294, 4, 3121071, 4271419, 182463668121, 180738207646, 0⟩, ⟨2, 228, 0, 4271420, 8400000, 0, 0, 0⟩]
private theorem pr17_4_2ok : Graded 17 4 2 :=
  ⟨3, pr17_4_2, pr17_4_2i, by decide +kernel⟩

private def pr18_4_2 : Nat → Ticket 18 4 2
  | 0 => entry 465 c342_123_60 c324_119_58
  | 1 => entry 4271 c342_123_60 c324_119_58
  | 2 => entry 7440 c342_123_60 c324_119_58
  | _ => entry 9820 c342_123_60 c324_119_58
private def pr18_4_2i : List AQInterval := [⟨1, 347, 7, 2355758, 2583396, 72654433484, 68461732919, 0⟩, ⟨1, 333, 6, 2583397, 2926897, 105891510945, 102508450663, 0⟩, ⟨2, 329, 5, 2926898, 3506667, 311824935839, 308831199493, 0⟩, ⟨3, 304, 3, 3506668, 5552561, 666925492790, 664975126599, 0⟩, ⟨3, 251, 0, 5552562, 8400000, 0, 0, 0⟩]
private theorem pr18_4_2ok : Graded 18 4 2 :=
  ⟨4, pr18_4_2, pr18_4_2i, by decide +kernel⟩

private def pr19_4_2 : Nat → Ticket 19 4 2
  | 0 => entry 423 c311_112_54 c292_108_52
  | 1 => entry 3884 c311_112_54 c292_108_52
  | 2 => entry 5126 c311_112_54 c292_108_52
  | _ => entry 5626 c311_112_54 c292_108_52
private def pr19_4_2i : List AQInterval := [⟨1, 314, 6, 2486829, 2710805, 116627059056, 113838090430, 0⟩, ⟨1, 300, 5, 2710806, 3094772, 169615594786, 167396458578, 0⟩, ⟨3, 292, 4, 3094773, 3861186, 281953192102, 280133166781, 0⟩, ⟨2, 226, 0, 3861187, 8400000, 1070620050000, 1070256039183, 0⟩]
private theorem pr19_4_2ok : Graded 19 4 2 :=
  ⟨4, pr19_4_2, pr19_4_2i, by decide +kernel⟩

private def pr20_4_2 : Nat → Ticket 20 4 2
  | 0 => entry 423 c311_112_54 c291_108_52
  | 1 => entry 3884 c311_112_54 c291_108_52
  | _ => entry 5126 c311_112_54 c291_108_52
private def pr20_4_2i : List AQInterval := [⟨0, 321, 6, 2617900, 2887837, 3803650942, 1126458421, 0⟩, ⟨1, 305, 5, 2887838, 3335407, 63687073790, 61567076703, 0⟩, ⟨2, 299, 4, 3335408, 4258572, 151446005381, 149720912446, 0⟩, ⟨2, 228, 0, 4258573, 8400000, 0, 0, 0⟩]
private theorem pr20_4_2ok : Graded 20 4 2 :=
  ⟨3, pr20_4_2, pr20_4_2i, by decide +kernel⟩

private def pr21_4_2 : Nat → Ticket 21 4 2
  | 0 => entry 499 c367_132_66 c346_128_64
  | 1 => entry 3474 c367_132_66 c346_128_64
  | 2 => entry 4585 c367_132_66 c346_128_64
  | _ => entry 6052 c367_132_66 c346_128_64
private def pr21_4_2i : List AQInterval := [⟨0, 383, 7, 2748971, 3032031, 0, 0, 0⟩, ⟨1, 368, 6, 3032032, 3415734, 42099796511, 37967842318, 0⟩, ⟨2, 363, 5, 3415735, 4134479, 231750278716, 228178825420, 0⟩, ⟨3, 289, 1, 4134480, 8400000, 1434683504015, 1433479819304, 0⟩]
private theorem pr21_4_2ok : Graded 21 4 2 :=
  ⟨4, pr21_4_2, pr21_4_2i, by decide +kernel⟩

private def pr22_4_2 : Nat → Ticket 22 4 2
  | 0 => entry 499 c367_132_66 c345_128_64
  | 1 => entry 4585 c367_132_66 c345_128_64
  | _ => entry 6052 c367_132_66 c345_128_64
private def pr22_4_2i : List AQInterval := [⟨0, 388, 7, 2880042, 3145526, 0, 0, 0⟩, ⟨1, 380, 6, 3145527, 3526318, 211076081231, 206514917022, 0⟩, ⟨1, 365, 5, 3526319, 4252742, 151298094420, 147806493184, 0⟩, ⟨2, 288, 1, 4252743, 8400000, 1424987408339, 1423790475178, 0⟩]
private theorem pr22_4_2ok : Graded 22 4 2 :=
  ⟨3, pr22_4_2, pr22_4_2i, by decide +kernel⟩

private def pr23_4_2 : Nat → Ticket 23 4 2
  | 0 => entry 465 c342_123_60 c319_119_58
  | 1 => entry 4271 c342_123_60 c319_119_58
  | _ => entry 5637 c342_123_60 c319_119_58
private def pr23_4_2i : List AQInterval := [⟨0, 357, 6, 3011113, 3332189, 36075089770, 0, 0⟩, ⟨1, 340, 5, 3332190, 3887143, 53099506960, 50330462197, 0⟩, ⟨2, 334, 4, 3887144, 5005318, 134450168610, 132222074014, 0⟩, ⟨2, 251, 0, 5005319, 8400000, 0, 0, 0⟩]
private theorem pr23_4_2ok : Graded 23 4 2 :=
  ⟨3, pr23_4_2, pr23_4_2i, by decide +kernel⟩

private def pr24_4_2 : Nat → Ticket 24 4 2
  | 0 => entry 499 c367_132_66 c343_128_64
  | 1 => entry 4585 c367_132_66 c343_128_64
  | _ => entry 6052 c367_132_66 c343_128_64
private def pr24_4_2i : List AQInterval := [⟨0, 381, 6, 3142184, 3536913, 110218908277, 105793544505, 0⟩, ⟨1, 364, 5, 3536914, 4176026, 142346966404, 138875973775, 0⟩, ⟨2, 359, 4, 4176027, 5438173, 182485884901, 179735124455, 0⟩, ⟨2, 270, 0, 5438174, 8400000, 0, 0, 0⟩]
private theorem pr24_4_2ok : Graded 24 4 2 :=
  ⟨3, pr24_4_2, pr24_4_2i, by decide +kernel⟩

private def pr25_4_2 : Nat → Ticket 25 4 2
  | 0 => entry 363 c267_96_46 c242_92_44
  | 1 => entry 4406 c267_96_46 c242_92_44
  | _ => entry 5815 c267_96_46 c242_92_44
private def pr25_4_2i : List AQInterval := [⟨1, 274, 4, 3273255, 3742888, 78794044140, 77604021530, 0⟩, ⟨2, 254, 3, 3742889, 4796302, 138665430209, 137803469808, 0⟩, ⟨2, 194, 0, 4796303, 8400000, 631285200000, 631070563032, 0⟩]
private theorem pr25_4_2ok : Graded 25 4 2 :=
  ⟨3, pr25_4_2, pr25_4_2i, by decide +kernel⟩

private def pr26_4_2 : Nat → Ticket 26 4 2
  | 0 => entry 363 c267_96_46 c241_92_44
  | _ => entry 4406 c267_96_46 c241_92_44
private def pr26_4_2i : List AQInterval := [⟨0, 279, 4, 3404326, 3929223, 55568985193, 54379710447, 0⟩, ⟨1, 258, 3, 3929224, 5049260, 58389465393, 57582911647, 0⟩, ⟨1, 197, 0, 5049261, 8400000, 636154400000, 635938107504, 0⟩]
private theorem pr26_4_2ok : Graded 26 4 2 :=
  ⟨2, pr26_4_2, pr26_4_2i, by decide +kernel⟩

private def pr27_4_2 : Nat → Ticket 27 4 2
  | 0 => entry 363 c267_96_46 c240_92_44
  | _ => entry 4406 c267_96_46 c240_92_44
private def pr27_4_2i : List AQInterval := [⟨0, 281, 4, 3535397, 4055875, 0, 0, 0⟩, ⟨1, 260, 3, 4055876, 5190256, 33813172479, 33020636389, 0⟩, ⟨1, 196, 0, 5190257, 8400000, 625955400000, 625742575164, 0⟩]
private theorem pr27_4_2ok : Graded 27 4 2 :=
  ⟨2, pr27_4_2, pr27_4_2i, by decide +kernel⟩

private def pr28_4_2 : Nat → Ticket 28 4 2
  | 0 => entry 499 c367_132_66 c339_128_64
  | 1 => entry 4585 c367_132_66 c339_128_64
  | _ => entry 7988 c367_132_66 c339_128_64
private def pr28_4_2i : List AQInterval := [⟨1, 377, 5, 3666468, 4171358, 300536828174, 296701855090, 0⟩, ⟨1, 359, 4, 4171359, 5090611, 259290864315, 256457591139, 0⟩, ⟨2, 322, 2, 5090612, 8400000, 898027229691, 896307422141, 0⟩]
private theorem pr28_4_2ok : Graded 28 4 2 :=
  ⟨3, pr28_4_2, pr28_4_2i, by decide +kernel⟩

private def pr29_4_2 : Nat → Ticket 29 4 2
  | 0 => entry 423 c311_112_54 c282_108_52
  | 1 => entry 5126 c311_112_54 c282_108_52
  | _ => entry 5326 c311_112_54 c282_108_52
private def pr29_4_2i : List AQInterval := [⟨1, 317, 4, 3797539, 4355776, 170722880370, 168851399449, 0⟩, ⟨2, 296, 3, 4355777, 5647668, 192879383805, 191562414477, 0⟩, ⟨1, 229, 0, 5647669, 8400000, 1020276000000, 1019929106160, 0⟩]
private theorem pr29_4_2ok : Graded 29 4 2 :=
  ⟨3, pr29_4_2, pr29_4_2i, by decide +kernel⟩

private def pr30_4_2 : Nat → Ticket 30 4 2
  | 0 => entry 499 c367_132_66 c337_128_64
  | 1 => entry 4585 c367_132_66 c337_128_64
  | _ => entry 7988 c367_132_66 c337_128_64
private def pr30_4_2i : List AQInterval := [⟨0, 385, 5, 3928610, 4484159, 85657677056, 82014719652, 0⟩, ⟨1, 366, 4, 4484160, 5477484, 73939402617, 71239702266, 0⟩, ⟨2, 295, 1, 5477485, 8400000, 1285456158339, 1284306665803, 0⟩]
private theorem pr30_4_2ok : Graded 30 4 2 :=
  ⟨3, pr30_4_2, pr30_4_2i, by decide +kernel⟩

private def pr31_4_2 : Nat → Ticket 31 4 2
  | 0 => entry 510 c375_135_66 c344_131_64
  | 1 => entry 4695 c375_135_66 c344_131_64
  | _ => entry 6197 c375_135_66 c344_131_64
private def pr31_4_2i : List AQInterval := [⟨0, 395, 5, 4059681, 4649048, 67797391971, 63932724052, 0⟩, ⟨1, 375, 4, 4649049, 5663801, 63702587010, 60834097909, 0⟩, ⟨2, 303, 1, 5663802, 8400000, 1380203392886, 1378969389321, 0⟩]
private theorem pr31_4_2ok : Graded 31 4 2 :=
  ⟨3, pr31_4_2, pr31_4_2i, by decide +kernel⟩

private def pr32_4_2 : Nat → Ticket 32 4 2
  | 0 => entry 465 c342_123_60 c310_119_58
  | 1 => entry 5637 c342_123_60 c310_119_58
  | _ => entry 5837 c342_123_60 c310_119_58
private def pr32_4_2i : List AQInterval := [⟨1, 349, 4, 4190752, 4818920, 274079832221, 271575438631, 0⟩, ⟨2, 326, 3, 4818921, 6284625, 265359934162, 263619106520, 0⟩, ⟨1, 251, 0, 6284626, 8400000, 0, 0, 0⟩]
private theorem pr32_4_2ok : Graded 32 4 2 :=
  ⟨3, pr32_4_2, pr32_4_2i, by decide +kernel⟩

private def pr33_4_2 : Nat → Ticket 33 4 2
  | 0 => entry 510 c375_135_66 c342_131_64
  | _ => entry 4695 c375_135_66 c342_131_64
private def pr33_4_2i : List AQInterval := [⟨0, 402, 5, 4321823, 4885901, 0, 0, 0⟩, ⟨1, 381, 4, 4885902, 5919604, 0, 0, 0⟩, ⟨1, 342, 2, 5919605, 8400000, 914824854354, 912959242088, 0⟩]
private theorem pr33_4_2ok : Graded 33 4 2 :=
  ⟨2, pr33_4_2, pr33_4_2i, by decide +kernel⟩

private def pr34_4_2 : Nat → Ticket 34 4 2
  | 0 => entry 465 c342_123_60 c308_119_58
  | 1 => entry 5637 c342_123_60 c308_119_58
  | _ => entry 7440 c342_123_60 c308_119_58
private def pr34_4_2i : List AQInterval := [⟨0, 357, 4, 4452894, 5174242, 127399941321, 124992639015, 0⟩, ⟨1, 334, 3, 5174243, 6782851, 155856995685, 154162605124, 0⟩, ⟨2, 251, 0, 6782852, 8400000, 0, 0, 0⟩]
private theorem pr34_4_2ok : Graded 34 4 2 :=
  ⟨3, pr34_4_2, pr34_4_2i, by decide +kernel⟩

private def pr35_4_2 : Nat → Ticket 35 4 2
  | 0 => entry 465 c342_123_60 c307_119_58
  | 1 => entry 5637 c342_123_60 c307_119_58
  | _ => entry 7440 c342_123_60 c307_119_58
private def pr35_4_2i : List AQInterval := [⟨0, 360, 4, 4583965, 5326861, 79039306211, 76660343636, 0⟩, ⟨1, 336, 3, 5326862, 6987242, 59828991953, 58204219061, 0⟩, ⟨2, 251, 0, 6987243, 8400000, 0, 0, 0⟩]
private theorem pr35_4_2ok : Graded 35 4 2 :=
  ⟨3, pr35_4_2, pr35_4_2i, by decide +kernel⟩

private def pr36_4_2 : Nat → Ticket 36 4 2
  | 0 => entry 3181 c345_112_54 c309_108_52
  | 1 => entry 3624 c299_96_46 c263_92_44
  | _ => entry 6313 c299_96_46 c263_92_44
private def pr36_4_2i : List AQInterval := [⟨0, 354, 4, 4715036, 5163142, 33936253706, 31970125642, 0⟩, ⟨1, 303, 3, 5163143, 6090940, 4792842306, 3866214041, 0⟩, ⟨2, 285, 2, 6090941, 8400000, 191966002014, 191263141689, 0⟩]
private theorem pr36_4_2ok : Graded 36 4 2 :=
  ⟨3, pr36_4_2, pr36_4_2i, by decide +kernel⟩

private def pr37_4_2 : Nat → Ticket 37 4 2
  | 0 => entry 457 c345_112_54 c308_108_52
  | 1 => entry 4198 c345_112_54 c308_108_52
  | _ => entry 7314 c345_112_54 c308_108_52
private def pr37_4_2i : List AQInterval := [⟨1, 365, 4, 4846107, 5324815, 81892563378, 79798008049, 0⟩, ⟨2, 337, 3, 5324816, 6280761, 281868871961, 280272482745, 0⟩, ⟨2, 318, 2, 6280762, 8400000, 444536507575, 443392667165, 0⟩]
private theorem pr37_4_2ok : Graded 37 4 2 :=
  ⟨3, pr37_4_2, pr37_4_2i, by decide +kernel⟩

private def pr38_4_2 : Nat → Ticket 38 4 2
  | 0 => entry 365 c275_90_42 c237_86_40
  | 1 => entry 4117 c275_90_42 c237_86_40
  | 2 => entry 5715 c299_96_46 c261_92_44
  | _ => entry 4617 c275_90_42 c237_86_40
private def pr38_4_2i : List AQInterval := [⟨1, 290, 3, 4977178, 5596035, 59963921977, 59122143517, 0⟩, ⟨3, 259, 2, 5596036, 7099067, 135796470134, 135247035387, 0⟩, ⟨2, 219, 0, 7099068, 8400000, 694133600000, 693897594576, 0⟩]
private theorem pr38_4_2ok : Graded 38 4 2 :=
  ⟨4, pr38_4_2, pr38_4_2i, by decide +kernel⟩

private def pr39_4_2 : Nat → Ticket 39 4 2
  | 0 => entry 423 c311_112_54 c272_108_52
  | _ => entry 5126 c311_112_54 c272_108_52
private def pr39_4_2i : List AQInterval := [⟨0, 319, 3, 5108249, 6090123, 129243630075, 127865416598, 0⟩, ⟨1, 294, 2, 6090124, 8400000, 265132977342, 264185777224, 0⟩]
private theorem pr39_4_2ok : Graded 39 4 2 :=
  ⟨2, pr39_4_2, pr39_4_2i, by decide +kernel⟩

private def pr40_4_2 : Nat → Ticket 40 4 2
  | 0 => entry 3236 c342_123_60 c302_119_58
  | _ => entry 5637 c342_123_60 c302_119_58
private def pr40_4_2i : List AQInterval := [⟨0, 334, 3, 5239320, 6225201, 204934361179, 203195714807, 0⟩, ⟨1, 315, 2, 6225202, 8400000, 494753473198, 493445240935, 0⟩]
private theorem pr40_4_2ok : Graded 40 4 2 :=
  ⟨2, pr40_4_2, pr40_4_2i, by decide +kernel⟩

private def pr41_4_2 : Nat → Ticket 41 4 2
  | 0 => entry 2452 c342_123_60 c301_119_58
  | _ => entry 5637 c342_123_60 c301_119_58
private def pr41_4_2i : List AQInterval := [⟨0, 338, 3, 5370391, 6352032, 176863599720, 175125341662, 0⟩, ⟨1, 318, 2, 6352033, 8400000, 514958750557, 513625559132, 0⟩]
private theorem pr41_4_2ok : Graded 41 4 2 :=
  ⟨2, pr41_4_2, pr41_4_2i, by decide +kernel⟩

private def pr42_4_2 : Nat → Ticket 42 4 2
  | 0 => entry 3236 c342_123_60 c300_119_58
  | _ => entry 4271 c342_123_60 c300_119_58
private def pr42_4_2i : List AQInterval := [⟨0, 339, 3, 5501462, 6588790, 76976907226, 75318557158, 0⟩, ⟨1, 323, 2, 6588791, 8400000, 510023728094, 508674266632, 0⟩]
private theorem pr42_4_2ok : Graded 42 4 2 :=
  ⟨2, pr42_4_2, pr42_4_2i, by decide +kernel⟩

private def pr43_4_2 : Nat → Ticket 43 4 2
  | 0 => entry 465 c342_123_60 c299_119_58
  | _ => entry 3236 c342_123_60 c299_119_58
private def pr43_4_2i : List AQInterval := [⟨0, 352, 3, 5632533, 6743333, 207256025410, 205408109396, 0⟩, ⟨1, 326, 2, 6743334, 8400000, 491129720649, 489780734592, 0⟩]
private theorem pr43_4_2ok : Graded 43 4 2 :=
  ⟨2, pr43_4_2, pr43_4_2i, by decide +kernel⟩

private def pr44_4_2 : Nat → Ticket 44 4 2
  | 0 => entry 465 c342_123_60 c298_119_58
  | _ => entry 3236 c342_123_60 c298_119_58
private def pr44_4_2i : List AQInterval := [⟨0, 354, 3, 5763604, 6908995, 167073386560, 165248042296, 0⟩, ⟨1, 329, 2, 6908996, 8400000, 472205163226, 470856680539, 0⟩]
private theorem pr44_4_2ok : Graded 44 4 2 :=
  ⟨2, pr44_4_2, pr44_4_2i, by decide +kernel⟩

private def pr45_4_2 : Nat → Ticket 45 4 2
  | 0 => entry 465 c342_123_60 c297_119_58
  | _ => entry 4271 c342_123_60 c297_119_58
private def pr45_4_2i : List AQInterval := [⟨0, 355, 3, 5894675, 7059631, 70394442791, 68646897157, 0⟩, ⟨1, 330, 2, 7059632, 8400000, 439551920649, 438220471044, 0⟩]
private theorem pr45_4_2ok : Graded 45 4 2 :=
  ⟨2, pr45_4_2, pr45_4_2i, by decide +kernel⟩

private def pr46_4_2 : Nat → Ticket 46 4 2
  | 0 => entry 465 c342_123_60 c296_119_58
  | _ => entry 3236 c342_123_60 c296_119_58
private def pr46_4_2i : List AQInterval := [⟨0, 358, 3, 6025746, 7248255, 36009242791, 34273388125, 0⟩, ⟨1, 333, 2, 7248256, 8400000, 420627363226, 419296416991, 0⟩]
private theorem pr46_4_2ok : Graded 46 4 2 :=
  ⟨2, pr46_4_2, pr46_4_2i, by decide +kernel⟩

private def pr47_4_2 : Nat → Ticket 47 4 2
  | 0 => entry 465 c342_123_60 c295_119_58
  | _ => entry 4271 c342_123_60 c295_119_58
private def pr47_4_2i : List AQInterval := [⟨0, 360, 3, 6156817, 7359357, 0, 0, 0⟩, ⟨1, 334, 2, 7359358, 8400000, 387974120649, 386660207496, 0⟩]
private theorem pr47_4_2ok : Graded 47 4 2 :=
  ⟨2, pr47_4_2, pr47_4_2i, by decide +kernel⟩

private def pr48_4_2 : Nat → Ticket 48 4 2
  | 0 => entry 2368 c356_112_54 c308_108_52
  | 1 => entry 5851 c391_123_60 c343_119_58
  | _ => entry 2568 c356_112_54 c308_108_52
private def pr48_4_2i : List AQInterval := [⟨2, 363, 3, 6287888, 6957256, 110480972691, 108903487815, 0⟩, ⟨1, 400, 3, 6957257, 8400000, 113164087897, 111118440157, 0⟩]
private theorem pr48_4_2ok : Graded 48 4 2 :=
  ⟨3, pr48_4_2, pr48_4_2i, by decide +kernel⟩

private def pr49_4_2 : Nat → Ticket 49 4 2
  | 0 => entry 2943 c311_112_54 c262_108_52
  | _ => entry 5126 c311_112_54 c262_108_52
private def pr49_4_2i : List AQInterval := [⟨0, 297, 2, 6418959, 8106024, 210697583656, 209773936460, 0⟩, ⟨1, 273, 1, 8106025, 8400000, 509730893355, 509112825307, 0⟩]
private theorem pr49_4_2ok : Graded 49 4 2 :=
  ⟨2, pr49_4_2, pr49_4_2i, by decide +kernel⟩

private def pr50_4_2 : Nat → Ticket 50 4 2
  | 0 => entry 2943 c311_112_54 c261_108_52
  | _ => entry 5126 c311_112_54 c261_108_52
private def pr50_4_2i : List AQInterval := [⟨0, 297, 2, 6550030, 8278647, 146732959054, 145851353640, 0⟩, ⟨1, 275, 1, 8278648, 8400000, 501764390265, 501146561917, 0⟩]
private theorem pr50_4_2ok : Graded 50 4 2 :=
  ⟨2, pr50_4_2, pr50_4_2i, by decide +kernel⟩

private def pr51_4_2 : Nat → Ticket 51 4 2
  | _ => entry 2943 c311_112_54 c260_108_52
private def pr51_4_2i : List AQInterval := [⟨0, 299, 2, 6681101, 8400000, 125434909055, 124560544978, 0⟩]
private theorem pr51_4_2ok : Graded 51 4 2 :=
  ⟨1, pr51_4_2, pr51_4_2i, by decide +kernel⟩

private def pr52_4_2 : Nat → Ticket 52 4 2
  | _ => entry 1281 c311_112_54 c259_108_52
private def pr52_4_2i : List AQInterval := [⟨0, 303, 2, 6812172, 8400000, 115355746328, 114474640289, 0⟩]
private theorem pr52_4_2ok : Graded 52 4 2 :=
  ⟨1, pr52_4_2, pr52_4_2i, by decide +kernel⟩

private def pr53_4_2 : Nat → Ticket 53 4 2
  | 0 => entry 1858 c342_123_60 c289_119_58
  | _ => entry 2058 c342_123_60 c289_119_58
private def pr53_4_2i : List AQInterval := [⟨1, 325, 2, 6943243, 8400000, 356728573198, 355467269401, 0⟩]
private theorem pr53_4_2ok : Graded 53 4 2 :=
  ⟨2, pr53_4_2, pr53_4_2i, by decide +kernel⟩

private def pr54_4_2 : Nat → Ticket 54 4 2
  | _ => entry 2746 c299_96_46 c245_92_44
private def pr54_4_2i : List AQInterval := [⟨0, 296, 2, 7074314, 8400000, 91458856760, 90793960920, 0⟩]
private theorem pr54_4_2ok : Graded 54 4 2 :=
  ⟨1, pr54_4_2, pr54_4_2i, by decide +kernel⟩

private def pr55_4_2 : Nat → Ticket 55 4 2
  | _ => entry 1901 c299_96_46 c244_92_44
private def pr55_4_2i : List AQInterval := [⟨0, 297, 2, 7205385, 8400000, 48822821042, 48183832777, 0⟩]
private theorem pr55_4_2ok : Graded 55 4 2 :=
  ⟨1, pr55_4_2, pr55_4_2i, by decide +kernel⟩

private def pr56_4_2 : Nat → Ticket 56 4 2
  | _ => entry 740 c299_96_46 c243_92_44
private def pr56_4_2i : List AQInterval := [⟨0, 301, 2, 7336456, 8400000, 64267002013, 63607559348, 0⟩]
private theorem pr56_4_2ok : Graded 56 4 2 :=
  ⟨1, pr56_4_2, pr56_4_2i, by decide +kernel⟩

private def pr57_4_2 : Nat → Ticket 57 4 2
  | _ => entry 395 c299_96_46 c242_92_44
private def pr57_4_2i : List AQInterval := [⟨0, 304, 2, 7467527, 8400000, 75074637828, 74400185948, 0⟩]
private theorem pr57_4_2ok : Graded 57 4 2 :=
  ⟨1, pr57_4_2, pr57_4_2i, by decide +kernel⟩

private def pr58_4_2 : Nat → Ticket 58 4 2
  | _ => entry 395 c299_96_46 c241_92_44
private def pr58_4_2i : List AQInterval := [⟨0, 305, 2, 7598598, 8400000, 77965133119, 77285935978, 0⟩]
private theorem pr58_4_2ok : Graded 58 4 2 :=
  ⟨1, pr58_4_2, pr58_4_2i, by decide +kernel⟩

private def pr59_4_2 : Nat → Ticket 59 4 2
  | _ => entry 395 c299_96_46 c240_92_44
private def pr59_4_2i : List AQInterval := [⟨0, 306, 2, 7729669, 8400000, 0, 0, 0⟩]
private theorem pr59_4_2ok : Graded 59 4 2 :=
  ⟨1, pr59_4_2, pr59_4_2i, by decide +kernel⟩

private def pr60_4_2 : Nat → Ticket 60 4 2
  | _ => entry 395 c299_96_46 c239_92_44
private def pr60_4_2i : List AQInterval := [⟨0, 307, 2, 7860740, 8400000, 0, 0, 0⟩]
private theorem pr60_4_2ok : Graded 60 4 2 :=
  ⟨1, pr60_4_2, pr60_4_2i, by decide +kernel⟩

theorem group_4_2 (d : Nat) (h1 : 2 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 4 2) : Graded d 4 2 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact pr2_4_2ok
  | 3 => exact pr3_4_2ok
  | 4 => exact pr4_4_2ok
  | 5 => exact pr5_4_2ok
  | 6 => exact pr6_4_2ok
  | 7 => exact pr7_4_2ok
  | 8 => exact pr8_4_2ok
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => omega
  | 13 => omega
  | 14 => exact pr14_4_2ok
  | 15 => exact pr15_4_2ok
  | 16 => exact pr16_4_2ok
  | 17 => exact pr17_4_2ok
  | 18 => exact pr18_4_2ok
  | 19 => exact pr19_4_2ok
  | 20 => exact pr20_4_2ok
  | 21 => exact pr21_4_2ok
  | 22 => exact pr22_4_2ok
  | 23 => exact pr23_4_2ok
  | 24 => exact pr24_4_2ok
  | 25 => exact pr25_4_2ok
  | 26 => exact pr26_4_2ok
  | 27 => exact pr27_4_2ok
  | 28 => exact pr28_4_2ok
  | 29 => exact pr29_4_2ok
  | 30 => exact pr30_4_2ok
  | 31 => exact pr31_4_2ok
  | 32 => exact pr32_4_2ok
  | 33 => exact pr33_4_2ok
  | 34 => exact pr34_4_2ok
  | 35 => exact pr35_4_2ok
  | 36 => exact pr36_4_2ok
  | 37 => exact pr37_4_2ok
  | 38 => exact pr38_4_2ok
  | 39 => exact pr39_4_2ok
  | 40 => exact pr40_4_2ok
  | 41 => exact pr41_4_2ok
  | 42 => exact pr42_4_2ok
  | 43 => exact pr43_4_2ok
  | 44 => exact pr44_4_2ok
  | 45 => exact pr45_4_2ok
  | 46 => exact pr46_4_2ok
  | 47 => exact pr47_4_2ok
  | 48 => exact pr48_4_2ok
  | 49 => exact pr49_4_2ok
  | 50 => exact pr50_4_2ok
  | 51 => exact pr51_4_2ok
  | 52 => exact pr52_4_2ok
  | 53 => exact pr53_4_2ok
  | 54 => exact pr54_4_2ok
  | 55 => exact pr55_4_2ok
  | 56 => exact pr56_4_2ok
  | 57 => exact pr57_4_2ok
  | 58 => exact pr58_4_2ok
  | 59 => exact pr59_4_2ok
  | 60 => exact pr60_4_2ok
  | _ + 61 => omega

end
end Koala7049
