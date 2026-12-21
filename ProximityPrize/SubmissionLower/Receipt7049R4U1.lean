import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R5
import ProximityPrize.SubmissionLower.Bundle7049R6
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr3_4_1 : Nat → Ticket 3 4 1
  | 0 => entry 543 c431_112_54 c428_108_53
  | 1 => entry 3557 c398_112_54 c395_108_53
  | 2 => entry 4695 c398_112_54 c395_108_53
  | _ => entry 5772 c364_112_54 c361_108_53
private def pr3_4_1i : List AQInterval := [⟨0,351,13,389693,529480,43651905384,34772461780,0⟩, ⟨0,364,13,529481,668002,0,0,0⟩, ⟨1,330,11,668003,785361,201562826305,194763759775,0⟩, ⟨2,336,11,785362,954681,8104347101,1827121853,0⟩, ⟨2,342,10,954682,1177162,169324087864,163264318456,0⟩, ⟨3,260,0,1177163,8400000,1421280000000,1420796764800,0⟩]
private theorem pr3_4_1ok : Graded 3 4 1 :=
  ⟨4, pr3_4_1, pr3_4_1i, by decide +kernel⟩

private def pr4_4_1 : Nat → Ticket 4 4 1
  | 0 => entry 578 c450_128_63 c446_124_62
  | 1 => entry 3912 c434_128_63 c430_124_62
  | 2 => entry 4024 c450_128_63 c446_124_62
  | 3 => entry 5163 c434_128_63 c430_124_62
  | _ => entry 3371 c356_128_63 c352_124_62
private def pr4_4_1i : List AQInterval := [⟨0, 386, 14, 520764, 736560, 50508830386, 37572129500, 0⟩, ⟨1, 368, 13, 736561, 828623, 52064841879, 41254146561, 0⟩, ⟨2, 382, 12, 828624, 945340, 262664893469, 251863764578, 0⟩, ⟨1, 379, 12, 945341, 1083771, 109722953939, 99581441096, 0⟩, ⟨3, 381, 11, 1083772, 1296528, 169595120015, 160404895773, 0⟩, ⟨3, 354, 6, 1296529, 1753692, 1048110228087, 1042782560007, 0⟩, ⟨4, 262, 0, 1753693, 8400000, 0, 0, 0⟩]
private theorem pr4_4_1ok : Graded 4 4 1 :=
  ⟨5, pr4_4_1, pr4_4_1i, by decide +kernel⟩

private def pr5_4_1 : Nat → Ticket 5 4 1
  | 0 => entry 573 c450_123_60 c445_119_59
  | 1 => entry 3904 c437_123_60 c432_119_59
  | 2 => entry 4623 c380_123_60 c375_119_59
  | 3 => entry 4961 c417_123_60 c412_119_59
  | _ => entry 5637 c342_123_60 c337_119_59
private def pr5_4_1i : List AQInterval := [⟨0, 384, 13, 651835, 777830, 2327176118, 0, 0⟩, ⟨0, 393, 13, 777831, 887581, 13670170108, 2575483823, 0⟩, ⟨1, 376, 12, 887582, 989773, 36974984850, 27641953740, 0⟩, ⟨2, 335, 11, 989774, 1114768, 133499035961, 126131576012, 0⟩, ⟨3, 370, 11, 1114769, 1293582, 80759301031, 72582863170, 0⟩, ⟨2, 350, 10, 1293583, 1539793, 99744449795, 93038720048, 0⟩, ⟨4, 246, 0, 1539794, 8400000, 1534077650000, 1533556063599, 0⟩]
private theorem pr5_4_1ok : Graded 5 4 1 :=
  ⟨5, pr5_4_1, pr5_4_1i, by decide +kernel⟩

private def pr6_4_1 : Nat → Ticket 6 4 1
  | 0 => entry 543 c431_112_54 c425_108_53
  | 1 => entry 3557 c398_112_54 c392_108_53
  | 2 => entry 3784 c431_112_54 c425_108_53
  | 3 => entry 4373 c364_112_54 c358_108_53
  | 4 => entry 4521 c380_112_54 c374_108_53
  | 5 => entry 5247 c321_112_54 c315_108_53
  | 6 => entry 2943 c311_112_54 c305_108_53
  | _ => entry 5447 c321_112_54 c315_108_53
private def pr6_4_1i : List AQInterval := [⟨0, 375, 12, 782906, 884783, 1286861535, 0, 0⟩, ⟨1, 343, 11, 884784, 947641, 119096555184, 112268701483, 0⟩, ⟨1, 346, 11, 947642, 1023726, 22086490171, 15519324602, 0⟩, ⟨2, 375, 11, 1023727, 1113571, 62451404995, 0, 0⟩, ⟨3, 325, 10, 1113572, 1255339, 40429814566, 35114354407, 0⟩, ⟨4, 347, 10, 1255340, 1456845, 0, 0, 0⟩, ⟨7, 287, 7, 1456846, 1803846, 232192546201, 228994464007, 0⟩, ⟨6, 228, 0, 1803847, 8400000, 0, 0, 0⟩]
private theorem pr6_4_1ok : Graded 6 4 1 :=
  ⟨8, pr6_4_1, pr6_4_1i, by decide +kernel⟩

private def pr7_4_1 : Nat → Ticket 7 4 1
  | 0 => entry 582 c450_132_66 c443_128_65
  | 1 => entry 3072 c450_132_66 c443_128_65
  | 2 => entry 4035 c447_132_66 c440_128_65
  | 3 => entry 5159 c429_132_66 c422_128_65
  | 4 => entry 4862 c397_132_66 c390_128_65
  | 5 => entry 4585 c367_132_66 c360_128_65
  | _ => entry 4535 c447_132_66 c440_128_65
private def pr7_4_1i : List AQInterval := [⟨0, 403, 13, 913977, 1013088, 11285629898, 0, 0⟩, ⟨1, 404, 13, 1013089, 1047512, 13428772090, 977450921, 0⟩, ⟨1, 403, 13, 1047513, 1081643, 11285629898, 0, 0⟩, ⟨6, 394, 12, 1081644, 1162731, 41515706132, 30719985672, 0⟩, ⟨2, 402, 12, 1162732, 1260517, 62561876123, 51415422628, 0⟩, ⟨3, 397, 12, 1260518, 1394666, 0, 0, 0⟩, ⟨3, 397, 11, 1394667, 1603575, 0, 0, 0⟩, ⟨4, 369, 9, 1603576, 1894478, 208781646753, 201676862848, 0⟩, ⟨5, 266, 0, 1894479, 8400000, 1904289600000, 1903642141536, 0⟩]
private theorem pr7_4_1ok : Graded 7 4 1 :=
  ⟨7, pr7_4_1, pr7_4_1i, by decide +kernel⟩

private def pr8_4_1 : Nat → Ticket 8 4 1
  | 0 => entry 631 c494_137_68 c486_133_67
  | 1 => entry 712 c550_162_81 c542_158_80
  | 2 => entry 707 c550_157_78 c542_153_77
  | 3 => entry 2763 c508_137_68 c500_133_67
  | 4 => entry 2641 c494_142_71 c486_138_70
  | 5 => entry 2651 c508_142_71 c500_138_70
  | 6 => entry 3000 c508_142_71 c500_138_70
  | 7 => entry 2756 c508_142_71 c500_138_70
  | 8 => entry 3078 c508_147_73 c500_143_72
  | 9 => entry 3057 c508_147_73 c500_143_72
  | 10 => entry 3184 c395_123_60 c387_119_59
  | 11 => entry 3218 c395_123_60 c387_119_59
  | 12 => entry 3072 c395_123_60 c387_119_59
  | 13 => entry 3203 c299_96_46 c291_92_45
  | 14 => entry 3342 c275_90_42 c267_86_41
  | 15 => entry 3916 c275_90_42 c267_86_41
  | 16 => entry 4339 c275_90_42 c267_86_41
  | 17 => entry 4270 c299_96_46 c291_92_45
  | 18 => entry 3684 c395_123_60 c387_119_59
  | 19 => entry 732 c570_162_79 c562_158_78
  | 20 => entry 831 c560_158_79 c552_154_78
  | 21 => entry 844 c560_158_79 c552_154_78
  | 22 => entry 1017 c560_158_79 c552_154_78
  | 23 => entry 1318 c560_158_79 c552_154_78
  | _ => entry 3393 c494_137_68 c486_133_67
private def pr8_4_1i : List AQInterval := [⟨19, 514, 16, 1045048, 1076841, 0, 0, 0⟩, ⟨20, 500, 15, 1076842, 1077152, 0, 0, 0⟩, ⟨21, 500, 15, 1077153, 1077728, 0, 0, 0⟩, ⟨22, 500, 15, 1077729, 1085389, 0, 0, 0⟩, ⟨23, 502, 15, 1085390, 1125503, 490404231, 0, 0⟩, ⟨24, 439, 13, 1125504, 1143795, 0, 0, 0⟩, ⟨3, 451, 13, 1143796, 1153525, 22733957186, 7750712882, 0⟩, ⟨3, 452, 13, 1153526, 1172294, 25076844399, 10042636679, 0⟩, ⟨3, 454, 13, 1172295, 1194061, 29779068836, 14642937480, 0⟩, ⟨4, 446, 13, 1194062, 1219039, 101780040199, 86077197319, 0⟩, ⟨9, 457, 13, 1219040, 1247477, 232708293028, 215365194234, 0⟩, ⟨18, 360, 11, 1247478, 1263516, 0, 0, 0⟩, ⟨18, 361, 11, 1263517, 1288569, 0, 0, 0⟩, ⟨10, 364, 11, 1288570, 1316567, 0, 0, 0⟩, ⟨13, 274, 8, 1316568, 1390158, 16648908135, 14092946286, 0⟩, ⟨15, 251, 7, 1390159, 1518557, 57558630019, 55725344494, 0⟩, ⟨15, 257, 7, 1518558, 1721118, 0, 0, 0⟩, ⟨16, 255, 6, 1721119, 2065179, 36075335526, 34573354552, 0⟩, ⟨17, 216, 0, 2065180, 8400000, 824976900000, 824696407854, 0⟩]
private theorem pr8_4_1ok : Graded 8 4 1 :=
  ⟨25, pr8_4_1, pr8_4_1i, by decide +kernel⟩

private def pr14_4_1 : Nat → Ticket 14 4 1
  | 0 => entry 704 c522_182_91 c508_178_90
  | 1 => entry 3450 c345_112_54 c331_108_53
  | 2 => entry 3593 c275_90_42 c261_86_41
  | 3 => entry 4043 c299_96_46 c285_92_45
  | 4 => entry 5148 c275_90_42 c261_86_41
  | 5 => entry 5940 c299_96_46 c285_92_45
  | 6 => entry 2204 c522_182_91 c508_178_90
  | 7 => entry 3650 c345_112_54 c331_108_53
  | 8 => entry 900 c560_190_91 c546_186_90
  | _ => entry 6260 c522_182_91 c508_178_90
private def pr14_4_1i : List AQInterval := [⟨8, 557, 14, 1831474, 1906359, 22888370667, 0, 0⟩, ⟨9, 510, 13, 1906360, 1926631, 0, 0, 0⟩, ⟨6, 525, 13, 1926632, 2008569, 83049202150, 56895372154, 0⟩, ⟨6, 518, 12, 2008570, 2088311, 190955144619, 167435260470, 0⟩, ⟨7, 329, 7, 2088312, 2209781, 130336017975, 126790464264, 0⟩, ⟨4, 258, 5, 2209782, 2458920, 89479359705, 88178290477, 0⟩, ⟨3, 284, 5, 2458921, 2884990, 98115234746, 96511636952, 0⟩, ⟨5, 244, 2, 2884991, 4220648, 477627316274, 476838725646, 0⟩, ⟨5, 220, 0, 4220649, 8400000, 0, 0, 0⟩]
private theorem pr14_4_1ok : Graded 14 4 1 :=
  ⟨10, pr14_4_1, pr14_4_1i, by decide +kernel⟩

private def pr15_4_1 : Nat → Ticket 15 4 1
  | 0 => entry 704 c522_182_91 c507_178_90
  | 1 => entry 3232 c299_96_46 c284_92_45
  | 2 => entry 3911 c275_90_42 c260_86_41
  | 3 => entry 4446 c275_90_42 c260_86_41
  | 4 => entry 3709 c299_96_46 c284_92_45
  | 5 => entry 1204 c522_182_91 c507_178_90
  | 6 => entry 4646 c275_90_42 c260_86_41
  | _ => entry 1340 c550_190_95 c535_186_94
private def pr15_4_1i : List AQInterval := [⟨7, 546, 13, 1962545, 2022402, 0, 0, 0⟩, ⟨5, 521, 12, 2022403, 2132052, 207282651079, 183522677018, 0⟩, ⟨5, 529, 12, 2132053, 2259993, 0, 0, 0⟩, ⟨1, 291, 6, 2259994, 2431268, 44236327677, 0, 0⟩, ⟨2, 265, 5, 2431269, 2780444, 27446441030, 26191491680, 0⟩, ⟨6, 259, 4, 2780445, 3479354, 66578982193, 65583316333, 0⟩, ⟨4, 220, 0, 3479355, 8400000, 0, 0, 0⟩]
private theorem pr15_4_1ok : Graded 15 4 1 :=
  ⟨8, pr15_4_1, pr15_4_1i, by decide +kernel⟩

private def pr16_4_1 : Nat → Ticket 16 4 1
  | 0 => entry 484 c356_128_63 c340_124_62
  | 1 => entry 3371 c356_128_63 c340_124_62
  | 2 => entry 4449 c356_128_63 c340_124_62
  | 3 => entry 5872 c356_128_63 c340_124_62
  | 4 => entry 1984 c356_128_63 c340_124_62
  | _ => entry 6372 c356_128_63 c340_124_62
private def pr16_4_1i : List AQInterval := [⟨4, 355, 8, 2093616, 2210571, 97903680315, 92501362464, 0⟩, ⟨1, 363, 8, 2210572, 2373790, 18675780315, 13300399950, 0⟩, ⟨1, 351, 7, 2373791, 2627054, 23943355165, 19544838592, 0⟩, ⟨2, 346, 6, 2627055, 3097873, 208115903566, 204212791762, 0⟩, ⟨5, 326, 4, 3097874, 4222726, 540995018794, 538269295013, 0⟩, ⟨3, 262, 0, 4222727, 8400000, 0, 0, 0⟩]
private theorem pr16_4_1ok : Graded 16 4 1 :=
  ⟨6, pr16_4_1, pr16_4_1i, by decide +kernel⟩

private def pr17_4_1 : Nat → Ticket 17 4 1
  | 0 => entry 423 c311_112_54 c294_108_53
  | 1 => entry 3884 c311_112_54 c294_108_53
  | 2 => entry 5126 c311_112_54 c294_108_53
  | _ => entry 5326 c311_112_54 c294_108_53
private def pr17_4_1i : List AQInterval := [⟨1, 320, 7, 2224687, 2399820, 9687396241, 6485097724, 0⟩, ⟨1, 304, 6, 2399821, 2664972, 23038608105, 20520399006, 0⟩, ⟨1, 299, 5, 2664973, 3118325, 174169910510, 171961789316, 0⟩, ⟨3, 294, 4, 3118326, 4084099, 187504418121, 185777243791, 0⟩, ⟨2, 228, 0, 4084100, 8400000, 0, 0, 0⟩]
private theorem pr17_4_1ok : Graded 17 4 1 :=
  ⟨4, pr17_4_1, pr17_4_1i, by decide +kernel⟩

private def pr18_4_1 : Nat → Ticket 18 4 1
  | 0 => entry 433 c321_112_54 c303_108_53
  | 1 => entry 3884 c311_112_54 c293_108_53
  | 2 => entry 5126 c311_112_54 c293_108_53
  | 3 => entry 1735 c321_112_54 c303_108_53
  | _ => entry 5326 c311_112_54 c293_108_53
private def pr18_4_1i : List AQInterval := [⟨3, 330, 7, 2355758, 2486386, 0, 0, 0⟩, ⟨1, 307, 6, 2486387, 2746201, 33702851025, 31135409943, 0⟩, ⟨1, 301, 5, 2746202, 3195152, 117856907916, 115705809754, 0⟩, ⟨4, 296, 4, 3195153, 4149607, 197675192669, 195924224118, 0⟩, ⟨2, 228, 0, 4149608, 8400000, 0, 0, 0⟩]
private theorem pr18_4_1ok : Graded 18 4 1 :=
  ⟨5, pr18_4_1, pr18_4_1i, by decide +kernel⟩

private def pr19_4_1 : Nat → Ticket 19 4 1
  | 0 => entry 465 c342_123_60 c323_119_59
  | 1 => entry 4271 c342_123_60 c323_119_59
  | _ => entry 7440 c342_123_60 c323_119_59
private def pr19_4_1i : List AQInterval := [⟨0, 354, 7, 2486829, 2729980, 10614433485, 6442826520, 0⟩, ⟨1, 338, 6, 2729981, 3094748, 45987683883, 42643318372, 0⟩, ⟨1, 336, 5, 3094749, 3735890, 197452842505, 194543268025, 0⟩, ⟨2, 266, 1, 3735891, 8400000, 1162748730927, 1161778856787, 0⟩]
private theorem pr19_4_1ok : Graded 19 4 1 :=
  ⟨3, pr19_4_1, pr19_4_1i, by decide +kernel⟩

private def pr20_4_1 : Nat → Ticket 20 4 1
  | 0 => entry 423 c311_112_54 c291_108_53
  | 1 => entry 3884 c311_112_54 c291_108_53
  | _ => entry 5126 c311_112_54 c291_108_53
private def pr20_4_1i : List AQInterval := [⟨0, 321, 6, 2617900, 2891146, 11650300942, 8970440560, 0⟩, ⟨1, 305, 5, 2891147, 3337570, 69884023790, 67761919740, 0⟩, ⟨2, 299, 4, 3337571, 4259319, 156486755381, 154759948591, 0⟩, ⟨2, 228, 0, 4259320, 8400000, 0, 0, 0⟩]
private theorem pr20_4_1ok : Graded 20 4 1 :=
  ⟨3, pr20_4_1, pr20_4_1i, by decide +kernel⟩

private def pr21_4_1 : Nat → Ticket 21 4 1
  | 0 => entry 465 c342_123_60 c321_119_59
  | 1 => entry 4271 c342_123_60 c321_119_59
  | 2 => entry 5637 c342_123_60 c321_119_59
  | _ => entry 6137 c342_123_60 c321_119_59
private def pr21_4_1i : List AQInterval := [⟨1, 347, 6, 2748971, 3022875, 170993245447, 167335968365, 0⟩, ⟨1, 331, 5, 3022876, 3496446, 244979242505, 242053509049, 0⟩, ⟨3, 324, 4, 3496447, 4450915, 347646776777, 345272819937, 0⟩, ⟨2, 251, 0, 4450916, 8400000, 0, 0, 0⟩]
private theorem pr21_4_1ok : Graded 21 4 1 :=
  ⟨4, pr21_4_1, pr21_4_1i, by decide +kernel⟩

private def pr22_4_1 : Nat → Ticket 22 4 1
  | 0 => entry 499 c367_132_66 c345_128_65
  | 1 => entry 4585 c367_132_66 c345_128_65
  | _ => entry 6052 c367_132_66 c345_128_65
private def pr22_4_1i : List AQInterval := [⟨0, 388, 7, 2880042, 3145526, 0, 0, 0⟩, ⟨1, 380, 6, 3145527, 3526318, 211076081231, 206514917022, 0⟩, ⟨1, 365, 5, 3526319, 4252742, 151298094420, 147806493184, 0⟩, ⟨2, 288, 1, 4252743, 8400000, 1424987408339, 1423790475178, 0⟩]
private theorem pr22_4_1ok : Graded 22 4 1 :=
  ⟨3, pr22_4_1, pr22_4_1i, by decide +kernel⟩

private def pr23_4_1 : Nat → Ticket 23 4 1
  | 0 => entry 465 c342_123_60 c319_119_59
  | 1 => entry 4271 c342_123_60 c319_119_59
  | _ => entry 5637 c342_123_60 c319_119_59
private def pr23_4_1i : List AQInterval := [⟨0, 357, 6, 3011113, 3334420, 41849039770, 38271085810, 0⟩, ⟨1, 340, 5, 3334421, 3889059, 57555106959, 54784547293, 0⟩, ⟨2, 334, 4, 3889060, 5007054, 138033918610, 135804605539, 0⟩, ⟨2, 251, 0, 5007055, 8400000, 0, 0, 0⟩]
private theorem pr23_4_1ok : Graded 23 4 1 :=
  ⟨3, pr23_4_1, pr23_4_1i, by decide +kernel⟩

private def pr24_4_1 : Nat → Ticket 24 4 1
  | 0 => entry 499 c367_132_66 c343_128_65
  | 1 => entry 4585 c367_132_66 c343_128_65
  | _ => entry 6052 c367_132_66 c343_128_65
private def pr24_4_1i : List AQInterval := [⟨0, 381, 6, 3142184, 3536913, 110218908277, 105793544505, 0⟩, ⟨1, 364, 5, 3536914, 4176026, 142346966404, 138875973775, 0⟩, ⟨2, 359, 4, 4176027, 5438173, 182485884901, 179735124455, 0⟩, ⟨2, 270, 0, 5438174, 8400000, 0, 0, 0⟩]
private theorem pr24_4_1ok : Graded 24 4 1 :=
  ⟨3, pr24_4_1, pr24_4_1i, by decide +kernel⟩

private def pr25_4_1 : Nat → Ticket 25 4 1
  | 0 => entry 363 c267_96_46 c242_92_45
  | 1 => entry 4406 c267_96_46 c242_92_45
  | _ => entry 5815 c267_96_46 c242_92_45
private def pr25_4_1i : List AQInterval := [⟨1, 274, 4, 3273255, 3730298, 83588044140, 82396391570, 0⟩, ⟨1, 256, 3, 3730299, 4743684, 149550616268, 148673816040, 0⟩, ⟨2, 192, 0, 4743685, 8400000, 622021500000, 621810012690, 0⟩]
private theorem pr25_4_1ok : Graded 25 4 1 :=
  ⟨3, pr25_4_1, pr25_4_1i, by decide +kernel⟩

private def pr26_4_1 : Nat → Ticket 26 4 1
  | 0 => entry 363 c267_96_46 c241_92_45
  | _ => entry 4406 c267_96_46 c241_92_45
private def pr26_4_1i : List AQInterval := [⟨0, 279, 4, 3404326, 3927309, 60362985193, 59172080487, 0⟩, ⟨1, 258, 3, 3927310, 5047809, 61618365393, 60810713821, 0⟩, ⟨1, 197, 0, 5047810, 8400000, 637021550000, 636804962673, 0⟩]
private theorem pr26_4_1ok : Graded 26 4 1 :=
  ⟨2, pr26_4_1, pr26_4_1i, by decide +kernel⟩

private def pr27_4_1 : Nat → Ticket 27 4 1
  | 0 => entry 363 c267_96_46 c240_92_45
  | _ => entry 4406 c267_96_46 c240_92_45
private def pr27_4_1i : List AQInterval := [⟨0, 281, 4, 3535397, 4064665, 0, 0, 0⟩, ⟨1, 260, 3, 4064666, 5198849, 36985672479, 36192057739, 0⟩, ⟨1, 196, 0, 5198850, 8400000, 626808450000, 626595335127, 0⟩]
private theorem pr27_4_1ok : Graded 27 4 1 :=
  ⟨2, pr27_4_1, pr27_4_1i, by decide +kernel⟩

private def pr28_4_1 : Nat → Ticket 28 4 1
  | 0 => entry 499 c367_132_66 c339_128_65
  | 1 => entry 4585 c367_132_66 c339_128_65
  | _ => entry 7988 c367_132_66 c339_128_65
private def pr28_4_1i : List AQInterval := [⟨1, 377, 5, 3666468, 4171358, 300536828174, 296701855090, 0⟩, ⟨1, 359, 4, 4171359, 5090611, 259290864315, 256457591139, 0⟩, ⟨2, 322, 2, 5090612, 8400000, 898027229691, 896307422141, 0⟩]
private theorem pr28_4_1ok : Graded 28 4 1 :=
  ⟨3, pr28_4_1, pr28_4_1i, by decide +kernel⟩

private def pr29_4_1 : Nat → Ticket 29 4 1
  | 0 => entry 423 c311_112_54 c282_108_53
  | _ => entry 5126 c311_112_54 c282_108_53
private def pr29_4_1i : List AQInterval := [⟨1, 317, 4, 3797539, 4343109, 176221880370, 174348529789, 0⟩, ⟨1, 296, 3, 4343110, 5598816, 196728683806, 195410405716, 0⟩, ⟨1, 229, 0, 5598817, 8400000, 1021291200000, 1020943960992, 0⟩]
private theorem pr29_4_1ok : Graded 29 4 1 :=
  ⟨2, pr29_4_1, pr29_4_1i, by decide +kernel⟩

private def pr30_4_1 : Nat → Ticket 30 4 1
  | 0 => entry 499 c367_132_66 c337_128_65
  | 1 => entry 4585 c367_132_66 c337_128_65
  | _ => entry 7988 c367_132_66 c337_128_65
private def pr30_4_1i : List AQInterval := [⟨0, 385, 5, 3928610, 4484159, 85657677056, 82014719652, 0⟩, ⟨1, 366, 4, 4484160, 5477484, 73939402617, 71239702266, 0⟩, ⟨2, 295, 1, 5477485, 8400000, 1285456158339, 1284306665803, 0⟩]
private theorem pr30_4_1ok : Graded 30 4 1 :=
  ⟨3, pr30_4_1, pr30_4_1i, by decide +kernel⟩

private def pr31_4_1 : Nat → Ticket 31 4 1
  | 0 => entry 423 c311_112_54 c280_108_53
  | 1 => entry 5126 c311_112_54 c280_108_53
  | _ => entry 6766 c311_112_54 c280_108_53
private def pr31_4_1i : List AQInterval := [⟨0, 324, 4, 4059681, 4686732, 50565092060, 48783754319, 0⟩, ⟨1, 303, 3, 4686733, 6122302, 100801702951, 99531337695, 0⟩, ⟨2, 228, 0, 6122303, 8400000, 0, 0, 0⟩]
private theorem pr31_4_1ok : Graded 31 4 1 :=
  ⟨3, pr31_4_1, pr31_4_1i, by decide +kernel⟩

private def pr32_4_1 : Nat → Ticket 32 4 1
  | 0 => entry 465 c342_123_60 c310_119_59
  | _ => entry 5637 c342_123_60 c310_119_59
private def pr32_4_1i : List AQInterval := [⟨1, 349, 4, 4190752, 4815138, 278133582221, 275627810356, 0⟩, ⟨1, 328, 3, 4815139, 6277333, 335577876873, 333767400400, 0⟩, ⟨1, 252, 0, 6277334, 8400000, 1352098350000, 1351638636561, 0⟩]
private theorem pr32_4_1ok : Graded 32 4 1 :=
  ⟨2, pr32_4_1, pr32_4_1i, by decide +kernel⟩

private def pr33_4_1 : Nat → Ticket 33 4 1
  | 0 => entry 484 c356_128_63 c323_124_62
  | 1 => entry 4449 c356_128_63 c323_124_62
  | _ => entry 7751 c356_128_63 c323_124_62
private def pr33_4_1i : List AQInterval := [⟨1, 361, 4, 4321823, 4922070, 313594740060, 310803524646, 0⟩, ⟨2, 339, 3, 4922071, 6091900, 496030858799, 493911687878, 0⟩, ⟨2, 258, 0, 6091901, 8400000, 1508714100000, 1508201137206, 0⟩]
private theorem pr33_4_1ok : Graded 33 4 1 :=
  ⟨3, pr33_4_1, pr33_4_1i, by decide +kernel⟩

private def pr34_4_1 : Nat → Ticket 34 4 1
  | 0 => entry 465 c342_123_60 c308_119_59
  | 1 => entry 5637 c342_123_60 c308_119_59
  | _ => entry 7440 c342_123_60 c308_119_59
private def pr34_4_1i : List AQInterval := [⟨0, 357, 4, 4452894, 5173672, 131289191321, 128880566670, 0⟩, ⟨1, 334, 3, 5173673, 6783005, 158582995685, 156887678284, 0⟩, ⟨2, 251, 0, 6783006, 8400000, 0, 0, 0⟩]
private theorem pr34_4_1ok : Graded 34 4 1 :=
  ⟨3, pr34_4_1, pr34_4_1i, by decide +kernel⟩

private def pr35_4_1 : Nat → Ticket 35 4 1
  | 0 => entry 465 c342_123_60 c307_119_59
  | 1 => entry 5637 c342_123_60 c307_119_59
  | _ => entry 7440 c342_123_60 c307_119_59
private def pr35_4_1i : List AQInterval := [⟨0, 360, 4, 4583965, 5328345, 82881556211, 80501287271, 0⟩, ⟨1, 336, 3, 5328346, 6989252, 62442191953, 60816530573, 0⟩, ⟨2, 251, 0, 6989253, 8400000, 0, 0, 0⟩]
private theorem pr35_4_1ok : Graded 35 4 1 :=
  ⟨3, pr35_4_1, pr35_4_1i, by decide +kernel⟩

private def pr36_4_1 : Nat → Ticket 36 4 1
  | 0 => entry 484 c356_128_63 c320_124_62
  | 1 => entry 4449 c356_128_63 c320_124_62
  | _ => entry 5872 c356_128_63 c320_124_62
private def pr36_4_1i : List AQInterval := [⟨0, 373, 4, 4715036, 5511651, 106407054466, 103737743281, 0⟩, ⟨1, 352, 3, 5511652, 7066733, 180689157452, 178756025691, 0⟩, ⟨2, 262, 0, 7066734, 8400000, 0, 0, 0⟩]
private theorem pr36_4_1ok : Graded 36 4 1 :=
  ⟨3, pr36_4_1, pr36_4_1i, by decide +kernel⟩

private def pr37_4_1 : Nat → Ticket 37 4 1
  | 0 => entry 465 c342_123_60 c305_119_59
  | 1 => entry 5637 c342_123_60 c305_119_59
  | _ => entry 7440 c342_123_60 c305_119_59
private def pr37_4_1i : List AQInterval := [⟨0, 365, 4, 4846107, 5573858, 0, 0, 0⟩, ⟨1, 340, 3, 5573859, 7217007, 34709830360, 0, 0⟩, ⟨2, 251, 0, 7217008, 8400000, 0, 0, 0⟩]
private theorem pr37_4_1ok : Graded 37 4 1 :=
  ⟨3, pr37_4_1, pr37_4_1i, by decide +kernel⟩

private def pr38_4_1 : Nat → Ticket 38 4 1
  | 0 => entry 2943 c311_112_54 c273_108_53
  | 1 => entry 5126 c311_112_54 c273_108_53
  | _ => entry 8931 c311_112_54 c273_108_53
private def pr38_4_1i : List AQInterval := [⟨0, 308, 3, 4977178, 5930849, 79874933805, 78596385990, 0⟩, ⟨2, 290, 2, 5930850, 8304956, 342224714761, 341241252028, 0⟩, ⟨2, 228, 0, 8304957, 8400000, 0, 0, 0⟩]
private theorem pr38_4_1ok : Graded 38 4 1 :=
  ⟨3, pr38_4_1, pr38_4_1i, by decide +kernel⟩

private def pr39_4_1 : Nat → Ticket 39 4 1
  | 0 => entry 423 c311_112_54 c272_108_53
  | _ => entry 5126 c311_112_54 c272_108_53
private def pr39_4_1i : List AQInterval := [⟨0, 319, 3, 5108249, 6086804, 133290330075, 131910740720, 0⟩, ⟨1, 294, 2, 6086805, 8400000, 267903627342, 266955485203, 0⟩]
private theorem pr39_4_1ok : Graded 39 4 1 :=
  ⟨2, pr39_4_1, pr39_4_1i, by decide +kernel⟩

private def pr40_4_1 : Nat → Ticket 40 4 1
  | 0 => entry 3338 c267_96_46 c227_92_45
  | _ => entry 3838 c267_96_46 c227_92_45
private def pr40_4_1i : List AQInterval := [⟨1, 249, 2, 5239320, 6466060, 179283167807, 178677139091, 0⟩, ⟨0, 268, 2, 6466061, 8400000, 0, 0, 0⟩]
private theorem pr40_4_1ok : Graded 40 4 1 :=
  ⟨2, pr40_4_1, pr40_4_1i, by decide +kernel⟩

private def pr41_4_1 : Nat → Ticket 41 4 1
  | 0 => entry 2452 c342_123_60 c301_119_59
  | _ => entry 5637 c342_123_60 c301_119_59
private def pr41_4_1i : List AQInterval := [⟨0, 338, 3, 5370391, 6351773, 179664799720, 177925589254, 0⟩, ⟨1, 318, 2, 6351774, 8400000, 517109000557, 515775078047, 0⟩]
private theorem pr41_4_1ok : Graded 41 4 1 :=
  ⟨2, pr41_4_1, pr41_4_1i, by decide +kernel⟩

private def pr42_4_1 : Nat → Ticket 42 4 1
  | 0 => entry 3236 c342_123_60 c300_119_59
  | _ => entry 4271 c342_123_60 c300_119_59
private def pr42_4_1i : List AQInterval := [⟨0, 339, 3, 5501462, 6589221, 79646507226, 77987249494, 0⟩, ⟨1, 323, 2, 6589222, 8400000, 512202178094, 510851975959, 0⟩]
private theorem pr42_4_1ok : Graded 42 4 1 :=
  ⟨2, pr42_4_1, pr42_4_1i, by decide +kernel⟩

private def pr43_4_1 : Nat → Ticket 43 4 1
  | 0 => entry 465 c342_123_60 c299_119_59
  | _ => entry 3236 c342_123_60 c299_119_59
private def pr43_4_1i : List AQInterval := [⟨0, 352, 3, 5632533, 6740902, 210245225410, 208396293068, 0⟩, ⟨1, 326, 2, 6740903, 8400000, 493308170649, 491958443919, 0⟩]
private theorem pr43_4_1ok : Graded 43 4 1 :=
  ⟨2, pr43_4_1, pr43_4_1i, by decide +kernel⟩

private def pr44_4_1 : Nat → Ticket 44 4 1
  | 0 => entry 465 c342_123_60 c298_119_59
  | _ => entry 3236 c342_123_60 c298_119_59
private def pr44_4_1i : List AQInterval := [⟨0, 354, 3, 5763604, 6908156, 170024986560, 168198638752, 0⟩, ⟨1, 329, 2, 6908157, 8400000, 474383613226, 473034389866, 0⟩]
private theorem pr44_4_1ok : Graded 44 4 1 :=
  ⟨2, pr44_4_1, pr44_4_1i, by decide +kernel⟩

private def pr45_4_1 : Nat → Ticket 45 4 1
  | 0 => entry 465 c342_123_60 c297_119_59
  | _ => entry 4271 c342_123_60 c297_119_59
private def pr45_4_1i : List AQInterval := [⟨0, 355, 3, 5894675, 7059507, 73214442791, 71465938357, 0⟩, ⟨1, 330, 2, 7059508, 8400000, 441702170649, 440369989959, 0⟩]
private theorem pr45_4_1ok : Graded 45 4 1 :=
  ⟨2, pr45_4_1, pr45_4_1i, by decide +kernel⟩

private def pr46_4_1 : Nat → Ticket 46 4 1
  | 0 => entry 465 c342_123_60 c296_119_59
  | _ => entry 3236 c342_123_60 c296_119_59
private def pr46_4_1i : List AQInterval := [⟨0, 358, 3, 6025746, 7248715, 38810442791, 37073635717, 0⟩, ⟨1, 333, 2, 7248716, 8400000, 422777613226, 421445935906, 0⟩]
private theorem pr46_4_1ok : Graded 46 4 1 :=
  ⟨2, pr46_4_1, pr46_4_1i, by decide +kernel⟩

private def pr47_4_1 : Nat → Ticket 47 4 1
  | 0 => entry 465 c342_123_60 c295_119_59
  | _ => entry 4271 c342_123_60 c295_119_59
private def pr47_4_1i : List AQInterval := [⟨0, 360, 3, 6156817, 7363310, 0, 0, 0⟩, ⟨1, 334, 2, 7363311, 8400000, 390096170649, 388781535999, 0⟩]
private theorem pr47_4_1ok : Graded 47 4 1 :=
  ⟨2, pr47_4_1, pr47_4_1i, by decide +kernel⟩

private def pr48_4_1 : Nat → Ticket 48 4 1
  | 0 => entry 3181 c345_112_54 c297_108_53
  | _ => entry 4761 c395_123_60 c347_119_59
private def pr48_4_1i : List AQInterval := [⟨0, 354, 3, 6287888, 7121955, 0, 0, 0⟩, ⟨1, 407, 3, 7121956, 8400000, 164210706079, 162082329879, 0⟩]
private theorem pr48_4_1ok : Graded 48 4 1 :=
  ⟨2, pr48_4_1, pr48_4_1i, by decide +kernel⟩

private def pr49_4_1 : Nat → Ticket 49 4 1
  | 0 => entry 457 c345_112_54 c296_108_53
  | 1 => entry 3607 c395_123_60 c346_119_59
  | _ => entry 657 c345_112_54 c296_108_53
private def pr49_4_1i : List AQInterval := [⟨2, 365, 3, 6418959, 7276590, 75433083745, 73876348100, 0⟩, ⟨1, 411, 3, 7276591, 8400000, 136518294445, 134390038095, 0⟩]
private theorem pr49_4_1ok : Graded 49 4 1 :=
  ⟨3, pr49_4_1, pr49_4_1i, by decide +kernel⟩

private def pr50_4_1 : Nat → Ticket 50 4 1
  | 0 => entry 2943 c311_112_54 c261_108_53
  | _ => entry 5126 c311_112_54 c261_108_53
private def pr50_4_1i : List AQInterval := [⟨0, 297, 2, 6550030, 8276535, 149313259055, 148430776339, 0⟩, ⟨1, 275, 1, 8276536, 8400000, 503576240265, 502957795888, 0⟩]
private theorem pr50_4_1ok : Graded 50 4 1 :=
  ⟨2, pr50_4_1, pr50_4_1i, by decide +kernel⟩

private def pr51_4_1 : Nat → Ticket 51 4 1
  | _ => entry 2943 c311_112_54 c260_108_53
private def pr51_4_1i : List AQInterval := [⟨0, 299, 2, 6681101, 8400000, 127994059055, 127118824867, 0⟩]
private theorem pr51_4_1ok : Graded 51 4 1 :=
  ⟨1, pr51_4_1, pr51_4_1i, by decide +kernel⟩

private def pr52_4_1 : Nat → Ticket 52 4 1
  | _ => entry 1281 c311_112_54 c259_108_53
private def pr52_4_1i : List AQInterval := [⟨0, 303, 2, 6812172, 8400000, 117936046328, 117054062987, 0⟩]
private theorem pr52_4_1ok : Graded 52 4 1 :=
  ⟨1, pr52_4_1, pr52_4_1i, by decide +kernel⟩

private def pr53_4_1 : Nat → Ticket 53 4 1
  | 0 => entry 1858 c342_123_60 c289_119_59
  | _ => entry 2058 c342_123_60 c289_119_59
private def pr53_4_1i : List AQInterval := [⟨1, 325, 2, 6943243, 8400000, 358766023198, 357504026668, 0⟩]
private theorem pr53_4_1ok : Graded 53 4 1 :=
  ⟨2, pr53_4_1, pr53_4_1i, by decide +kernel⟩

private def pr54_4_1 : Nat → Ticket 54 4 1
  | _ => entry 2746 c299_96_46 c245_92_45
private def pr54_4_1i : List AQInterval := [⟨0, 296, 2, 7074314, 8400000, 94123756760, 93457954854, 0⟩]
private theorem pr54_4_1ok : Graded 54 4 1 :=
  ⟨1, pr54_4_1, pr54_4_1i, by decide +kernel⟩

private def pr55_4_1 : Nat → Ticket 55 4 1
  | _ => entry 1901 c299_96_46 c244_92_45
private def pr55_4_1i : List AQInterval := [⟨0, 297, 2, 7205385, 8400000, 51381971042, 50742112666, 0⟩]
private theorem pr55_4_1ok : Graded 55 4 1 :=
  ⟨1, pr55_4_1, pr55_4_1i, by decide +kernel⟩

private def pr56_4_1 : Nat → Ticket 56 4 1
  | _ => entry 740 c299_96_46 c243_92_45
private def pr56_4_1i : List AQInterval := [⟨0, 301, 2, 7336456, 8400000, 66910752014, 66250410473, 0⟩]
private theorem pr56_4_1ok : Graded 56 4 1 :=
  ⟨1, pr56_4_1, pr56_4_1i, by decide +kernel⟩

private def pr57_4_1 : Nat → Ticket 57 4 1
  | _ => entry 395 c299_96_46 c242_92_45
private def pr57_4_1i : List AQInterval := [⟨0, 304, 2, 7467527, 8400000, 77781837828, 77106465500, 0⟩]
private theorem pr57_4_1ok : Graded 57 4 1 :=
  ⟨1, pr57_4_1, pr57_4_1i, by decide +kernel⟩

private def pr58_4_1 : Nat → Ticket 58 4 1
  | _ => entry 395 c299_96_46 c241_92_45
private def pr58_4_1i : List AQInterval := [⟨0, 305, 2, 7598598, 8400000, 80693483119, 80013358339, 0⟩]
private theorem pr58_4_1ok : Graded 58 4 1 :=
  ⟨1, pr58_4_1, pr58_4_1i, by decide +kernel⟩

private def pr59_4_1 : Nat → Ticket 59 4 1
  | _ => entry 395 c299_96_46 c240_92_45
private def pr59_4_1i : List AQInterval := [⟨0, 306, 2, 7729669, 8400000, 0, 0, 0⟩]
private theorem pr59_4_1ok : Graded 59 4 1 :=
  ⟨1, pr59_4_1, pr59_4_1i, by decide +kernel⟩

private def pr60_4_1 : Nat → Ticket 60 4 1
  | _ => entry 395 c299_96_46 c239_92_45
private def pr60_4_1i : List AQInterval := [⟨0, 307, 2, 7860740, 8400000, 0, 0, 0⟩]
private theorem pr60_4_1ok : Graded 60 4 1 :=
  ⟨1, pr60_4_1, pr60_4_1i, by decide +kernel⟩

theorem group_4_1 (d : Nat) (h1 : 3 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 4 1) : Graded d 4 1 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact pr3_4_1ok
  | 4 => exact pr4_4_1ok
  | 5 => exact pr5_4_1ok
  | 6 => exact pr6_4_1ok
  | 7 => exact pr7_4_1ok
  | 8 => exact pr8_4_1ok
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => omega
  | 13 => omega
  | 14 => exact pr14_4_1ok
  | 15 => exact pr15_4_1ok
  | 16 => exact pr16_4_1ok
  | 17 => exact pr17_4_1ok
  | 18 => exact pr18_4_1ok
  | 19 => exact pr19_4_1ok
  | 20 => exact pr20_4_1ok
  | 21 => exact pr21_4_1ok
  | 22 => exact pr22_4_1ok
  | 23 => exact pr23_4_1ok
  | 24 => exact pr24_4_1ok
  | 25 => exact pr25_4_1ok
  | 26 => exact pr26_4_1ok
  | 27 => exact pr27_4_1ok
  | 28 => exact pr28_4_1ok
  | 29 => exact pr29_4_1ok
  | 30 => exact pr30_4_1ok
  | 31 => exact pr31_4_1ok
  | 32 => exact pr32_4_1ok
  | 33 => exact pr33_4_1ok
  | 34 => exact pr34_4_1ok
  | 35 => exact pr35_4_1ok
  | 36 => exact pr36_4_1ok
  | 37 => exact pr37_4_1ok
  | 38 => exact pr38_4_1ok
  | 39 => exact pr39_4_1ok
  | 40 => exact pr40_4_1ok
  | 41 => exact pr41_4_1ok
  | 42 => exact pr42_4_1ok
  | 43 => exact pr43_4_1ok
  | 44 => exact pr44_4_1ok
  | 45 => exact pr45_4_1ok
  | 46 => exact pr46_4_1ok
  | 47 => exact pr47_4_1ok
  | 48 => exact pr48_4_1ok
  | 49 => exact pr49_4_1ok
  | 50 => exact pr50_4_1ok
  | 51 => exact pr51_4_1ok
  | 52 => exact pr52_4_1ok
  | 53 => exact pr53_4_1ok
  | 54 => exact pr54_4_1ok
  | 55 => exact pr55_4_1ok
  | 56 => exact pr56_4_1ok
  | 57 => exact pr57_4_1ok
  | 58 => exact pr58_4_1ok
  | 59 => exact pr59_4_1ok
  | 60 => exact pr60_4_1ok
  | _ + 61 => omega

end
end Koala7049
