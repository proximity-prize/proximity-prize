import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R22
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R5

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
private def pr3_4_1i : List AQInterval := [⟨0, 350, 13, 389700, 529480, 40144676093, 34352377924, 0⟩, ⟨0, 357, 12, 529481, 668002, 88264079814, 77665375083, 0⟩, ⟨1, 329, 11, 668003, 785361, 98952595071, 89939755423, 0⟩, ⟨2, 335, 11, 785362, 954681, 6707299969, 0, 0⟩, ⟨2, 341, 10, 954682, 1177162, 70018716416, 62728705316, 0⟩, ⟨3, 268, 1, 1177163, 8400000, 1267916805598, 1266596852730, 0⟩]
private theorem pr3_4_1ok : Graded 3 4 1 :=
  ⟨4, pr3_4_1, pr3_4_1i, by decide +kernel⟩

private def pr4_4_1 : Nat → Ticket 4 4 1
  | 0 => entry 578 c450_128_63 c446_124_62
  | 1 => entry 3912 c434_128_63 c430_124_62
  | 2 => entry 4024 c450_128_63 c446_124_62
  | 3 => entry 5163 c434_128_63 c430_124_62
  | _ => entry 3371 c356_128_63 c352_124_62
private def pr4_4_1i : List AQInterval := [⟨0, 385, 14, 520771, 736560, 19514682761, 1167457429, 0⟩, ⟨1, 367, 13, 736561, 828623, 50391439213, 35117085863, 0⟩, ⟨2, 381, 12, 828624, 945340, 123528170770, 100600940243, 0⟩, ⟨1, 378, 12, 945341, 1083771, 0, 0, 0⟩, ⟨3, 380, 11, 1083772, 1296528, 33771032742, 16035064934, 0⟩, ⟨3, 364, 7, 1296529, 1753692, 822935423077, 813928456033, 0⟩, ⟨4, 262, 0, 1753693, 8400000, 0, 0, 0⟩]
private theorem pr4_4_1ok : Graded 4 4 1 :=
  ⟨5, pr4_4_1, pr4_4_1i, by decide +kernel⟩

private def pr5_4_1 : Nat → Ticket 5 4 1
  | 0 => entry 573 c450_123_60 c445_119_59
  | 1 => entry 3904 c437_123_60 c432_119_59
  | 2 => entry 4623 c380_123_60 c375_119_59
  | 3 => entry 4961 c417_123_60 c412_119_59
  | _ => entry 5637 c342_123_60 c337_119_59
private def pr5_4_1i : List AQInterval := [⟨0, 383, 13, 651842, 777830, 0, 0, 0⟩, ⟨0, 392, 13, 777831, 887581, 12285522945, 0, 0⟩, ⟨1, 375, 12, 887582, 989773, 35247111641, 22231811647, 0⟩, ⟨2, 334, 11, 989774, 1114768, 68751221756, 57987553295, 0⟩, ⟨3, 369, 11, 1114769, 1293582, 0, 0, 0⟩, ⟨2, 340, 9, 1293583, 1539793, 249406742970, 237064224901, 0⟩, ⟨4, 246, 0, 1539794, 8400000, 1420259995727, 1420014605426, 0⟩]
private theorem pr5_4_1ok : Graded 5 4 1 :=
  ⟨5, pr5_4_1, pr5_4_1i, by decide +kernel⟩

private def pr6_4_1 : Nat → Ticket 6 4 1
  | 0 => entry 543 c431_112_54 c425_108_53
  | 1 => entry 3557 c398_112_54 c392_108_53
  | 2 => entry 3784 c431_112_54 c425_108_53
  | 3 => entry 4373 c364_112_54 c358_108_53
  | 4 => entry 4521 c380_112_54 c374_108_53
  | 5 => entry 5247 c321_112_54 c315_108_53
  | _ => entry 2943 c311_112_54 c305_108_53
private def pr6_4_1i : List AQInterval := [⟨0, 374, 12, 782913, 884783, 0, 0, 0⟩, ⟨1, 341, 11, 884784, 947641, 15071199841, 5899151607, 0⟩, ⟨1, 345, 11, 947642, 1023726, 20669364203, 11743314956, 0⟩, ⟨2, 374, 11, 1023727, 1113571, 0, 0, 0⟩, ⟨3, 324, 10, 1113572, 1255339, 0, 0, 0⟩, ⟨4, 337, 9, 1255340, 1456845, 106369493474, 96731766537, 0⟩, ⟨5, 287, 7, 1456846, 1803846, 210214331815, 204038043024, 0⟩, ⟨6, 228, 0, 1803847, 8400000, 0, 0, 0⟩]
private theorem pr6_4_1ok : Graded 6 4 1 :=
  ⟨7, pr6_4_1, pr6_4_1i, by decide +kernel⟩

private def pr7_4_1 : Nat → Ticket 7 4 1
  | 0 => entry 582 c450_132_66 c443_128_65
  | 1 => entry 3072 c450_132_66 c443_128_65
  | 2 => entry 4035 c447_132_66 c440_128_65
  | 3 => entry 5159 c429_132_66 c422_128_65
  | 4 => entry 4862 c397_132_66 c390_128_65
  | _ => entry 4585 c367_132_66 c360_128_65
private def pr7_4_1i : List AQInterval := [⟨0, 402, 13, 913984, 1013088, 4540883845, 0, 0⟩, ⟨0, 406, 13, 1013089, 1047512, 17755203098, 0, 0⟩, ⟨1, 402, 13, 1047513, 1081643, 0, 0, 0⟩, ⟨2, 395, 12, 1081644, 1162731, 44063642972, 28426395652, 0⟩, ⟨2, 401, 12, 1162732, 1260517, 0, 0, 0⟩, ⟨2, 401, 11, 1260518, 1394666, 130403177058, 116552965322, 0⟩, ⟨3, 387, 10, 1394667, 1603575, 171463674095, 135484270258, 0⟩, ⟨4, 368, 9, 1603576, 1894478, 118228879821, 104744144598, 0⟩, ⟨5, 266, 0, 1894479, 8400000, 1764803451647, 1764243436813, 0⟩]
private theorem pr7_4_1ok : Graded 7 4 1 :=
  ⟨6, pr7_4_1, pr7_4_1i, by decide +kernel⟩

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
  | _ => entry 4270 c299_96_46 c291_92_45
private def pr8_4_1i : List AQInterval := [⟨0, 439, 13, 1045055, 1055787, 175692664725, 154372670577, 0⟩, ⟨1, 500, 16, 1055788, 1072326, 55841530964, 0, 0⟩, ⟨2, 496, 15, 1072327, 1121342, 0, 0, 0⟩, ⟨3, 449, 13, 1121343, 1134358, 18058346013, 0, 0⟩, ⟨4, 440, 13, 1134359, 1143795, 83889410570, 61274192245, 0⟩, ⟨5, 451, 13, 1143796, 1153525, 114924039720, 91674085062, 0⟩, ⟨6, 451, 13, 1153526, 1172294, 114924813525, 91762554169, 0⟩, ⟨7, 453, 13, 1172295, 1194061, 120715679868, 97406923368, 0⟩, ⟨8, 454, 13, 1194062, 1219039, 221955377930, 185526042825, 0⟩, ⟨9, 456, 13, 1219040, 1247477, 229103674191, 50814139216, 0⟩, ⟨10, 361, 11, 1247478, 1263516, 12391376448, 0, 0⟩, ⟨11, 362, 11, 1263517, 1288569, 0, 0, 0⟩, ⟨12, 364, 11, 1288570, 1316567, 0, 0, 0⟩, ⟨13, 273, 8, 1316568, 1390158, 14822184447, 11511432596, 0⟩, ⟨14, 251, 7, 1390159, 1518557, 8581960317, 6323841451, 0⟩, ⟨15, 247, 6, 1518558, 1721118, 100586103635, 95805515278, 0⟩, ⟨16, 254, 6, 1721119, 2065179, 0, 0, 0⟩, ⟨17, 216, 0, 2065180, 8400000, 747201178109, 746925893089, 0⟩]
private theorem pr8_4_1ok : Graded 8 4 1 :=
  ⟨18, pr8_4_1, pr8_4_1i, by decide +kernel⟩

private def pr14_4_1 : Nat → Ticket 14 4 1
  | 0 => entry 704 c522_182_91 c508_178_90
  | 1 => entry 3450 c345_112_54 c331_108_53
  | 2 => entry 3593 c275_90_42 c261_86_41
  | 3 => entry 4043 c299_96_46 c285_92_45
  | 4 => entry 5148 c275_90_42 c261_86_41
  | _ => entry 5940 c299_96_46 c285_92_45
private def pr14_4_1i : List AQInterval := [⟨0, 520, 13, 1831481, 1926631, 46683430376, 5902989065, 0⟩, ⟨0, 527, 13, 1926632, 2008569, 89207973758, 46812826502, 0⟩, ⟨0, 519, 12, 2008570, 2088311, 199644914148, 163130974127, 0⟩, ⟨1, 329, 7, 2088312, 2209781, 85042419951, 75135048163, 0⟩, ⟨2, 258, 5, 2209782, 2458920, 78119128279, 74574175203, 0⟩, ⟨3, 283, 5, 2458921, 2884990, 55908859039, 52505398024, 0⟩, ⟨4, 245, 3, 2884991, 4220648, 167651062324, 166505489901, 0⟩, ⟨5, 220, 0, 4220649, 8400000, 0, 0, 0⟩]
private theorem pr14_4_1ok : Graded 14 4 1 :=
  ⟨6, pr14_4_1, pr14_4_1i, by decide +kernel⟩

private def pr15_4_1 : Nat → Ticket 15 4 1
  | 0 => entry 704 c522_182_91 c507_178_90
  | 1 => entry 3232 c299_96_46 c284_92_45
  | 2 => entry 3911 c275_90_42 c260_86_41
  | 3 => entry 4446 c275_90_42 c260_86_41
  | _ => entry 3709 c299_96_46 c284_92_45
private def pr15_4_1i : List AQInterval := [⟨0, 529, 13, 1962552, 2022402, 0, 0, 0⟩, ⟨0, 522, 12, 2022403, 2132052, 215467262339, 171848232554, 0⟩, ⟨0, 530, 12, 2132053, 2259993, 19604399035, 0, 0⟩, ⟨1, 290, 6, 2259994, 2431268, 0, 0, 0⟩, ⟨2, 264, 5, 2431269, 2780444, 0, 0, 0⟩, ⟨3, 259, 4, 2780445, 3479354, 60505821288, 58863613402, 0⟩, ⟨4, 220, 0, 3479355, 8400000, 0, 0, 0⟩]
private theorem pr15_4_1ok : Graded 15 4 1 :=
  ⟨5, pr15_4_1, pr15_4_1i, by decide +kernel⟩

private def pr16_4_1 : Nat → Ticket 16 4 1
  | 0 => entry 484 c356_128_63 c340_124_62
  | 1 => entry 3371 c356_128_63 c340_124_62
  | 2 => entry 4449 c356_128_63 c340_124_62
  | _ => entry 5872 c356_128_63 c340_124_62
private def pr16_4_1i : List AQInterval := [⟨0, 358, 8, 2093623, 2210571, 102596732430, 94472410274, 0⟩, ⟨0, 364, 8, 2210572, 2373790, 12890290391, 4938741926, 0⟩, ⟨1, 350, 7, 2373791, 2627054, 18681246601, 14291239606, 0⟩, ⟨2, 345, 6, 2627055, 3097873, 98877832715, 93127114958, 0⟩, ⟨3, 326, 4, 3097874, 4222726, 509589704299, 505022492224, 0⟩, ⟨3, 262, 0, 4222727, 8400000, 0, 0, 0⟩]
private theorem pr16_4_1ok : Graded 16 4 1 :=
  ⟨4, pr16_4_1, pr16_4_1i, by decide +kernel⟩

private def pr17_4_1 : Nat → Ticket 17 4 1
  | 0 => entry 423 c311_112_54 c294_108_53
  | 1 => entry 3884 c311_112_54 c294_108_53
  | _ => entry 5126 c311_112_54 c294_108_53
private def pr17_4_1i : List AQInterval := [⟨0, 320, 7, 2224694, 2399820, 0, 0, 0⟩, ⟨1, 303, 6, 2399821, 2664972, 15149169674, 16525659966, 0⟩, ⟨1, 298, 5, 2664973, 3118325, 116901251553, 112103497897, 0⟩, ⟨2, 294, 4, 3118326, 4084099, 181520943928, 178713371305, 0⟩, ⟨2, 228, 0, 4084100, 8400000, 0, 0, 0⟩]
private theorem pr17_4_1ok : Graded 17 4 1 :=
  ⟨3, pr17_4_1, pr17_4_1i, by decide +kernel⟩

private def pr18_4_1 : Nat → Ticket 18 4 1
  | 0 => entry 433 c321_112_54 c303_108_53
  | 1 => entry 3884 c311_112_54 c293_108_53
  | _ => entry 5126 c311_112_54 c293_108_53
private def pr18_4_1i : List AQInterval := [⟨0, 332, 7, 2355765, 2486386, 0, 0, 0⟩, ⟨1, 306, 6, 2486387, 2746201, 0, 0, 0⟩, ⟨1, 300, 5, 2746202, 3195152, 79118300096, 75478947881, 0⟩, ⟨2, 296, 4, 3195153, 4149607, 179765275182, 176534436118, 0⟩, ⟨2, 228, 0, 4149608, 8400000, 0, 0, 0⟩]
private theorem pr18_4_1ok : Graded 18 4 1 :=
  ⟨3, pr18_4_1, pr18_4_1i, by decide +kernel⟩

private def pr19_4_1 : Nat → Ticket 19 4 1
  | 0 => entry 465 c342_123_60 c323_119_59
  | 1 => entry 4271 c342_123_60 c323_119_59
  | _ => entry 7440 c342_123_60 c323_119_59
private def pr19_4_1i : List AQInterval := [⟨0, 353, 7, 2486836, 2729980, 0, 0, 0⟩, ⟨1, 337, 6, 2729981, 3094748, 0, 0, 0⟩, ⟨1, 334, 5, 3094749, 3735890, 108760463300, 103124230479, 0⟩, ⟨2, 266, 1, 3735891, 8400000, 1132706672171, 1131362682434, 0⟩]
private theorem pr19_4_1ok : Graded 19 4 1 :=
  ⟨3, pr19_4_1, pr19_4_1i, by decide +kernel⟩

private def pr20_4_1 : Nat → Ticket 20 4 1
  | 0 => entry 423 c311_112_54 c291_108_53
  | 1 => entry 3884 c311_112_54 c291_108_53
  | _ => entry 5126 c311_112_54 c291_108_53
private def pr20_4_1i : List AQInterval := [⟨0, 320, 6, 2617907, 2891146, 0, 0, 0⟩, ⟨1, 304, 5, 2891147, 3337570, 28819948978, 25635924889, 0⟩, ⟨2, 298, 4, 3337571, 4259319, 107764023585, 104660188872, 0⟩, ⟨2, 228, 0, 4259320, 8400000, 0, 0, 0⟩]
private theorem pr20_4_1ok : Graded 20 4 1 :=
  ⟨3, pr20_4_1, pr20_4_1i, by decide +kernel⟩

private def pr21_4_1 : Nat → Ticket 21 4 1
  | 0 => entry 465 c342_123_60 c321_119_59
  | 1 => entry 4271 c342_123_60 c321_119_59
  | _ => entry 5637 c342_123_60 c321_119_59
private def pr21_4_1i : List AQInterval := [⟨0, 347, 6, 2748978, 3022875, 150111896977, 142216960753, 0⟩, ⟨1, 330, 5, 3022876, 3496446, 192988847310, 186424053641, 0⟩, ⟨2, 324, 4, 3496447, 4450915, 312485459577, 306416295659, 0⟩, ⟨2, 251, 0, 4450916, 8400000, 0, 0, 0⟩]
private theorem pr21_4_1ok : Graded 21 4 1 :=
  ⟨3, pr21_4_1, pr21_4_1i, by decide +kernel⟩

private def pr22_4_1 : Nat → Ticket 22 4 1
  | 0 => entry 499 c367_132_66 c345_128_65
  | 1 => entry 4585 c367_132_66 c345_128_65
  | _ => entry 6052 c367_132_66 c345_128_65
private def pr22_4_1i : List AQInterval := [⟨0, 387, 7, 2880049, 3145526, 0, 0, 0⟩, ⟨0, 380, 6, 3145527, 3526318, 121528504922, 106887951633, 0⟩, ⟨1, 364, 5, 3526319, 4252742, 33506337425, 28473654001, 0⟩, ⟨2, 288, 1, 4252743, 8400000, 1347185603267, 1345728084654, 0⟩]
private theorem pr22_4_1ok : Graded 22 4 1 :=
  ⟨3, pr22_4_1, pr22_4_1i, by decide +kernel⟩

private def pr23_4_1 : Nat → Ticket 23 4 1
  | 0 => entry 465 c342_123_60 c319_119_59
  | 1 => entry 4271 c342_123_60 c319_119_59
  | _ => entry 5637 c342_123_60 c319_119_59
private def pr23_4_1i : List AQInterval := [⟨0, 356, 6, 3011120, 3334420, 0, 0, 0⟩, ⟨1, 339, 5, 3334421, 3889059, 0, 0, 0⟩, ⟨2, 333, 4, 3889060, 5007054, 66187153515, 62631502394, 0⟩, ⟨2, 251, 0, 5007055, 8400000, 0, 0, 0⟩]
private theorem pr23_4_1ok : Graded 23 4 1 :=
  ⟨3, pr23_4_1, pr23_4_1i, by decide +kernel⟩

private def pr24_4_1 : Nat → Ticket 24 4 1
  | 0 => entry 499 c367_132_66 c343_128_65
  | 1 => entry 4585 c367_132_66 c343_128_65
  | _ => entry 6052 c367_132_66 c343_128_65
private def pr24_4_1i : List AQInterval := [⟨0, 380, 6, 3142191, 3536913, 60470454305, 52593941278, 0⟩, ⟨1, 363, 5, 3536914, 4176026, 40151692496, 35161697427, 0⟩, ⟨2, 358, 4, 4176027, 5438173, 106910213906, 102532456624, 0⟩, ⟨2, 270, 0, 5438174, 8400000, 0, 0, 0⟩]
private theorem pr24_4_1ok : Graded 24 4 1 :=
  ⟨3, pr24_4_1, pr24_4_1i, by decide +kernel⟩

private def pr25_4_1 : Nat → Ticket 25 4 1
  | 0 => entry 363 c267_96_46 c242_92_45
  | 1 => entry 4406 c267_96_46 c242_92_45
  | _ => entry 5815 c267_96_46 c242_92_45
private def pr25_4_1i : List AQInterval := [⟨0, 274, 4, 3273262, 3730298, 73673602241, 70528593315, 0⟩, ⟨1, 253, 3, 3730299, 4743684, 80134515592, 78490222728, 0⟩, ⟨2, 192, 0, 4743685, 8400000, 596887760579, 596715142112, 0⟩]
private theorem pr25_4_1ok : Graded 25 4 1 :=
  ⟨3, pr25_4_1, pr25_4_1i, by decide +kernel⟩

private def pr26_4_1 : Nat → Ticket 26 4 1
  | 0 => entry 363 c267_96_46 c241_92_45
  | _ => entry 4406 c267_96_46 c241_92_45
private def pr26_4_1i : List AQInterval := [⟨0, 277, 4, 3404333, 3927309, 21337107654, 19133564665, 0⟩, ⟨1, 257, 3, 3927310, 5047809, 34418646315, 33150726377, 0⟩, ⟨1, 196, 0, 5047810, 8400000, 582331139860, 582149895688, 0⟩]
private theorem pr26_4_1ok : Graded 26 4 1 :=
  ⟨2, pr26_4_1, pr26_4_1i, by decide +kernel⟩

private def pr27_4_1 : Nat → Ticket 27 4 1
  | 0 => entry 363 c267_96_46 c240_92_45
  | _ => entry 4406 c267_96_46 c240_92_45
private def pr27_4_1i : List AQInterval := [⟨0, 280, 4, 3535404, 4064665, 0, 0, 0⟩, ⟨1, 259, 3, 4064666, 5198849, 0, 0, 0⟩, ⟨1, 196, 0, 5198850, 8400000, 588606704425, 588422000662, 0⟩]
private theorem pr27_4_1ok : Graded 27 4 1 :=
  ⟨2, pr27_4_1, pr27_4_1i, by decide +kernel⟩

private def pr28_4_1 : Nat → Ticket 28 4 1
  | 0 => entry 499 c367_132_66 c339_128_65
  | 1 => entry 4585 c367_132_66 c339_128_65
  | _ => entry 7988 c367_132_66 c339_128_65
private def pr28_4_1i : List AQInterval := [⟨0, 377, 5, 3666475, 4171358, 211349272523, 203689837751, 0⟩, ⟨1, 358, 4, 4171359, 5090611, 221403316165, 215924988752, 0⟩, ⟨2, 321, 2, 5090612, 8400000, 731131056804, 728860874442, 0⟩]
private theorem pr28_4_1ok : Graded 28 4 1 :=
  ⟨3, pr28_4_1, pr28_4_1i, by decide +kernel⟩

private def pr29_4_1 : Nat → Ticket 29 4 1
  | 0 => entry 423 c311_112_54 c282_108_53
  | _ => entry 5126 c311_112_54 c282_108_53
private def pr29_4_1i : List AQInterval := [⟨0, 317, 4, 3797546, 4343109, 135828013211, 130033774605, 0⟩, ⟨1, 295, 3, 4343110, 5598816, 167687473193, 165022691668, 0⟩, ⟨1, 228, 0, 5598817, 8400000, 822494304863, 822223471050, 0⟩]
private theorem pr29_4_1ok : Graded 29 4 1 :=
  ⟨2, pr29_4_1, pr29_4_1i, by decide +kernel⟩

private def pr30_4_1 : Nat → Ticket 30 4 1
  | 0 => entry 499 c367_132_66 c337_128_65
  | 1 => entry 4585 c367_132_66 c337_128_65
  | _ => entry 7988 c367_132_66 c337_128_65
private def pr30_4_1i : List AQInterval := [⟨0, 384, 5, 3928617, 4484159, 11864439435, 6488238628, 0⟩, ⟨1, 365, 4, 4484160, 5477484, 35037726917, 31023038028, 0⟩, ⟨2, 295, 1, 5477485, 8400000, 1194752341737, 1193334940326, 0⟩]
private theorem pr30_4_1ok : Graded 30 4 1 :=
  ⟨3, pr30_4_1, pr30_4_1i, by decide +kernel⟩

private def pr31_4_1 : Nat → Ticket 31 4 1
  | 0 => entry 423 c311_112_54 c280_108_53
  | 1 => entry 5126 c311_112_54 c280_108_53
  | _ => entry 6766 c311_112_54 c280_108_53
private def pr31_4_1i : List AQInterval := [⟨0, 323, 4, 4059688, 4686732, 18504965291, 15891569818, 0⟩, ⟨1, 302, 3, 4686733, 6122302, 61858997359, 59726774702, 0⟩, ⟨2, 228, 0, 6122303, 8400000, 0, 0, 0⟩]
private theorem pr31_4_1ok : Graded 31 4 1 :=
  ⟨3, pr31_4_1, pr31_4_1i, by decide +kernel⟩

private def pr32_4_1 : Nat → Ticket 32 4 1
  | 0 => entry 465 c342_123_60 c310_119_59
  | _ => entry 5637 c342_123_60 c310_119_59
private def pr32_4_1i : List AQInterval := [⟨0, 349, 4, 4190759, 4815138, 215746541300, 210169740381, 0⟩, ⟨1, 326, 3, 4815139, 6277333, 253322152039, 249865458311, 0⟩, ⟨1, 251, 0, 6277334, 8400000, 43693716643, 43656798084, 0⟩]
private theorem pr32_4_1ok : Graded 32 4 1 :=
  ⟨2, pr32_4_1, pr32_4_1i, by decide +kernel⟩

private def pr33_4_1 : Nat → Ticket 33 4 1
  | 0 => entry 484 c356_128_63 c323_124_62
  | 1 => entry 4449 c356_128_63 c323_124_62
  | _ => entry 7751 c356_128_63 c323_124_62
private def pr33_4_1i : List AQInterval := [⟨0, 362, 4, 4321830, 4922070, 304411495607, 294677719291, 0⟩, ⟨1, 339, 3, 4922071, 6091900, 434952018052, 428115461692, 0⟩, ⟨2, 258, 0, 6091901, 8400000, 1481043905605, 1480550797590, 0⟩]
private theorem pr33_4_1ok : Graded 33 4 1 :=
  ⟨3, pr33_4_1, pr33_4_1i, by decide +kernel⟩

private def pr34_4_1 : Nat → Ticket 34 4 1
  | 0 => entry 465 c342_123_60 c308_119_59
  | 1 => entry 5637 c342_123_60 c308_119_59
  | _ => entry 7440 c342_123_60 c308_119_59
private def pr34_4_1i : List AQInterval := [⟨0, 355, 4, 4452901, 5173672, 62265468865, 58257831760, 0⟩, ⟨1, 332, 3, 5173673, 6783005, 83756320556, 81189391813, 0⟩, ⟨2, 251, 0, 6783006, 8400000, 0, 0, 0⟩]
private theorem pr34_4_1ok : Graded 34 4 1 :=
  ⟨3, pr34_4_1, pr34_4_1i, by decide +kernel⟩

private def pr35_4_1 : Nat → Ticket 35 4 1
  | 0 => entry 465 c342_123_60 c307_119_59
  | 1 => entry 5637 c342_123_60 c307_119_59
  | _ => entry 7440 c342_123_60 c307_119_59
private def pr35_4_1i : List AQInterval := [⟨0, 358, 4, 4583972, 5328345, 4241647471, 806333429, 0⟩, ⟨1, 335, 3, 5328346, 6989252, 34539826963, 32093701121, 0⟩, ⟨2, 251, 0, 6989253, 8400000, 0, 0, 0⟩]
private theorem pr35_4_1ok : Graded 35 4 1 :=
  ⟨3, pr35_4_1, pr35_4_1i, by decide +kernel⟩

private def pr36_4_1 : Nat → Ticket 36 4 1
  | 0 => entry 484 c356_128_63 c320_124_62
  | 1 => entry 4449 c356_128_63 c320_124_62
  | _ => entry 5872 c356_128_63 c320_124_62
private def pr36_4_1i : List AQInterval := [⟨0, 372, 4, 4715043, 5511651, 59069953670, 54680035966, 0⟩, ⟨1, 350, 3, 5511652, 7066733, 105470987655, 102522547858, 0⟩, ⟨2, 262, 0, 7066734, 8400000, 0, 0, 0⟩]
private theorem pr36_4_1ok : Graded 36 4 1 :=
  ⟨3, pr36_4_1, pr36_4_1i, by decide +kernel⟩

private def pr37_4_1 : Nat → Ticket 37 4 1
  | 0 => entry 465 c342_123_60 c305_119_59
  | 1 => entry 5637 c342_123_60 c305_119_59
  | _ => entry 7440 c342_123_60 c305_119_59
private def pr37_4_1i : List AQInterval := [⟨0, 364, 4, 4846114, 5573858, 0, 0, 0⟩, ⟨1, 339, 3, 5573859, 7217007, 0, 0, 0⟩, ⟨2, 251, 0, 7217008, 8400000, 0, 0, 0⟩]
private theorem pr37_4_1ok : Graded 37 4 1 :=
  ⟨3, pr37_4_1, pr37_4_1i, by decide +kernel⟩

private def pr38_4_1 : Nat → Ticket 38 4 1
  | 0 => entry 2943 c311_112_54 c273_108_53
  | 1 => entry 5126 c311_112_54 c273_108_53
  | _ => entry 8931 c311_112_54 c273_108_53
private def pr38_4_1i : List AQInterval := [⟨0, 307, 3, 4977185, 5930849, 29179151181, 27350636858, 0⟩, ⟨1, 290, 2, 5930850, 8304956, 230761611349, 228975120290, 0⟩, ⟨2, 228, 0, 8304957, 8400000, 0, 0, 0⟩]
private theorem pr38_4_1ok : Graded 38 4 1 :=
  ⟨3, pr38_4_1, pr38_4_1i, by decide +kernel⟩

private def pr39_4_1 : Nat → Ticket 39 4 1
  | 0 => entry 423 c311_112_54 c272_108_53
  | _ => entry 5126 c311_112_54 c272_108_53
private def pr39_4_1i : List AQInterval := [⟨0, 318, 3, 5108256, 6086804, 101218786509, 98490313714, 0⟩, ⟨1, 293, 2, 6086805, 8400000, 217032341528, 215246585687, 0⟩]
private theorem pr39_4_1ok : Graded 39 4 1 :=
  ⟨2, pr39_4_1, pr39_4_1i, by decide +kernel⟩

private def pr40_4_1 : Nat → Ticket 40 4 1
  | _ => entry 3338 c267_96_46 c227_92_45
private def pr40_4_1i : List AQInterval := [⟨0, 249, 2, 5239327, 6466060, 162456768415, 159434683517, 0⟩, ⟨0, 268, 2, 6466061, 8400000, 0, 0, 0⟩]
private theorem pr40_4_1ok : Graded 40 4 1 :=
  ⟨1, pr40_4_1, pr40_4_1i, by decide +kernel⟩

private def pr41_4_1 : Nat → Ticket 41 4 1
  | 0 => entry 2452 c342_123_60 c301_119_59
  | _ => entry 5637 c342_123_60 c301_119_59
private def pr41_4_1i : List AQInterval := [⟨0, 337, 3, 5370398, 6351773, 116084406815, 113223724511, 0⟩, ⟨1, 318, 2, 6351774, 8400000, 469413969285, 464923222052, 0⟩]
private theorem pr41_4_1ok : Graded 41 4 1 :=
  ⟨2, pr41_4_1, pr41_4_1i, by decide +kernel⟩

private def pr42_4_1 : Nat → Ticket 42 4 1
  | 0 => entry 3236 c342_123_60 c300_119_59
  | _ => entry 4271 c342_123_60 c300_119_59
private def pr42_4_1i : List AQInterval := [⟨0, 338, 3, 5501469, 6589221, 49229083936, 46619389318, 0⟩, ⟨1, 323, 2, 6589222, 8400000, 433185454104, 429696788129, 0⟩]
private theorem pr42_4_1ok : Graded 42 4 1 :=
  ⟨2, pr42_4_1, pr42_4_1i, by decide +kernel⟩

private def pr43_4_1 : Nat → Ticket 43 4 1
  | 0 => entry 465 c342_123_60 c299_119_59
  | _ => entry 3236 c342_123_60 c299_119_59
private def pr43_4_1i : List AQInterval := [⟨0, 350, 3, 5632540, 6740902, 157355194626, 153739522797, 0⟩, ⟨1, 326, 2, 6740903, 8400000, 437307479174, 432318583980, 0⟩]
private theorem pr43_4_1ok : Graded 43 4 1 :=
  ⟨2, pr43_4_1, pr43_4_1i, by decide +kernel⟩

private def pr44_4_1 : Nat → Ticket 44 4 1
  | 0 => entry 465 c342_123_60 c298_119_59
  | _ => entry 3236 c342_123_60 c298_119_59
private def pr44_4_1i : List AQInterval := [⟨0, 352, 3, 5763611, 6908156, 97334259136, 94299625073, 0⟩, ⟨1, 328, 2, 6908157, 8400000, 344032769826, 341305112346, 0⟩]
private theorem pr44_4_1ok : Graded 44 4 1 :=
  ⟨2, pr44_4_1, pr44_4_1i, by decide +kernel⟩

private def pr45_4_1 : Nat → Ticket 45 4 1
  | 0 => entry 465 c342_123_60 c297_119_59
  | _ => entry 4271 c342_123_60 c297_119_59
private def pr45_4_1i : List AQInterval := [⟨0, 354, 3, 5894682, 7059507, 45100545637, 42311049753, 0⟩, ⟨1, 329, 2, 7059508, 8400000, 256371293199, 254041954190, 0⟩]
private theorem pr45_4_1ok : Graded 45 4 1 :=
  ⟨2, pr45_4_1, pr45_4_1i, by decide +kernel⟩

private def pr46_4_1 : Nat → Ticket 46 4 1
  | 0 => entry 465 c342_123_60 c296_119_59
  | _ => entry 3236 c342_123_60 c296_119_59
private def pr46_4_1i : List AQInterval := [⟨0, 357, 3, 6025753, 7248715, 11825292898, 9236891017, 0⟩, ⟨1, 332, 2, 7248716, 8400000, 216102991242, 213973527263, 0⟩]
private theorem pr46_4_1ok : Graded 46 4 1 :=
  ⟨2, pr46_4_1, pr46_4_1i, by decide +kernel⟩

private def pr47_4_1 : Nat → Ticket 47 4 1
  | 0 => entry 465 c342_123_60 c295_119_59
  | _ => entry 4271 c342_123_60 c295_119_59
private def pr47_4_1i : List AQInterval := [⟨0, 359, 3, 6156824, 7363310, 0, 0, 0⟩, ⟨1, 333, 2, 7363311, 8400000, 172817160241, 170733720950, 0⟩]
private theorem pr47_4_1ok : Graded 47 4 1 :=
  ⟨2, pr47_4_1, pr47_4_1i, by decide +kernel⟩

private def pr48_4_1 : Nat → Ticket 48 4 1
  | 0 => entry 3181 c345_112_54 c297_108_53
  | _ => entry 4761 c395_123_60 c347_119_59
private def pr48_4_1i : List AQInterval := [⟨0, 353, 3, 6287895, 7121955, 0, 0, 0⟩, ⟨1, 406, 3, 7121956, 8400000, 62601923522, 59212741193, 0⟩]
private theorem pr48_4_1ok : Graded 48 4 1 :=
  ⟨2, pr48_4_1, pr48_4_1i, by decide +kernel⟩

private def pr49_4_1 : Nat → Ticket 49 4 1
  | 0 => entry 457 c345_112_54 c296_108_53
  | _ => entry 3607 c395_123_60 c346_119_59
private def pr49_4_1i : List AQInterval := [⟨0, 365, 3, 6418966, 7276590, 59106017550, 56460977428, 0⟩, ⟨1, 410, 3, 7276591, 8400000, 54116526293, 50722044099, 0⟩]
private theorem pr49_4_1ok : Graded 49 4 1 :=
  ⟨2, pr49_4_1, pr49_4_1i, by decide +kernel⟩

private def pr50_4_1 : Nat → Ticket 50 4 1
  | 0 => entry 2943 c311_112_54 c261_108_53
  | _ => entry 5126 c311_112_54 c261_108_53
private def pr50_4_1i : List AQInterval := [⟨0, 296, 2, 6550037, 8276535, 122146715628, 120557521811, 0⟩, ⟨1, 274, 1, 8276536, 8400000, 410139813609, 409234487651, 0⟩]
private theorem pr50_4_1ok : Graded 50 4 1 :=
  ⟨2, pr50_4_1, pr50_4_1i, by decide +kernel⟩

private def pr51_4_1 : Nat → Ticket 51 4 1
  | _ => entry 2943 c311_112_54 c260_108_53
private def pr51_4_1i : List AQInterval := [⟨0, 298, 2, 6681108, 8400000, 94342988354, 92854097811, 0⟩]
private theorem pr51_4_1ok : Graded 51 4 1 :=
  ⟨1, pr51_4_1, pr51_4_1i, by decide +kernel⟩

private def pr52_4_1 : Nat → Ticket 52 4 1
  | _ => entry 1281 c311_112_54 c259_108_53
private def pr52_4_1i : List AQInterval := [⟨0, 302, 2, 6812179, 8400000, 95568397194, 94059352202, 0⟩]
private theorem pr52_4_1ok : Graded 52 4 1 :=
  ⟨1, pr52_4_1, pr52_4_1i, by decide +kernel⟩

private def pr53_4_1 : Nat → Ticket 53 4 1
  | _ => entry 1858 c342_123_60 c289_119_59
private def pr53_4_1i : List AQInterval := [⟨0, 325, 2, 6943250, 8400000, 338101496622, 334280433964, 0⟩]
private theorem pr53_4_1ok : Graded 53 4 1 :=
  ⟨1, pr53_4_1, pr53_4_1i, by decide +kernel⟩

private def pr54_4_1 : Nat → Ticket 54 4 1
  | _ => entry 2746 c299_96_46 c245_92_45
private def pr54_4_1i : List AQInterval := [⟨0, 294, 2, 7074321, 8400000, 56839054158, 55738155096, 0⟩]
private theorem pr54_4_1ok : Graded 54 4 1 :=
  ⟨1, pr54_4_1, pr54_4_1i, by decide +kernel⟩

private def pr55_4_1 : Nat → Ticket 55 4 1
  | _ => entry 1901 c299_96_46 c244_92_45
private def pr55_4_1i : List AQInterval := [⟨0, 296, 2, 7205392, 8400000, 38350977573, 37339597658, 0⟩]
private theorem pr55_4_1ok : Graded 55 4 1 :=
  ⟨1, pr55_4_1, pr55_4_1i, by decide +kernel⟩

private def pr56_4_1 : Nat → Ticket 56 4 1
  | _ => entry 740 c299_96_46 c243_92_45
private def pr56_4_1i : List AQInterval := [⟨0, 300, 2, 7336463, 8400000, 43694908933, 42539787187, 0⟩]
private theorem pr56_4_1ok : Graded 56 4 1 :=
  ⟨1, pr56_4_1, pr56_4_1i, by decide +kernel⟩

private def pr57_4_1 : Nat → Ticket 57 4 1
  | _ => entry 395 c299_96_46 c242_92_45
private def pr57_4_1i : List AQInterval := [⟨0, 303, 2, 7467534, 8400000, 39308048581, 38161534756, 0⟩]
private theorem pr57_4_1ok : Graded 57 4 1 :=
  ⟨1, pr57_4_1, pr57_4_1i, by decide +kernel⟩

private def pr58_4_1 : Nat → Ticket 58 4 1
  | _ => entry 395 c299_96_46 c241_92_45
private def pr58_4_1i : List AQInterval := [⟨0, 304, 2, 7598605, 8400000, 11468219215, 10431655692, 0⟩]
private theorem pr58_4_1ok : Graded 58 4 1 :=
  ⟨1, pr58_4_1, pr58_4_1i, by decide +kernel⟩

private def pr59_4_1 : Nat → Ticket 59 4 1
  | _ => entry 395 c299_96_46 c240_92_45
private def pr59_4_1i : List AQInterval := [⟨0, 306, 2, 7729676, 8400000, 0, 0, 0⟩]
private theorem pr59_4_1ok : Graded 59 4 1 :=
  ⟨1, pr59_4_1, pr59_4_1i, by decide +kernel⟩

private def pr60_4_1 : Nat → Ticket 60 4 1
  | _ => entry 395 c299_96_46 c239_92_45
private def pr60_4_1i : List AQInterval := [⟨0, 307, 2, 7860747, 8400000, 0, 0, 0⟩]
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
