import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R10
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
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
private def pr2_4_2i : List AQInterval := [⟨0, 340, 13, 258629, 401303, 14839364028, 2848040667, 0⟩, ⟨0, 351, 13, 401304, 541328, 0, 0, 0⟩, ⟨1, 348, 12, 541329, 669487, 57576061852, 48041912366, 0⟩, ⟨2, 328, 11, 669488, 842313, 78900625515, 70975898434, 0⟩, ⟨2, 330, 9, 842314, 1079021, 343209345219, 326998510309, 0⟩, ⟨3, 228, 0, 1079022, 8400000, 0, 0, 0⟩]
private theorem pr2_4_2ok : Graded 2 4 2 :=
  ⟨4, pr2_4_2, pr2_4_2i, by decide +kernel⟩

private def pr3_4_2 : Nat → Ticket 3 4 2
  | 0 => entry 582 c450_132_66 c447_128_64
  | 1 => entry 9324 c450_132_66 c447_128_64
  | 2 => entry 4035 c447_132_66 c444_128_64
  | 3 => entry 5326 c447_132_66 c444_128_64
  | _ => entry 4585 c367_132_66 c364_128_64
private def pr3_4_2i : List AQInterval := [⟨0, 377, 15, 389700, 590353, 17075408527, 0, 0⟩, ⟨1, 359, 13, 590354, 725887, 241367937132, 217514687526, 0⟩, ⟨2, 376, 13, 725888, 839335, 122434277643, 105908978051, 0⟩, ⟨3, 383, 13, 839336, 997254, 0, 0, 0⟩, ⟨3, 384, 11, 997255, 1218883, 230587965524, 219536820633, 0⟩, ⟨4, 266, 0, 1218884, 8400000, 1888221703655, 1887665559732, 0⟩]
private theorem pr3_4_2ok : Graded 3 4 2 :=
  ⟨5, pr3_4_2, pr3_4_2i, by decide +kernel⟩

private def pr4_4_2 : Nat → Ticket 4 4 2
  | 0 => entry 466 c370_96_46 c366_92_44
  | 1 => entry 4014 c341_96_46 c337_92_44
  | 2 => entry 4283 c370_96_46 c366_92_44
  | 3 => entry 5298 c341_96_46 c337_92_44
  | _ => entry 4406 c267_96_46 c263_92_44
private def pr4_4_2i : List AQInterval := [⟨0, 306, 10, 520771, 673915, 64182029018, 57829230230, 0⟩, ⟨0, 313, 10, 673916, 777589, 46966407235, 33336354477, 0⟩, ⟨1, 284, 9, 777590, 904003, 64980661238, 57849950483, 0⟩, ⟨2, 312, 9, 904004, 1083917, 8112840991, 2888891539, 0⟩, ⟨3, 293, 8, 1083918, 1374661, 35036251707, 32277115190, 0⟩, ⟨4, 193, 0, 1374662, 8400000, 717897206529, 717839231308, 0⟩]
private theorem pr4_4_2ok : Graded 4 4 2 :=
  ⟨5, pr4_4_2, pr4_4_2i, by decide +kernel⟩

private def pr5_4_2 : Nat → Ticket 5 4 2
  | 0 => entry 466 c370_96_46 c365_92_44
  | 1 => entry 4014 c341_96_46 c336_92_44
  | 2 => entry 4283 c370_96_46 c365_92_44
  | 3 => entry 5298 c341_96_46 c336_92_44
  | 4 => entry 6161 c289_96_46 c284_92_44
  | _ => entry 5815 c267_96_46 c262_92_44
private def pr5_4_2i : List AQInterval := [⟨0, 313, 10, 651842, 791998, 5174680089, 0, 0⟩, ⟨0, 319, 10, 791999, 875995, 9241540030, 4846619743, 0⟩, ⟨1, 289, 9, 875996, 1004352, 33854832138, 29515786597, 0⟩, ⟨2, 317, 9, 1004353, 1176933, 3332707391, 0, 0⟩, ⟨3, 297, 8, 1176934, 1454292, 7012585705, 2763478290, 0⟩, ⟨4, 239, 4, 1454293, 2491630, 323026010975, 321192514568, 0⟩, ⟨5, 196, 0, 2491631, 8400000, 0, 0, 0⟩]
private theorem pr5_4_2ok : Graded 5 4 2 :=
  ⟨6, pr5_4_2, pr5_4_2i, by decide +kernel⟩

private def pr6_4_2 : Nat → Ticket 6 4 2
  | 0 => entry 466 c370_96_46 c364_92_44
  | 1 => entry 3245 c370_96_46 c364_92_44
  | 2 => entry 4014 c341_96_46 c335_92_44
  | 3 => entry 4761 c297_96_46 c291_92_44
  | 4 => entry 4947 c312_96_46 c306_92_44
  | _ => entry 5815 c267_96_46 c261_92_44
private def pr6_4_2i : List AQInterval := [⟨0, 320, 10, 782913, 884639, 8357602595, 5560809617, 0⟩, ⟨1, 316, 10, 884640, 922158, 0, 0, 0⟩, ⟨1, 318, 10, 922159, 943634, 0, 0, 0⟩, ⟨2, 292, 9, 943635, 1041622, 37218572100, 33187850493, 0⟩, ⟨2, 297, 9, 1041623, 1156808, 0, 0, 0⟩, ⟨3, 264, 8, 1156809, 1360005, 0, 0, 0⟩, ⟨4, 277, 7, 1360006, 1681318, 62461089828, 58353482020, 0⟩, ⟨5, 191, 0, 1681319, 8400000, 687412706784, 687332560156, 0⟩]
private theorem pr6_4_2ok : Graded 6 4 2 :=
  ⟨6, pr6_4_2, pr6_4_2i, by decide +kernel⟩

private def pr7_4_2 : Nat → Ticket 7 4 2
  | 0 => entry 510 c398_112_54 c391_108_52
  | 1 => entry 3557 c398_112_54 c391_108_52
  | 2 => entry 4373 c364_112_54 c357_108_52
  | 3 => entry 5361 c330_112_54 c323_108_52
  | _ => entry 5126 c311_112_54 c304_108_52
private def pr7_4_2i : List AQInterval := [⟨0, 353, 11, 913984, 1011611, 12541236796, 2864559417, 0⟩, ⟨1, 349, 11, 1011612, 1060671, 6949686625, 0, 0⟩, ⟨1, 352, 11, 1060672, 1103115, 0, 0, 0⟩, ⟨1, 348, 10, 1103116, 1169348, 66118704357, 57812411106, 0⟩, ⟨1, 353, 10, 1169349, 1272623, 24347349920, 15681875251, 0⟩, ⟨2, 326, 9, 1272624, 1445071, 67609954283, 60602726617, 0⟩, ⟨3, 301, 8, 1445072, 1738521, 23383470205, 16252830896, 0⟩, ⟨3, 285, 5, 1738522, 2397256, 418689389320, 415191250700, 0⟩, ⟨4, 228, 0, 2397257, 8400000, 0, 0, 0⟩]
private theorem pr7_4_2ok : Graded 7 4 2 :=
  ⟨5, pr7_4_2, pr7_4_2i, by decide +kernel⟩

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
  | _ => entry 3855 c299_96_46 c291_92_44
private def pr8_4_2i : List AQInterval := [⟨0, 440, 13, 1045055, 1051496, 184315628686, 161055295770, 0⟩, ⟨1, 439, 13, 1051497, 1055787, 175692664725, 154372670577, 0⟩, ⟨2, 439, 13, 1055788, 1058112, 158031546217, 136883744789, 0⟩, ⟨3, 496, 15, 1058113, 1115122, 69944051200, 31188960698, 0⟩, ⟨4, 449, 13, 1115123, 1130926, 17439942455, 0, 0⟩, ⟨5, 461, 13, 1130927, 1140801, 46708609832, 23816307863, 0⟩, ⟨6, 461, 13, 1140802, 1156450, 46709782288, 23926576360, 0⟩, ⟨7, 452, 13, 1156451, 1173879, 115885803297, 91668565630, 0⟩, ⟨8, 464, 13, 1173880, 1192754, 150944095736, 126036952022, 0⟩, ⟨9, 454, 13, 1192755, 1213900, 218778584053, 191994126234, 0⟩, ⟨10, 456, 13, 1213901, 1239054, 226279515494, 195556737348, 0⟩, ⟨11, 458, 13, 1239055, 1276381, 7337663361, 0, 0⟩, ⟨12, 363, 11, 1276382, 1298250, 0, 0, 0⟩, ⟨13, 273, 8, 1298251, 1355888, 4670829997, 1112367429, 0⟩, ⟨14, 250, 7, 1355889, 1446345, 25980450097, 23425092124, 0⟩, ⟨15, 271, 7, 1446346, 1598039, 63111340185, 48113829528, 0⟩, ⟨16, 250, 6, 1598040, 1876393, 18705385265, 15904546319, 0⟩, ⟨17, 238, 4, 1876394, 2618919, 188165514120, 186661766090, 0⟩, ⟨18, 220, 0, 2618920, 8400000, 0, 0, 0⟩]
private theorem pr8_4_2ok : Graded 8 4 2 :=
  ⟨19, pr8_4_2, pr8_4_2i, by decide +kernel⟩

private def pr14_4_2 : Nat → Ticket 14 4 2
  | 0 => entry 704 c522_182_91 c508_178_89
  | 1 => entry 3450 c345_112_54 c331_108_52
  | 2 => entry 3703 c275_90_42 c261_86_40
  | 3 => entry 4281 c299_96_46 c285_92_44
  | 4 => entry 5462 c275_90_42 c261_86_40
  | _ => entry 16315 c299_96_46 c285_92_44
private def pr14_4_2i : List AQInterval := [⟨0, 520, 13, 1831481, 1926631, 46683430376, 5902989065, 0⟩, ⟨0, 527, 13, 1926632, 2008569, 89207973758, 46812826502, 0⟩, ⟨0, 519, 12, 2008570, 2088311, 199644914148, 163130974127, 0⟩, ⟨1, 329, 7, 2088312, 2216927, 57639287608, 47741250895, 0⟩, ⟨2, 258, 5, 2216928, 2504270, 40011128420, 37631651865, 0⟩, ⟨3, 284, 5, 2504271, 2967952, 19426686728, 17162503225, 0⟩, ⟨4, 213, 1, 2967953, 8277298, 469333889649, 468824866142, 0⟩, ⟨5, 220, 0, 8277299, 8400000, 0, 0, 0⟩]
private theorem pr14_4_2ok : Graded 14 4 2 :=
  ⟨6, pr14_4_2, pr14_4_2i, by decide +kernel⟩

private def pr15_4_2 : Nat → Ticket 15 4 2
  | 0 => entry 704 c522_182_91 c507_178_89
  | 1 => entry 3113 c275_90_42 c260_86_40
  | 2 => entry 3517 c275_90_42 c260_86_40
  | 3 => entry 4724 c275_90_42 c260_86_40
  | _ => entry 3710 c299_96_46 c284_92_44
private def pr15_4_2i : List AQInterval := [⟨0, 529, 13, 1962552, 2022402, 0, 0, 0⟩, ⟨0, 522, 12, 2022403, 2132052, 215467262339, 171848232554, 0⟩, ⟨0, 530, 12, 2132053, 2259993, 19604399035, 0, 0⟩, ⟨1, 260, 5, 2259994, 2435403, 81940169169, 77054598994, 0⟩, ⟨2, 265, 5, 2435404, 2766337, 0, 0, 0⟩, ⟨3, 258, 4, 2766338, 3479805, 42343045117, 40725543425, 0⟩, ⟨4, 220, 0, 3479806, 8400000, 0, 0, 0⟩]
private theorem pr15_4_2ok : Graded 15 4 2 :=
  ⟨5, pr15_4_2, pr15_4_2i, by decide +kernel⟩

private def pr16_4_2 : Nat → Ticket 16 4 2
  | 0 => entry 510 c375_135_66 c359_131_64
  | 1 => entry 3557 c375_135_66 c359_131_64
  | 2 => entry 4695 c375_135_66 c359_131_64
  | _ => entry 6336 c387_135_66 c371_131_64
private def pr16_4_2i : List AQInterval := [⟨0, 386, 9, 2093623, 2210976, 0, 0, 0⟩, ⟨1, 369, 8, 2210977, 2371990, 0, 0, 0⟩, ⟨1, 363, 7, 2371991, 2610558, 135476901487, 124652567592, 0⟩, ⟨2, 358, 6, 2610559, 3051812, 346498985411, 325308775494, 0⟩, ⟨3, 364, 5, 3051813, 3931966, 397973277307, 391253510613, 0⟩, ⟨2, 276, 0, 3931967, 8400000, 0, 0, 0⟩]
private theorem pr16_4_2ok : Graded 16 4 2 :=
  ⟨4, pr16_4_2, pr16_4_2i, by decide +kernel⟩

private def pr17_4_2 : Nat → Ticket 17 4 2
  | 0 => entry 423 c311_112_54 c294_108_52
  | 1 => entry 3884 c311_112_54 c294_108_52
  | _ => entry 6766 c311_112_54 c294_108_52
private def pr17_4_2i : List AQInterval := [⟨0, 320, 7, 2224694, 2389035, 0, 0, 0⟩, ⟨1, 303, 6, 2389036, 2664079, 8096243184, 9239973923, 0⟩, ⟨1, 298, 5, 2664080, 3121070, 105149856069, 100362550629, 0⟩, ⟨2, 292, 4, 3121071, 4271419, 116588150363, 113935158731, 0⟩, ⟨2, 228, 0, 4271420, 8400000, 0, 0, 0⟩]
private theorem pr17_4_2ok : Graded 17 4 2 :=
  ⟨3, pr17_4_2, pr17_4_2i, by decide +kernel⟩

private def pr18_4_2 : Nat → Ticket 18 4 2
  | 0 => entry 465 c342_123_60 c324_119_58
  | 1 => entry 4271 c342_123_60 c324_119_58
  | 2 => entry 7440 c342_123_60 c324_119_58
  | _ => entry 9820 c342_123_60 c324_119_58
private def pr18_4_2i : List AQInterval := [⟨0, 348, 7, 2355765, 2583396, 70902350184, 64720906445, 0⟩, ⟨1, 332, 6, 2583397, 2926897, 72666404761, 66838868119, 0⟩, ⟨1, 329, 5, 2926898, 3506667, 218085730289, 212366671972, 0⟩, ⟨2, 304, 3, 3506668, 5552561, 466890246978, 464310182658, 0⟩, ⟨3, 251, 0, 5552562, 8400000, 0, 0, 0⟩]
private theorem pr18_4_2ok : Graded 18 4 2 :=
  ⟨4, pr18_4_2, pr18_4_2i, by decide +kernel⟩

private def pr19_4_2 : Nat → Ticket 19 4 2
  | 0 => entry 423 c311_112_54 c292_108_52
  | 1 => entry 3884 c311_112_54 c292_108_52
  | _ => entry 5126 c311_112_54 c292_108_52
private def pr19_4_2i : List AQInterval := [⟨0, 315, 6, 2486836, 2710805, 66778760833, 50816729454, 0⟩, ⟨1, 299, 5, 2710806, 3094772, 137802537248, 132498440820, 0⟩, ⟨2, 292, 4, 3094773, 3861186, 241932781447, 234235726489, 0⟩, ⟨2, 226, 0, 3861187, 8400000, 1042315525758, 1041991150939, 0⟩]
private theorem pr19_4_2ok : Graded 19 4 2 :=
  ⟨3, pr19_4_2, pr19_4_2i, by decide +kernel⟩

private def pr20_4_2 : Nat → Ticket 20 4 2
  | 0 => entry 423 c311_112_54 c291_108_52
  | 1 => entry 3884 c311_112_54 c291_108_52
  | _ => entry 5126 c311_112_54 c291_108_52
private def pr20_4_2i : List AQInterval := [⟨0, 320, 6, 2617907, 2887837, 0, 0, 0⟩, ⟨1, 304, 5, 2887838, 3335407, 23602994394, 20555206321, 0⟩, ⟨2, 298, 4, 3335408, 4258572, 101685828682, 98586172207, 0⟩, ⟨2, 228, 0, 4258573, 8400000, 0, 0, 0⟩]
private theorem pr20_4_2ok : Graded 20 4 2 :=
  ⟨3, pr20_4_2, pr20_4_2i, by decide +kernel⟩

private def pr21_4_2 : Nat → Ticket 21 4 2
  | 0 => entry 499 c367_132_66 c346_128_64
  | 1 => entry 3474 c367_132_66 c346_128_64
  | 2 => entry 4585 c367_132_66 c346_128_64
  | _ => entry 6052 c367_132_66 c346_128_64
private def pr21_4_2i : List AQInterval := [⟨0, 382, 7, 2748978, 3032031, 0, 0, 0⟩, ⟨1, 367, 6, 3032032, 3415734, 0, 0, 0⟩, ⟨2, 361, 5, 3415735, 4134479, 101812116681, 96206186102, 0⟩, ⟨3, 289, 1, 4134480, 8400000, 1382513490486, 1381009091691, 0⟩]
private theorem pr21_4_2ok : Graded 21 4 2 :=
  ⟨4, pr21_4_2, pr21_4_2i, by decide +kernel⟩

private def pr22_4_2 : Nat → Ticket 22 4 2
  | 0 => entry 499 c367_132_66 c345_128_64
  | 1 => entry 4585 c367_132_66 c345_128_64
  | _ => entry 6052 c367_132_66 c345_128_64
private def pr22_4_2i : List AQInterval := [⟨0, 387, 7, 2880049, 3145526, 0, 0, 0⟩, ⟨0, 380, 6, 3145527, 3526318, 121528504922, 106887951633, 0⟩, ⟨1, 364, 5, 3526319, 4252742, 33506337425, 28473654001, 0⟩, ⟨2, 288, 1, 4252743, 8400000, 1347185603267, 1345728084654, 0⟩]
private theorem pr22_4_2ok : Graded 22 4 2 :=
  ⟨3, pr22_4_2, pr22_4_2i, by decide +kernel⟩

private def pr23_4_2 : Nat → Ticket 23 4 2
  | 0 => entry 465 c342_123_60 c319_119_58
  | 1 => entry 4271 c342_123_60 c319_119_58
  | _ => entry 5637 c342_123_60 c319_119_58
private def pr23_4_2i : List AQInterval := [⟨0, 356, 6, 3011120, 3332189, 0, 0, 0⟩, ⟨1, 339, 5, 3332190, 3887143, 0, 0, 0⟩, ⟨2, 333, 4, 3887144, 5005318, 63304528131, 59749926895, 0⟩, ⟨2, 251, 0, 5005319, 8400000, 0, 0, 0⟩]
private theorem pr23_4_2ok : Graded 23 4 2 :=
  ⟨3, pr23_4_2, pr23_4_2i, by decide +kernel⟩

private def pr24_4_2 : Nat → Ticket 24 4 2
  | 0 => entry 499 c367_132_66 c343_128_64
  | 1 => entry 4585 c367_132_66 c343_128_64
  | _ => entry 6052 c367_132_66 c343_128_64
private def pr24_4_2i : List AQInterval := [⟨0, 380, 6, 3142191, 3536913, 60470454305, 52593941278, 0⟩, ⟨1, 363, 5, 3536914, 4176026, 40151692496, 35161697427, 0⟩, ⟨2, 358, 4, 4176027, 5438173, 106910213906, 102532456624, 0⟩, ⟨2, 270, 0, 5438174, 8400000, 0, 0, 0⟩]
private theorem pr24_4_2ok : Graded 24 4 2 :=
  ⟨3, pr24_4_2, pr24_4_2i, by decide +kernel⟩

private def pr25_4_2 : Nat → Ticket 25 4 2
  | 0 => entry 363 c267_96_46 c242_92_44
  | 1 => entry 4406 c267_96_46 c242_92_44
  | _ => entry 5815 c267_96_46 c242_92_44
private def pr25_4_2i : List AQInterval := [⟨0, 274, 4, 3273262, 3742888, 61521642054, 58380765051, 0⟩, ⟨1, 254, 3, 3742889, 4796302, 81426214792, 79747919829, 0⟩, ⟨2, 194, 0, 4796303, 8400000, 613114375772, 612927563687, 0⟩]
private theorem pr25_4_2ok : Graded 25 4 2 :=
  ⟨3, pr25_4_2, pr25_4_2i, by decide +kernel⟩

private def pr26_4_2 : Nat → Ticket 26 4 2
  | 0 => entry 363 c267_96_46 c241_92_44
  | _ => entry 4406 c267_96_46 c241_92_44
private def pr26_4_2i : List AQInterval := [⟨0, 277, 4, 3404333, 3929223, 13703295852, 12043078579, 0⟩, ⟨1, 257, 3, 3929224, 5049260, 28330999753, 27065178388, 0⟩, ⟨1, 196, 0, 5049261, 8400000, 579789046336, 579608744746, 0⟩]
private theorem pr26_4_2ok : Graded 26 4 2 :=
  ⟨2, pr26_4_2, pr26_4_2i, by decide +kernel⟩

private def pr27_4_2 : Nat → Ticket 27 4 2
  | 0 => entry 363 c267_96_46 c240_92_44
  | _ => entry 4406 c267_96_46 c240_92_44
private def pr27_4_2i : List AQInterval := [⟨0, 280, 4, 3535404, 4055875, 0, 0, 0⟩, ⟨1, 259, 3, 4055876, 5190256, 0, 0, 0⟩, ⟨1, 196, 0, 5190257, 8400000, 598159203220, 597970882988, 0⟩]
private theorem pr27_4_2ok : Graded 27 4 2 :=
  ⟨2, pr27_4_2, pr27_4_2i, by decide +kernel⟩

private def pr28_4_2 : Nat → Ticket 28 4 2
  | 0 => entry 499 c367_132_66 c339_128_64
  | 1 => entry 4585 c367_132_66 c339_128_64
  | _ => entry 7988 c367_132_66 c339_128_64
private def pr28_4_2i : List AQInterval := [⟨0, 377, 5, 3666475, 4171358, 211349272523, 203689837751, 0⟩, ⟨1, 358, 4, 4171359, 5090611, 221403316165, 215924988752, 0⟩, ⟨2, 321, 2, 5090612, 8400000, 731131056804, 728860874442, 0⟩]
private theorem pr28_4_2ok : Graded 28 4 2 :=
  ⟨3, pr28_4_2, pr28_4_2i, by decide +kernel⟩

private def pr29_4_2 : Nat → Ticket 29 4 2
  | 0 => entry 423 c311_112_54 c282_108_52
  | _ => entry 5126 c311_112_54 c282_108_52
private def pr29_4_2i : List AQInterval := [⟨0, 317, 4, 3797546, 4355776, 120221909498, 116665212661, 0⟩, ⟨1, 296, 3, 4355777, 5647668, 172034315734, 169323638144, 0⟩, ⟨1, 228, 0, 5647669, 8400000, 669877792065, 669660520534, 0⟩]
private theorem pr29_4_2ok : Graded 29 4 2 :=
  ⟨2, pr29_4_2, pr29_4_2i, by decide +kernel⟩

private def pr30_4_2 : Nat → Ticket 30 4 2
  | 0 => entry 499 c367_132_66 c337_128_64
  | 1 => entry 4585 c367_132_66 c337_128_64
  | _ => entry 7988 c367_132_66 c337_128_64
private def pr30_4_2i : List AQInterval := [⟨0, 384, 5, 3928617, 4484159, 11864439435, 6488238628, 0⟩, ⟨1, 365, 4, 4484160, 5477484, 35037726917, 31023038028, 0⟩, ⟨2, 295, 1, 5477485, 8400000, 1194752341737, 1193334940326, 0⟩]
private theorem pr30_4_2ok : Graded 30 4 2 :=
  ⟨3, pr30_4_2, pr30_4_2i, by decide +kernel⟩

private def pr31_4_2 : Nat → Ticket 31 4 2
  | 0 => entry 510 c375_135_66 c344_131_64
  | 1 => entry 4695 c375_135_66 c344_131_64
  | _ => entry 6197 c375_135_66 c344_131_64
private def pr31_4_2i : List AQInterval := [⟨0, 394, 5, 4059688, 4649048, 3386008705, 0, 0⟩, ⟨1, 374, 4, 4649049, 5663801, 0, 0, 0⟩, ⟨2, 303, 1, 5663802, 8400000, 1292270381130, 1290581319184, 0⟩]
private theorem pr31_4_2ok : Graded 31 4 2 :=
  ⟨3, pr31_4_2, pr31_4_2i, by decide +kernel⟩

private def pr32_4_2 : Nat → Ticket 32 4 2
  | 0 => entry 465 c342_123_60 c310_119_58
  | _ => entry 5637 c342_123_60 c310_119_58
private def pr32_4_2i : List AQInterval := [⟨0, 349, 4, 4190759, 4818920, 207206663610, 201632766409, 0⟩, ⟨1, 326, 3, 4818921, 6284625, 243495655805, 240037241444, 0⟩, ⟨1, 251, 0, 6284626, 8400000, 0, 0, 0⟩]
private theorem pr32_4_2ok : Graded 32 4 2 :=
  ⟨2, pr32_4_2, pr32_4_2i, by decide +kernel⟩

private def pr33_4_2 : Nat → Ticket 33 4 2
  | 0 => entry 510 c375_135_66 c342_131_64
  | _ => entry 4695 c375_135_66 c342_131_64
private def pr33_4_2i : List AQInterval := [⟨0, 401, 5, 4321830, 4885901, 0, 0, 0⟩, ⟨1, 380, 4, 4885902, 5919604, 0, 0, 0⟩, ⟨1, 342, 2, 5919605, 8400000, 842652362623, 839322504381, 0⟩]
private theorem pr33_4_2ok : Graded 33 4 2 :=
  ⟨2, pr33_4_2, pr33_4_2i, by decide +kernel⟩

private def pr34_4_2 : Nat → Ticket 34 4 2
  | 0 => entry 465 c342_123_60 c308_119_58
  | 1 => entry 5637 c342_123_60 c308_119_58
  | _ => entry 7440 c342_123_60 c308_119_58
private def pr34_4_2i : List AQInterval := [⟨0, 355, 4, 4452901, 5174242, 56139765732, 52134211484, 0⟩, ⟨1, 332, 3, 5174243, 6782851, 79289749339, 76724400293, 0⟩, ⟨2, 251, 0, 6782852, 8400000, 0, 0, 0⟩]
private theorem pr34_4_2ok : Graded 34 4 2 :=
  ⟨3, pr34_4_2, pr34_4_2i, by decide +kernel⟩

private def pr35_4_2 : Nat → Ticket 35 4 2
  | 0 => entry 465 c342_123_60 c307_119_58
  | 1 => entry 5637 c342_123_60 c307_119_58
  | _ => entry 7440 c342_123_60 c307_119_58
private def pr35_4_2i : List AQInterval := [⟨0, 358, 4, 4583972, 5326861, 0, 0, 0⟩, ⟨1, 335, 3, 5326862, 6987242, 31968144634, 29555359526, 0⟩, ⟨2, 251, 0, 6987243, 8400000, 0, 0, 0⟩]
private theorem pr35_4_2ok : Graded 35 4 2 :=
  ⟨3, pr35_4_2, pr35_4_2i, by decide +kernel⟩

private def pr36_4_2 : Nat → Ticket 36 4 2
  | 0 => entry 3181 c345_112_54 c309_108_52
  | 1 => entry 3624 c299_96_46 c263_92_44
  | _ => entry 6313 c299_96_46 c263_92_44
private def pr36_4_2i : List AQInterval := [⟨0, 353, 4, 4715043, 5163142, 0, 0, 0⟩, ⟨1, 302, 3, 5163143, 6090940, 0, 0, 0⟩, ⟨2, 284, 2, 6090941, 8400000, 133066949707, 131954893939, 0⟩]
private theorem pr36_4_2ok : Graded 36 4 2 :=
  ⟨3, pr36_4_2, pr36_4_2i, by decide +kernel⟩

private def pr37_4_2 : Nat → Ticket 37 4 2
  | 0 => entry 457 c345_112_54 c308_108_52
  | 1 => entry 4198 c345_112_54 c308_108_52
  | _ => entry 7314 c345_112_54 c308_108_52
private def pr37_4_2i : List AQInterval := [⟨0, 366, 4, 4846114, 5324815, 76199844757, 72030908481, 0⟩, ⟨1, 337, 3, 5324816, 6280761, 211282169009, 206390944529, 0⟩, ⟨2, 319, 2, 6280762, 8400000, 444232446528, 440079293115, 0⟩]
private theorem pr37_4_2ok : Graded 37 4 2 :=
  ⟨3, pr37_4_2, pr37_4_2i, by decide +kernel⟩

private def pr38_4_2 : Nat → Ticket 38 4 2
  | 0 => entry 365 c275_90_42 c237_86_40
  | 1 => entry 4117 c275_90_42 c237_86_40
  | _ => entry 5715 c299_96_46 c261_92_44
private def pr38_4_2i : List AQInterval := [⟨0, 290, 3, 4977185, 5596035, 31286125419, 29790578954, 0⟩, ⟨1, 259, 2, 5596036, 7099067, 121766875100, 120230550824, 0⟩, ⟨2, 219, 0, 7099068, 8400000, 674631895938, 674391267220, 0⟩]
private theorem pr38_4_2ok : Graded 38 4 2 :=
  ⟨3, pr38_4_2, pr38_4_2i, by decide +kernel⟩

private def pr39_4_2 : Nat → Ticket 39 4 2
  | 0 => entry 423 c311_112_54 c272_108_52
  | _ => entry 5126 c311_112_54 c272_108_52
private def pr39_4_2i : List AQInterval := [⟨0, 318, 3, 5108256, 6090123, 93907644471, 91419890033, 0⟩, ⟨1, 293, 2, 6090124, 8400000, 209387376815, 207602425648, 0⟩]
private theorem pr39_4_2ok : Graded 39 4 2 :=
  ⟨2, pr39_4_2, pr39_4_2i, by decide +kernel⟩

private def pr40_4_2 : Nat → Ticket 40 4 2
  | 0 => entry 3236 c342_123_60 c302_119_58
  | _ => entry 5637 c342_123_60 c302_119_58
private def pr40_4_2i : List AQInterval := [⟨0, 333, 3, 5239327, 6225201, 139737181443, 136880480925, 0⟩, ⟨1, 316, 2, 6225202, 8400000, 500223413920, 495101782006, 0⟩]
private theorem pr40_4_2ok : Graded 40 4 2 :=
  ⟨2, pr40_4_2, pr40_4_2i, by decide +kernel⟩

private def pr41_4_2 : Nat → Ticket 41 4 2
  | 0 => entry 2452 c342_123_60 c301_119_58
  | _ => entry 5637 c342_123_60 c301_119_58
private def pr41_4_2i : List AQInterval := [⟨0, 337, 3, 5370398, 6352032, 111650193031, 108791018903, 0⟩, ⟨1, 318, 2, 6352033, 8400000, 462037445919, 457546736441, 0⟩]
private theorem pr41_4_2ok : Graded 41 4 2 :=
  ⟨2, pr41_4_2, pr41_4_2i, by decide +kernel⟩

private def pr42_4_2 : Nat → Ticket 42 4 2
  | 0 => entry 3236 c342_123_60 c300_119_58
  | _ => entry 4271 c342_123_60 c300_119_58
private def pr42_4_2i : List AQInterval := [⟨0, 338, 3, 5501469, 6588790, 45188288969, 42579968903, 0⟩, ⟨1, 323, 2, 6588791, 8400000, 428582800172, 425097449324, 0⟩]
private theorem pr42_4_2ok : Graded 42 4 2 :=
  ⟨2, pr42_4_2, pr42_4_2i, by decide +kernel⟩

private def pr43_4_2 : Nat → Ticket 43 4 2
  | 0 => entry 465 c342_123_60 c299_119_58
  | _ => entry 3236 c342_123_60 c299_119_58
private def pr43_4_2i : List AQInterval := [⟨0, 350, 3, 5632540, 6743333, 151810910677, 148197123996, 0⟩, ⟨1, 326, 2, 6743334, 8400000, 423539958627, 418524008276, 0⟩]
private theorem pr43_4_2ok : Graded 43 4 2 :=
  ⟨2, pr43_4_2, pr43_4_2i, by decide +kernel⟩

private def pr44_4_2 : Nat → Ticket 44 4 2
  | 0 => entry 465 c342_123_60 c298_119_58
  | _ => entry 3236 c342_123_60 c298_119_58
private def pr44_4_2i : List AQInterval := [⟨0, 352, 3, 5763611, 6908995, 92631185283, 89721408697, 0⟩, ⟨1, 328, 2, 6908996, 8400000, 338915023216, 336187926362, 0⟩]
private theorem pr44_4_2ok : Graded 44 4 2 :=
  ⟨2, pr44_4_2, pr44_4_2i, by decide +kernel⟩

private def pr45_4_2 : Nat → Ticket 45 4 2
  | 0 => entry 465 c342_123_60 c297_119_58
  | _ => entry 4271 c342_123_60 c297_119_58
private def pr45_4_2i : List AQInterval := [⟨0, 354, 3, 5894682, 7059631, 40779846107, 37991819317, 0⟩, ⟨1, 329, 2, 7059632, 8400000, 252660402648, 250332252212, 0⟩]
private theorem pr45_4_2ok : Graded 45 4 2 :=
  ⟨2, pr45_4_2, pr45_4_2i, by decide +kernel⟩

private def pr46_4_2 : Nat → Ticket 46 4 2
  | 0 => entry 465 c342_123_60 c296_119_58
  | _ => entry 3236 c342_123_60 c296_119_58
private def pr46_4_2i : List AQInterval := [⟨0, 357, 3, 6025753, 7248255, 7818379384, 5231339905, 0⟩, ⟨1, 332, 2, 7248256, 8400000, 213148502986, 211020184202, 0⟩]
private theorem pr46_4_2ok : Graded 46 4 2 :=
  ⟨2, pr46_4_2, pr46_4_2i, by decide +kernel⟩

private def pr47_4_2 : Nat → Ticket 47 4 2
  | 0 => entry 465 c342_123_60 c295_119_58
  | _ => entry 4271 c342_123_60 c295_119_58
private def pr47_4_2i : List AQInterval := [⟨0, 359, 3, 6156824, 7359357, 0, 0, 0⟩, ⟨1, 333, 2, 7359358, 8400000, 172452830103, 170370524397, 0⟩]
private theorem pr47_4_2ok : Graded 47 4 2 :=
  ⟨2, pr47_4_2, pr47_4_2i, by decide +kernel⟩

private def pr48_4_2 : Nat → Ticket 48 4 2
  | 0 => entry 2368 c356_112_54 c308_108_52
  | _ => entry 5851 c391_123_60 c343_119_58
private def pr48_4_2i : List AQInterval := [⟨0, 363, 3, 6287895, 6957256, 99951977966, 96855588020, 0⟩, ⟨1, 399, 3, 6957257, 8400000, 44421273255, 41423121558, 0⟩]
private theorem pr48_4_2ok : Graded 48 4 2 :=
  ⟨2, pr48_4_2, pr48_4_2i, by decide +kernel⟩

private def pr49_4_2 : Nat → Ticket 49 4 2
  | 0 => entry 2943 c311_112_54 c262_108_52
  | _ => entry 5126 c311_112_54 c262_108_52
private def pr49_4_2i : List AQInterval := [⟨0, 295, 2, 6418966, 8106024, 162213179759, 160491447820, 0⟩, ⟨1, 273, 1, 8106025, 8400000, 445934883111, 444926729735, 0⟩]
private theorem pr49_4_2ok : Graded 49 4 2 :=
  ⟨2, pr49_4_2, pr49_4_2i, by decide +kernel⟩

private def pr50_4_2 : Nat → Ticket 50 4 2
  | 0 => entry 2943 c311_112_54 c261_108_52
  | _ => entry 5126 c311_112_54 c261_108_52
private def pr50_4_2i : List AQInterval := [⟨0, 296, 2, 6550037, 8278647, 117635331389, 116047672116, 0⟩, ⟨1, 274, 1, 8278648, 8400000, 406126460883, 405222246361, 0⟩]
private theorem pr50_4_2ok : Graded 50 4 2 :=
  ⟨2, pr50_4_2, pr50_4_2i, by decide +kernel⟩

private def pr51_4_2 : Nat → Ticket 51 4 2
  | _ => entry 2943 c311_112_54 c260_108_52
private def pr51_4_2i : List AQInterval := [⟨0, 298, 2, 6681108, 8400000, 90104924333, 88617475361, 0⟩]
private theorem pr51_4_2ok : Graded 51 4 2 :=
  ⟨1, pr51_4_2, pr51_4_2i, by decide +kernel⟩

private def pr52_4_2 : Nat → Ticket 52 4 2
  | _ => entry 1281 c311_112_54 c259_108_52
private def pr52_4_2i : List AQInterval := [⟨0, 302, 2, 6812179, 8400000, 91265345823, 89757764100, 0⟩]
private theorem pr52_4_2ok : Graded 52 4 2 :=
  ⟨1, pr52_4_2, pr52_4_2i, by decide +kernel⟩

private def pr53_4_2 : Nat → Ticket 53 4 2
  | _ => entry 1858 c342_123_60 c289_119_58
private def pr53_4_2i : List AQInterval := [⟨0, 325, 2, 6943250, 8400000, 332350033083, 328530926578, 0⟩]
private theorem pr53_4_2ok : Graded 53 4 2 :=
  ⟨1, pr53_4_2, pr53_4_2i, by decide +kernel⟩

private def pr54_4_2 : Nat → Ticket 54 4 2
  | _ => entry 2746 c299_96_46 c245_92_44
private def pr54_4_2i : List AQInterval := [⟨0, 294, 2, 7074321, 8400000, 52515140391, 51415712179, 0⟩]
private theorem pr54_4_2ok : Graded 54 4 2 :=
  ⟨1, pr54_4_2, pr54_4_2i, by decide +kernel⟩

private def pr55_4_2 : Nat → Ticket 55 4 2
  | _ => entry 1901 c299_96_46 c244_92_44
private def pr55_4_2i : List AQInterval := [⟨0, 296, 2, 7205392, 8400000, 34378779052, 33368750125, 0⟩]
private theorem pr55_4_2ok : Graded 55 4 2 :=
  ⟨1, pr55_4_2, pr55_4_2i, by decide +kernel⟩

private def pr56_4_2 : Nat → Ticket 56 4 2
  | _ => entry 740 c299_96_46 c243_92_44
private def pr56_4_2i : List AQInterval := [⟨0, 300, 2, 7336463, 8400000, 39165411795, 38011830250, 0⟩]
private theorem pr56_4_2ok : Graded 56 4 2 :=
  ⟨1, pr56_4_2, pr56_4_2i, by decide +kernel⟩

private def pr57_4_2 : Nat → Ticket 57 4 2
  | _ => entry 395 c299_96_46 c242_92_44
private def pr57_4_2i : List AQInterval := [⟨0, 303, 2, 7467534, 8400000, 34805996797, 33661013724, 0⟩]
private theorem pr57_4_2ok : Graded 57 4 2 :=
  ⟨1, pr57_4_2, pr57_4_2i, by decide +kernel⟩

private def pr58_4_2 : Nat → Ticket 58 4 2
  | _ => entry 395 c299_96_46 c241_92_44
private def pr58_4_2i : List AQInterval := [⟨0, 304, 2, 7598605, 8400000, 7399328703, 6364148653, 0⟩]
private theorem pr58_4_2ok : Graded 58 4 2 :=
  ⟨1, pr58_4_2, pr58_4_2i, by decide +kernel⟩

private def pr59_4_2 : Nat → Ticket 59 4 2
  | _ => entry 395 c299_96_46 c240_92_44
private def pr59_4_2i : List AQInterval := [⟨0, 306, 2, 7729676, 8400000, 0, 0, 0⟩]
private theorem pr59_4_2ok : Graded 59 4 2 :=
  ⟨1, pr59_4_2, pr59_4_2i, by decide +kernel⟩

private def pr60_4_2 : Nat → Ticket 60 4 2
  | _ => entry 395 c299_96_46 c239_92_44
private def pr60_4_2i : List AQInterval := [⟨0, 307, 2, 7860747, 8400000, 0, 0, 0⟩]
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
