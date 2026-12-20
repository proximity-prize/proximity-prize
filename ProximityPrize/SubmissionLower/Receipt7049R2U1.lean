import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_2_1 : Nat → Ticket 9 2 1
  | 0 => entry 510 c366_144_69 c357_142_68
  | 1 => entry 6297 c380_144_69 c371_142_68
  | 2 => entry 6604 c408_144_69 c399_142_68
  | 3 => entry 2746 c352_144_69 c343_142_68
  | 4 => entry 3018 c275_90_42 c266_88_41
  | 5 => entry 3040 c275_90_42 c266_88_41
  | 6 => entry 3022 c275_90_42 c266_88_41
  | 7 => entry 3140 c275_90_42 c266_88_41
  | 8 => entry 3797 c275_90_42 c266_88_41
  | 9 => entry 4045 c275_90_42 c266_88_41
  | _ => entry 2346 c299_96_46 c290_94_45
private def pr9_2_1i : List AQInterval := [⟨0, 384, 17, 1183146, 1233852, 51362475574, 35065854931, 0⟩, ⟨1, 376, 16, 1233853, 1255799, 5540958042, 0, 0⟩, ⟨2, 405, 17, 1255800, 1278498, 0, 0, 0⟩, ⟨3, 346, 13, 1278499, 1329870, 256205227931, 244247913912, 0⟩, ⟨4, 278, 11, 1329871, 1353916, 0, 0, 0⟩, ⟨5, 272, 10, 1353917, 1402108, 57556681299, 54372863185, 0⟩, ⟨6, 275, 10, 1402109, 1475346, 0, 0, 0⟩, ⟨7, 271, 9, 1475347, 1588248, 66838951938, 64714329978, 0⟩, ⟨8, 267, 8, 1588249, 1774668, 81276853709, 71076273335, 0⟩, ⟨9, 256, 6, 1774669, 2160529, 175115163093, 172884009868, 0⟩, ⟨10, 220, 0, 2160530, 8400000, 0, 0, 0⟩]
private theorem pr9_2_1ok : Graded 9 2 1 :=
  ⟨11, pr9_2_1, pr9_2_1i, by decide +kernel⟩

private def pr10_2_1 : Nat → Ticket 10 2 1
  | 0 => entry 4585 c367_132_66 c357_130_65
  | 1 => entry 7988 c367_132_66 c357_130_65
  | _ => entry 3474 c367_132_66 c357_130_65
private def pr10_2_1i : List AQInterval := [⟨0, 372, 15, 1314217, 1369133, 0, 0, 0⟩, ⟨1, 356, 13, 1369134, 1488444, 244678876489, 222120306909, 0⟩, ⟨2, 364, 12, 1488445, 1587150, 275030119115, 240726683619, 0⟩, ⟨2, 371, 12, 1587151, 1720344, 112919144406, 102648203905, 0⟩, ⟨0, 370, 11, 1720345, 1942157, 116848169921, 113689624424, 0⟩, ⟨0, 341, 7, 1942158, 2418101, 675053824147, 667686855708, 0⟩, ⟨2, 270, 0, 2418102, 8400000, 0, 0, 0⟩]
private theorem pr10_2_1ok : Graded 10 2 1 :=
  ⟨3, pr10_2_1, pr10_2_1i, by decide +kernel⟩

private def pr11_2_1 : Nat → Ticket 11 2 1
  | 0 => entry 6607 c400_144_69 c389_142_68
  | 1 => entry 8721 c400_144_69 c389_142_68
  | 2 => entry 3793 c400_144_69 c389_142_68
  | 3 => entry 5125 c413_144_69 c402_142_68
  | 4 => entry 5006 c400_144_69 c389_142_68
  | _ => entry 2874 c400_144_69 c389_142_68
private def pr11_2_1i : List AQInterval := [⟨0, 404, 15, 1445288, 1533968, 0, 0, 0⟩, ⟨1, 391, 13, 1533969, 1700118, 105046159064, 78352603069, 0⟩, ⟨2, 412, 13, 1700119, 1837346, 0, 0, 0⟩, ⟨3, 410, 11, 1837347, 2058899, 364162795204, 336540819096, 0⟩, ⟨4, 381, 8, 2058900, 2481391, 744275564495, 726660906674, 0⟩, ⟨5, 294, 0, 2481392, 8400000, 0, 0, 0⟩]
private theorem pr11_2_1ok : Graded 11 2 1 :=
  ⟨6, pr11_2_1, pr11_2_1i, by decide +kernel⟩

private def pr12_2_1 : Nat → Ticket 12 2 1
  | 0 => entry 2529 c267_96_46 c255_94_45
  | 1 => entry 3338 c267_96_46 c255_94_45
  | _ => entry 4406 c267_96_46 c255_94_45
private def pr12_2_1i : List AQInterval := [⟨0, 271, 9, 1576359, 1649290, 42985895782, 34566261841, 0⟩, ⟨1, 264, 8, 1649291, 1776403, 88105860238, 77648341262, 0⟩, ⟨1, 271, 8, 1776404, 1978567, 0, 0, 0⟩, ⟨2, 257, 6, 1978568, 2369772, 152466059386, 148672587799, 0⟩, ⟨2, 193, 0, 2369773, 8400000, 697665986462, 697507152806, 0⟩]
private theorem pr12_2_1ok : Graded 12 2 1 :=
  ⟨3, pr12_2_1, pr12_2_1i, by decide +kernel⟩

private def pr13_2_1 : Nat → Ticket 13 2 1
  | 0 => entry 465 c342_123_60 c329_121_59
  | 1 => entry 4271 c342_123_60 c329_121_59
  | _ => entry 2452 c342_123_60 c329_121_59
private def pr13_2_1i : List AQInterval := [⟨0, 370, 12, 1707430, 1830717, 0, 0, 0⟩, ⟨0, 368, 11, 1830718, 1983545, 59025352104, 49425389203, 0⟩, ⟨1, 345, 9, 1983546, 2225022, 52773143225, 47382564343, 0⟩, ⟨1, 333, 7, 2225023, 2598776, 340470983287, 328454366460, 0⟩, ⟨2, 251, 0, 2598777, 8400000, 1459689953842, 1459145465907, 0⟩]
private theorem pr13_2_1ok : Graded 13 2 1 :=
  ⟨3, pr13_2_1, pr13_2_1i, by decide +kernel⟩

private def pr14_2_1 : Nat → Ticket 14 2 1
  | 0 => entry 363 c267_96_46 c253_94_45
  | 1 => entry 3338 c267_96_46 c253_94_45
  | 2 => entry 4406 c267_96_46 c253_94_45
  | _ => entry 5815 c267_96_46 c253_94_45
private def pr14_2_1i : List AQInterval := [⟨0, 281, 8, 1838501, 1990778, 65149104896, 61837281541, 0⟩, ⟨1, 269, 7, 1990779, 2228459, 22036139657, 18421358728, 0⟩, ⟨2, 265, 6, 2228460, 2661857, 20112250840, 17401060928, 0⟩, ⟨3, 191, 0, 2661858, 8400000, 679980086933, 679831553442, 0⟩]
private theorem pr14_2_1ok : Graded 14 2 1 :=
  ⟨4, pr14_2_1, pr14_2_1i, by decide +kernel⟩

private def pr15_2_1 : Nat → Ticket 15 2 1
  | 0 => entry 363 c267_96_46 c252_94_45
  | 1 => entry 3338 c267_96_46 c252_94_45
  | _ => entry 4406 c267_96_46 c252_94_45
private def pr15_2_1i : List AQInterval := [⟨0, 289, 8, 1969572, 2183084, 13560872756, 10244772532, 0⟩, ⟨1, 265, 6, 2183085, 2502100, 104577806496, 100475331142, 0⟩, ⟨2, 261, 5, 2502101, 3108170, 88127278339, 85911882148, 0⟩, ⟨1, 196, 0, 3108171, 8400000, 0, 0, 0⟩]
private theorem pr15_2_1ok : Graded 15 2 1 :=
  ⟨3, pr15_2_1, pr15_2_1i, by decide +kernel⟩

private def pr16_2_1 : Nat → Ticket 16 2 1
  | 0 => entry 363 c267_96_46 c251_94_45
  | 1 => entry 3338 c267_96_46 c251_94_45
  | _ => entry 4406 c267_96_46 c251_94_45
private def pr16_2_1i : List AQInterval := [⟨0, 294, 8, 2100643, 2281085, 0, 0, 0⟩, ⟨1, 268, 6, 2281086, 2607483, 54883231623, 52003801339, 0⟩, ⟨2, 264, 5, 2607484, 3226821, 54213394308, 52067414209, 0⟩, ⟨1, 196, 0, 3226822, 8400000, 0, 0, 0⟩]
private theorem pr16_2_1ok : Graded 16 2 1 :=
  ⟨3, pr16_2_1, pr16_2_1i, by decide +kernel⟩

private def pr17_2_1 : Nat → Ticket 17 2 1
  | 0 => entry 484 c356_128_63 c339_126_62
  | _ => entry 4449 c356_128_63 c339_126_62
private def pr17_2_1i : List AQInterval := [⟨0, 379, 9, 2231714, 2452616, 262036951620, 247786889625, 0⟩, ⟨0, 390, 9, 2452617, 2713615, 31341790701, 22535716643, 0⟩, ⟨1, 363, 7, 2713616, 3176213, 80871766413, 73359069109, 0⟩, ⟨1, 275, 1, 3176214, 8400000, 1413124974478, 1411731874594, 0⟩]
private theorem pr17_2_1ok : Graded 17 2 1 :=
  ⟨2, pr17_2_1, pr17_2_1i, by decide +kernel⟩

private def pr18_2_1 : Nat → Ticket 18 2 1
  | 0 => entry 484 c356_128_63 c338_126_62
  | 1 => entry 3371 c356_128_63 c338_126_62
  | _ => entry 4449 c356_128_63 c338_126_62
private def pr18_2_1i : List AQInterval := [⟨0, 385, 9, 2362785, 2609364, 45821737348, 33528155825, 0⟩, ⟨1, 359, 7, 2609365, 2928066, 245940469560, 236655394363, 0⟩, ⟨2, 355, 6, 2928067, 3487965, 269680773353, 262008031697, 0⟩, ⟨1, 262, 0, 3487966, 8400000, 1165877076195, 1165377420083, 0⟩]
private theorem pr18_2_1ok : Graded 18 2 1 :=
  ⟨3, pr18_2_1, pr18_2_1i, by decide +kernel⟩

private def pr19_2_1 : Nat → Ticket 19 2 1
  | 0 => entry 465 c342_123_60 c323_121_59
  | _ => entry 4271 c342_123_60 c323_121_59
private def pr19_2_1i : List AQInterval := [⟨0, 367, 8, 2493856, 2763835, 104936927994, 95954210416, 0⟩, ⟨1, 338, 6, 2763836, 3190829, 307134365007, 298359482870, 0⟩, ⟨1, 337, 5, 3190830, 3941766, 335033854400, 330218841392, 0⟩, ⟨1, 251, 0, 3941767, 8400000, 0, 0, 0⟩]
private theorem pr19_2_1ok : Graded 19 2 1 :=
  ⟨2, pr19_2_1, pr19_2_1i, by decide +kernel⟩

private def pr20_2_1 : Nat → Ticket 20 2 1
  | 0 => entry 363 c267_96_46 c247_94_45
  | _ => entry 4406 c267_96_46 c247_94_45
private def pr20_2_1i : List AQInterval := [⟨0, 289, 6, 2624927, 2980423, 31106894356, 28612489530, 0⟩, ⟨1, 257, 4, 2980424, 3683388, 166919365422, 164015895604, 0⟩, ⟨1, 194, 0, 3683389, 8400000, 666127610975, 665934281553, 0⟩]
private theorem pr20_2_1ok : Graded 20 2 1 :=
  ⟨2, pr20_2_1, pr20_2_1i, by decide +kernel⟩

private def pr21_2_1 : Nat → Ticket 21 2 1
  | 0 => entry 3338 c267_96_46 c246_94_45
  | _ => entry 4406 c267_96_46 c246_94_45
private def pr21_2_1i : List AQInterval := [⟨0, 267, 5, 2755998, 3115159, 57000682906, 54744043625, 0⟩, ⟨1, 260, 4, 3115160, 3882545, 105837419459, 103427024314, 0⟩, ⟨1, 195, 0, 3882546, 8400000, 639962132084, 639772953150, 0⟩]
private theorem pr21_2_1ok : Graded 21 2 1 :=
  ⟨2, pr21_2_1, pr21_2_1i, by decide +kernel⟩

private def pr22_2_1 : Nat → Ticket 22 2 1
  | 0 => entry 3338 c267_96_46 c245_94_45
  | _ => entry 4406 c267_96_46 c245_94_45
private def pr22_2_1i : List AQInterval := [⟨0, 271, 5, 2887069, 3283609, 10687071342, 8803766389, 0⟩, ⟨1, 264, 4, 3283610, 4106514, 51313411455, 49613595961, 0⟩, ⟨0, 196, 0, 4106515, 8400000, 551998231490, 551838659601, 0⟩]
private theorem pr22_2_1ok : Graded 22 2 1 :=
  ⟨2, pr22_2_1, pr22_2_1i, by decide +kernel⟩

private def pr23_2_1 : Nat → Ticket 23 2 1
  | 0 => entry 363 c267_96_46 c244_94_45
  | _ => entry 4406 c267_96_46 c244_94_45
private def pr23_2_1i : List AQInterval := [⟨0, 285, 5, 3018140, 3464197, 77168487269, 74500228058, 0⟩, ⟨1, 268, 4, 3464198, 4320185, 0, 0, 0⟩, ⟨1, 196, 0, 4320186, 8400000, 382006465845, 381911301727, 0⟩]
private theorem pr23_2_1ok : Graded 23 2 1 :=
  ⟨2, pr23_2_1, pr23_2_1i, by decide +kernel⟩

private def pr24_2_1 : Nat → Ticket 24 2 1
  | 0 => entry 363 c267_96_46 c243_94_45
  | _ => entry 4406 c267_96_46 c243_94_45
private def pr24_2_1i : List AQInterval := [⟨0, 288, 5, 3149211, 3609401, 14817546529, 12294842502, 0⟩, ⟨1, 272, 4, 3609402, 4490851, 0, 0, 0⟩, ⟨1, 196, 0, 4490852, 8400000, 365851677422, 365760261859, 0⟩]
private theorem pr24_2_1ok : Graded 24 2 1 :=
  ⟨2, pr24_2_1, pr24_2_1i, by decide +kernel⟩

private def pr25_2_1 : Nat → Ticket 25 2 1
  | 0 => entry 2529 c267_96_46 c242_94_45
  | _ => entry 4406 c267_96_46 c242_94_45
private def pr25_2_1i : List AQInterval := [⟨0, 265, 4, 3280282, 3768068, 113874560644, 111736270106, 0⟩, ⟨1, 254, 3, 3768069, 4879354, 189073129263, 187155839859, 0⟩, ⟨1, 196, 0, 4879355, 8400000, 0, 0, 0⟩]
private theorem pr25_2_1ok : Graded 25 2 1 :=
  ⟨2, pr25_2_1, pr25_2_1i, by decide +kernel⟩

private def pr26_2_1 : Nat → Ticket 26 2 1
  | 0 => entry 2529 c267_96_46 c241_94_45
  | 1 => entry 4406 c267_96_46 c241_94_45
  | _ => entry 5815 c267_96_46 c241_94_45
private def pr26_2_1i : List AQInterval := [⟨0, 268, 4, 3411353, 3945946, 65272252929, 63230530445, 0⟩, ⟨1, 257, 3, 3945947, 5173802, 122308363030, 120778242553, 0⟩, ⟨2, 196, 0, 5173803, 8400000, 0, 0, 0⟩]
private theorem pr26_2_1ok : Graded 26 2 1 :=
  ⟨3, pr26_2_1, pr26_2_1i, by decide +kernel⟩

private def pr27_2_1 : Nat → Ticket 27 2 1
  | 0 => entry 465 c342_123_60 c315_121_59
  | _ => entry 4271 c342_123_60 c315_121_59
private def pr27_2_1i : List AQInterval := [⟨0, 374, 6, 3542424, 3999953, 0, 0, 0⟩, ⟨1, 336, 4, 3999954, 4882087, 374949663552, 368569998179, 0⟩, ⟨1, 250, 0, 4882088, 8400000, 1371473425774, 1371002961118, 0⟩]
private theorem pr27_2_1ok : Graded 27 2 1 :=
  ⟨2, pr27_2_1, pr27_2_1i, by decide +kernel⟩

private def pr28_2_1 : Nat → Ticket 28 2 1
  | 0 => entry 484 c356_128_63 c328_126_62
  | _ => entry 4449 c356_128_63 c328_126_62
private def pr28_2_1i : List AQInterval := [⟨0, 390, 6, 3673495, 4191381, 7740053127, 1920590617, 0⟩, ⟨1, 350, 4, 4191382, 5146135, 371262446844, 365708578012, 0⟩, ⟨1, 262, 0, 5146136, 8400000, 1317751065635, 1317261618865, 0⟩]
private theorem pr28_2_1ok : Graded 28 2 1 :=
  ⟨2, pr28_2_1, pr28_2_1i, by decide +kernel⟩

private def pr29_2_1 : Nat → Ticket 29 2 1
  | 0 => entry 484 c356_128_63 c327_126_62
  | _ => entry 4449 c356_128_63 c327_126_62
private def pr29_2_1i : List AQInterval := [⟨0, 394, 6, 3804566, 4307033, 0, 0, 0⟩, ⟨1, 353, 4, 4307034, 5314883, 305655024705, 300747489923, 0⟩, ⟨1, 262, 0, 5314884, 8400000, 1294108853065, 1293629313853, 0⟩]
private theorem pr29_2_1ok : Graded 29 2 1 :=
  ⟨2, pr29_2_1, pr29_2_1i, by decide +kernel⟩

private def pr30_2_1 : Nat → Ticket 30 2 1
  | 0 => entry 484 c356_128_63 c326_126_62
  | _ => entry 4449 c356_128_63 c326_126_62
private def pr30_2_1i : List AQInterval := [⟨0, 376, 5, 3935637, 4504658, 304340387537, 294826122704, 0⟩, ⟨1, 358, 4, 4504659, 5600852, 189972450830, 185671274156, 0⟩, ⟨1, 262, 0, 5600853, 8400000, 88116647508, 88013652894, 0⟩]
private theorem pr30_2_1ok : Graded 30 2 1 :=
  ⟨2, pr30_2_1, pr30_2_1i, by decide +kernel⟩

private def pr31_2_1 : Nat → Ticket 31 2 1
  | 0 => entry 544 c400_144_69 c369_142_68
  | _ => entry 5006 c400_144_69 c369_142_68
private def pr31_2_1i : List AQInterval := [⟨0, 435, 6, 4066708, 4628772, 69175420098, 59774990796, 0⟩, ⟨1, 392, 4, 4628773, 5656229, 709141585901, 695225164105, 0⟩, ⟨1, 294, 0, 5656230, 8400000, 1833893462585, 1833166990718, 0⟩]
private theorem pr31_2_1ok : Graded 31 2 1 :=
  ⟨2, pr31_2_1, pr31_2_1i, by decide +kernel⟩

private def pr32_2_1 : Nat → Ticket 32 2 1
  | 0 => entry 499 c367_132_66 c335_130_65
  | _ => entry 4585 c367_132_66 c335_130_65
private def pr32_2_1i : List AQInterval := [⟨0, 392, 5, 4197779, 4856814, 214871259507, 206234730457, 0⟩, ⟨1, 374, 4, 4856815, 6051243, 86623752172, 82253178403, 0⟩, ⟨1, 270, 0, 6051244, 8400000, 0, 0, 0⟩]
private theorem pr32_2_1ok : Graded 32 2 1 :=
  ⟨2, pr32_2_1, pr32_2_1i, by decide +kernel⟩

private def pr33_2_1 : Nat → Ticket 33 2 1
  | 0 => entry 2874 c400_144_69 c367_142_68
  | _ => entry 5006 c400_144_69 c367_142_68
private def pr33_2_1i : List AQInterval := [⟨0, 410, 5, 4328850, 4920213, 228764271677, 220749164698, 0⟩, ⟨1, 398, 4, 4920214, 6094350, 365698304282, 359051433945, 0⟩, ⟨1, 294, 0, 6094351, 8400000, 684494748077, 684110557091, 0⟩]
private theorem pr33_2_1ok : Graded 33 2 1 :=
  ⟨2, pr33_2_1, pr33_2_1i, by decide +kernel⟩

private def pr34_2_1 : Nat → Ticket 34 2 1
  | 0 => entry 544 c400_144_69 c366_142_68
  | _ => entry 5006 c400_144_69 c366_142_68
private def pr34_2_1i : List AQInterval := [⟨0, 423, 5, 4459921, 5126605, 391227122478, 381155473063, 0⟩, ⟨1, 403, 4, 5126606, 6375532, 215916685527, 209963119345, 0⟩, ⟨1, 294, 0, 6375533, 8400000, 0, 0, 0⟩]
private theorem pr34_2_1ok : Graded 34 2 1 :=
  ⟨2, pr34_2_1, pr34_2_1i, by decide +kernel⟩

private def pr35_2_1 : Nat → Ticket 35 2 1
  | 0 => entry 3039 c305_96_46 c270_94_45
  | 1 => entry 4558 c305_96_46 c270_94_45
  | _ => entry 6837 c305_96_46 c270_94_45
private def pr35_2_1i : List AQInterval := [⟨0, 322, 4, 4590992, 5063009, 52790841547, 50438271012, 0⟩, ⟨1, 333, 4, 5063010, 5802816, 0, 0, 0⟩, ⟨2, 283, 2, 5802817, 8400000, 275917731769, 274661311475, 0⟩]
private theorem pr35_2_1ok : Graded 35 2 1 :=
  ⟨3, pr35_2_1, pr35_2_1i, by decide +kernel⟩

private def pr36_2_1 : Nat → Ticket 36 2 1
  | 0 => entry 363 c267_96_46 c231_94_45
  | _ => entry 5815 c267_96_46 c231_94_45
private def pr36_2_1i : List AQInterval := [⟨0, 280, 3, 4722063, 5724997, 85459626028, 83898379965, 0⟩, ⟨1, 256, 2, 5724998, 8400000, 53269611590, 52487576759, 0⟩]
private theorem pr36_2_1ok : Graded 36 2 1 :=
  ⟨2, pr36_2_1, pr36_2_1i, by decide +kernel⟩

private def pr37_2_1 : Nat → Ticket 37 2 1
  | 0 => entry 363 c267_96_46 c230_94_45
  | _ => entry 5815 c267_96_46 c230_94_45
private def pr37_2_1i : List AQInterval := [⟨0, 282, 3, 4853134, 5892954, 47695851604, 46309080572, 0⟩, ⟨1, 223, 1, 5892955, 8400000, 355606371181, 354905640251, 0⟩]
private theorem pr37_2_1ok : Graded 37 2 1 :=
  ⟨2, pr37_2_1, pr37_2_1i, by decide +kernel⟩

private def pr38_2_1 : Nat → Ticket 38 2 1
  | 0 => entry 363 c267_96_46 c229_94_45
  | _ => entry 5815 c267_96_46 c229_94_45
private def pr38_2_1i : List AQInterval := [⟨0, 284, 3, 4984205, 6046067, 14521463882, 13161580218, 0⟩, ⟨1, 225, 1, 6046068, 8400000, 375710233990, 374743636109, 0⟩]
private theorem pr38_2_1ok : Graded 38 2 1 :=
  ⟨2, pr38_2_1, pr38_2_1i, by decide +kernel⟩

private def pr39_2_1 : Nat → Ticket 39 2 1
  | 0 => entry 363 c267_96_46 c228_94_45
  | _ => entry 5815 c267_96_46 c228_94_45
private def pr39_2_1i : List AQInterval := [⟨0, 286, 3, 5115276, 6167330, 0, 0, 0⟩, ⟨1, 225, 1, 6167331, 8400000, 337757248766, 337091760782, 0⟩]
private theorem pr39_2_1ok : Graded 39 2 1 :=
  ⟨2, pr39_2_1, pr39_2_1i, by decide +kernel⟩

private def pr40_2_1 : Nat → Ticket 40 2 1
  | 0 => entry 3236 c342_123_60 c302_121_59
  | _ => entry 4271 c342_123_60 c302_121_59
private def pr40_2_1i : List AQInterval := [⟨0, 333, 3, 5246347, 6297708, 324745008309, 320853015956, 0⟩, ⟨1, 319, 2, 6297709, 8400000, 561058253770, 557751848653, 0⟩]
private theorem pr40_2_1ok : Graded 40 2 1 :=
  ⟨2, pr40_2_1, pr40_2_1i, by decide +kernel⟩

private def pr41_2_1 : Nat → Ticket 41 2 1
  | _ => entry 3236 c342_123_60 c301_121_59
private def pr41_2_1i : List AQInterval := [⟨0, 336, 3, 5377418, 6535006, 269330250765, 265561110883, 0⟩, ⟨0, 324, 2, 6535007, 8400000, 544414083653, 540720847938, 0⟩]
private theorem pr41_2_1ok : Graded 41 2 1 :=
  ⟨1, pr41_2_1, pr41_2_1i, by decide +kernel⟩

private def pr42_2_1 : Nat → Ticket 42 2 1
  | _ => entry 3236 c342_123_60 c300_121_59
private def pr42_2_1i : List AQInterval := [⟨0, 338, 3, 5508489, 6715140, 198155110677, 194745556980, 0⟩, ⟨0, 326, 2, 6715141, 8400000, 456052665675, 453741218683, 0⟩]
private theorem pr42_2_1ok : Graded 42 2 1 :=
  ⟨1, pr42_2_1, pr42_2_1i, by decide +kernel⟩

private def pr43_2_1 : Nat → Ticket 43 2 1
  | 0 => entry 544 c400_144_69 c357_142_68
  | _ => entry 3793 c400_144_69 c357_142_68
private def pr43_2_1i : List AQInterval := [⟨0, 425, 4, 5639560, 6670770, 245834682816, 239279836244, 0⟩, ⟨1, 405, 3, 6670771, 8400000, 295682945726, 290790008892, 0⟩]
private theorem pr43_2_1ok : Graded 43 2 1 :=
  ⟨2, pr43_2_1, pr43_2_1i, by decide +kernel⟩

private def pr44_2_1 : Nat → Ticket 44 2 1
  | 0 => entry 2746 c299_96_46 c255_94_45
  | _ => entry 4783 c299_96_46 c255_94_45
private def pr44_2_1i : List AQInterval := [⟨0, 311, 3, 5770631, 6588061, 0, 0, 0⟩, ⟨1, 288, 2, 6588062, 8400000, 187829974456, 185961646665, 0⟩]
private theorem pr44_2_1ok : Graded 44 2 1 :=
  ⟨2, pr44_2_1, pr44_2_1i, by decide +kernel⟩

private def pr45_2_1 : Nat → Ticket 45 2 1
  | 0 => entry 3236 c342_123_60 c297_121_59
  | _ => entry 4271 c342_123_60 c297_121_59
private def pr45_2_1i : List AQInterval := [⟨0, 344, 3, 5901702, 7173680, 28397353102, 25850302579, 0⟩, ⟨1, 331, 2, 7173681, 8400000, 303931958494, 301928261385, 0⟩]
private theorem pr45_2_1ok : Graded 45 2 1 :=
  ⟨2, pr45_2_1, pr45_2_1i, by decide +kernel⟩

private def pr46_2_1 : Nat → Ticket 46 2 1
  | 0 => entry 365 c275_90_42 c229_88_41
  | _ => entry 3430 c299_96_46 c253_94_45
private def pr46_2_1i : List AQInterval := [⟨0, 308, 3, 6032773, 6832838, 0, 0, 0⟩, ⟨1, 293, 2, 6832839, 8400000, 199566623406, 196788550380, 0⟩]
private theorem pr46_2_1ok : Graded 46 2 1 :=
  ⟨2, pr46_2_1, pr46_2_1i, by decide +kernel⟩

private def pr47_2_1 : Nat → Ticket 47 2 1
  | 0 => entry 2709 c275_90_42 c228_88_41
  | _ => entry 2946 c299_96_46 c252_94_45
private def pr47_2_1i : List AQInterval := [⟨0, 265, 2, 6163844, 7171312, 171348554247, 167795525050, 0⟩, ⟨1, 299, 2, 7171313, 8400000, 150615607675, 149011188233, 0⟩]
private theorem pr47_2_1ok : Graded 47 2 1 :=
  ⟨2, pr47_2_1, pr47_2_1i, by decide +kernel⟩

private def pr48_2_1 : Nat → Ticket 48 2 1
  | 0 => entry 2464 c275_90_42 c227_88_41
  | _ => entry 3207 c299_96_46 c251_94_45
private def pr48_2_1i : List AQInterval := [⟨0, 267, 2, 6294915, 7487648, 127049431795, 125548338719, 0⟩, ⟨1, 303, 2, 7487649, 8400000, 79464864354, 78284871097, 0⟩]
private theorem pr48_2_1ok : Graded 48 2 1 :=
  ⟨2, pr48_2_1, pr48_2_1i, by decide +kernel⟩

private def pr49_2_1 : Nat → Ticket 49 2 1
  | 0 => entry 465 c342_123_60 c293_121_59
  | _ => entry 7440 c342_123_60 c293_121_59
private def pr49_2_1i : List AQInterval := [⟨0, 363, 3, 6425986, 7801316, 14611890927, 12047020374, 0⟩, ⟨1, 290, 1, 7801317, 8400000, 755190719642, 753814849058, 0⟩]
private theorem pr49_2_1ok : Graded 49 2 1 :=
  ⟨2, pr49_2_1, pr49_2_1i, by decide +kernel⟩

private def pr50_2_1 : Nat → Ticket 50 2 1
  | 0 => entry 2733 c395_123_60 c345_121_59
  | _ => entry 4761 c395_123_60 c345_121_59
private def pr50_2_1i : List AQInterval := [⟨0, 432, 4, 6557057, 7141802, 0, 0, 0⟩, ⟨1, 404, 3, 7141803, 8400000, 295918161721, 290566813431, 0⟩]
private theorem pr50_2_1ok : Graded 50 2 1 :=
  ⟨2, pr50_2_1, pr50_2_1i, by decide +kernel⟩

private def pr51_2_1 : Nat → Ticket 51 2 1
  | _ => entry 363 c267_96_46 c216_94_45
private def pr51_2_1i : List AQInterval := [⟨0, 273, 2, 6688128, 8400000, 5610364132, 4799857637, 0⟩]
private theorem pr51_2_1ok : Graded 51 2 1 :=
  ⟨1, pr51_2_1, pr51_2_1i, by decide +kernel⟩

private def pr52_2_1 : Nat → Ticket 52 2 1
  | _ => entry 363 c267_96_46 c215_94_45
private def pr52_2_1i : List AQInterval := [⟨0, 273, 2, 6819199, 8400000, 0, 0, 0⟩]
private theorem pr52_2_1ok : Graded 52 2 1 :=
  ⟨1, pr52_2_1, pr52_2_1i, by decide +kernel⟩

private def pr53_2_1 : Nat → Ticket 53 2 1
  | _ => entry 2154 c275_90_42 c222_88_41
private def pr53_2_1i : List AQInterval := [⟨0, 275, 2, 6950270, 8400000, 12504805455, 11776417483, 0⟩]
private theorem pr53_2_1ok : Graded 53 2 1 :=
  ⟨1, pr53_2_1, pr53_2_1i, by decide +kernel⟩

private def pr54_2_1 : Nat → Ticket 54 2 1
  | _ => entry 2746 c299_96_46 c245_94_45
private def pr54_2_1i : List AQInterval := [⟨0, 294, 2, 7081341, 8400000, 157530517096, 155366123454, 0⟩]
private theorem pr54_2_1ok : Graded 54 2 1 :=
  ⟨1, pr54_2_1, pr54_2_1i, by decide +kernel⟩

private def pr55_2_1 : Nat → Ticket 55 2 1
  | _ => entry 1952 c299_96_46 c244_94_45
private def pr55_2_1i : List AQInterval := [⟨0, 296, 2, 7212412, 8400000, 128057782350, 126566966136, 0⟩]
private theorem pr55_2_1ok : Graded 55 2 1 :=
  ⟨1, pr55_2_1, pr55_2_1i, by decide +kernel⟩

private def pr56_2_1 : Nat → Ticket 56 2 1
  | _ => entry 792 c299_96_46 c243_94_45
private def pr56_2_1i : List AQInterval := [⟨0, 300, 2, 7343483, 8400000, 145155768273, 143418120784, 0⟩]
private theorem pr56_2_1ok : Graded 56 2 1 :=
  ⟨1, pr56_2_1, pr56_2_1i, by decide +kernel⟩

private def pr57_2_1 : Nat → Ticket 57 2 1
  | _ => entry 395 c299_96_46 c242_94_45
private def pr57_2_1i : List AQInterval := [⟨0, 303, 2, 7474554, 8400000, 142807217833, 140362988722, 0⟩]
private theorem pr57_2_1ok : Graded 57 2 1 :=
  ⟨1, pr57_2_1, pr57_2_1i, by decide +kernel⟩

private def pr58_2_1 : Nat → Ticket 58 2 1
  | _ => entry 395 c299_96_46 c241_94_45
private def pr58_2_1i : List AQInterval := [⟨0, 304, 2, 7605625, 8400000, 96080237239, 94625974875, 0⟩]
private theorem pr58_2_1ok : Graded 58 2 1 :=
  ⟨1, pr58_2_1, pr58_2_1i, by decide +kernel⟩

private def pr59_2_1 : Nat → Ticket 59 2 1
  | _ => entry 395 c299_96_46 c240_94_45
private def pr59_2_1i : List AQInterval := [⟨0, 306, 2, 7736696, 8400000, 76097867512, 74891800892, 0⟩]
private theorem pr59_2_1ok : Graded 59 2 1 :=
  ⟨1, pr59_2_1, pr59_2_1i, by decide +kernel⟩

private def pr60_2_1 : Nat → Ticket 60 2 1
  | _ => entry 395 c299_96_46 c239_94_45
private def pr60_2_1i : List AQInterval := [⟨0, 307, 2, 7867767, 8400000, 44632870403, 43528570538, 0⟩]
private theorem pr60_2_1ok : Graded 60 2 1 :=
  ⟨1, pr60_2_1, pr60_2_1i, by decide +kernel⟩

theorem group_2_1 (d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 2 1) : Graded d 2 1 := by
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
  | 9 => exact pr9_2_1ok
  | 10 => exact pr10_2_1ok
  | 11 => exact pr11_2_1ok
  | 12 => exact pr12_2_1ok
  | 13 => exact pr13_2_1ok
  | 14 => exact pr14_2_1ok
  | 15 => exact pr15_2_1ok
  | 16 => exact pr16_2_1ok
  | 17 => exact pr17_2_1ok
  | 18 => exact pr18_2_1ok
  | 19 => exact pr19_2_1ok
  | 20 => exact pr20_2_1ok
  | 21 => exact pr21_2_1ok
  | 22 => exact pr22_2_1ok
  | 23 => exact pr23_2_1ok
  | 24 => exact pr24_2_1ok
  | 25 => exact pr25_2_1ok
  | 26 => exact pr26_2_1ok
  | 27 => exact pr27_2_1ok
  | 28 => exact pr28_2_1ok
  | 29 => exact pr29_2_1ok
  | 30 => exact pr30_2_1ok
  | 31 => exact pr31_2_1ok
  | 32 => exact pr32_2_1ok
  | 33 => exact pr33_2_1ok
  | 34 => exact pr34_2_1ok
  | 35 => exact pr35_2_1ok
  | 36 => exact pr36_2_1ok
  | 37 => exact pr37_2_1ok
  | 38 => exact pr38_2_1ok
  | 39 => exact pr39_2_1ok
  | 40 => exact pr40_2_1ok
  | 41 => exact pr41_2_1ok
  | 42 => exact pr42_2_1ok
  | 43 => exact pr43_2_1ok
  | 44 => exact pr44_2_1ok
  | 45 => exact pr45_2_1ok
  | 46 => exact pr46_2_1ok
  | 47 => exact pr47_2_1ok
  | 48 => exact pr48_2_1ok
  | 49 => exact pr49_2_1ok
  | 50 => exact pr50_2_1ok
  | 51 => exact pr51_2_1ok
  | 52 => exact pr52_2_1ok
  | 53 => exact pr53_2_1ok
  | 54 => exact pr54_2_1ok
  | 55 => exact pr55_2_1ok
  | 56 => exact pr56_2_1ok
  | 57 => exact pr57_2_1ok
  | 58 => exact pr58_2_1ok
  | 59 => exact pr59_2_1ok
  | 60 => exact pr60_2_1ok
  | _ + 61 => omega

end
end Koala7049
