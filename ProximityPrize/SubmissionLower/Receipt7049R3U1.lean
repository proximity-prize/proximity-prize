import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R2
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R35
import ProximityPrize.SubmissionLower.Bundle7049R5
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr2_3_1 : Nat → Ticket 2 3 1
  | 0 => entry 578 c450_128_63 c448_125_62
  | 1 => entry 8995 c434_128_63 c432_125_62
  | 2 => entry 9253 c450_128_63 c448_125_62
  | _ => entry 1935 c356_128_63 c354_125_62
private def pr2_3_1i : List AQInterval := [⟨0, 374, 20, 262139, 394292, 73673914162, 47589143079, 0⟩, ⟨1, 346, 19, 394293, 463970, 22538636483, 3025019832, 0⟩, ⟨2, 363, 18, 463971, 569195, 0, 0, 0⟩, ⟨2, 364, 15, 569196, 707657, 368074410216, 342753470074, 0⟩, ⟨2, 365, 12, 707658, 956093, 637754895816, 620870625039, 0⟩, ⟨3, 262, 0, 956094, 8400000, 0, 0, 0⟩]
private theorem pr2_3_1ok : Graded 2 3 1 :=
  ⟨4, pr2_3_1, pr2_3_1i, by decide +kernel⟩

private def pr3_3_1 : Nat → Ticket 3 3 1
  | 0 => entry 543 c431_112_54 c428_109_53
  | 1 => entry 8701 c431_112_54 c428_109_53
  | 2 => entry 4695 c398_112_54 c395_109_53
  | 3 => entry 5126 c311_112_54 c308_109_53
  | _ => entry 2230 c311_112_54 c308_109_53
private def pr3_3_1i : List AQInterval := [⟨0, 367, 17, 393210, 537560, 12831145753, 0, 0⟩, ⟨1, 348, 15, 537561, 645203, 91691962464, 80573343716, 0⟩, ⟨1, 354, 14, 645204, 791302, 96087024408, 75047163694, 0⟩, ⟨2, 344, 13, 791303, 913729, 146513124138, 129441986966, 0⟩, ⟨3, 279, 11, 913730, 1102201, 116240638365, 109551967135, 0⟩, ⟨4, 228, 0, 1102202, 8400000, 0, 0, 0⟩]
private theorem pr3_3_1ok : Graded 3 3 1 :=
  ⟨5, pr3_3_1, pr3_3_1i, by decide +kernel⟩

private def pr4_3_1 : Nat → Ticket 4 3 1
  | 0 => entry 569 c450_119_59 c446_116_58
  | 1 => entry 569 c450_119_54 c446_116_53
  | 2 => entry 4215 c450_124_62 c446_121_61
  | 3 => entry 5317 c450_129_59 c446_126_58
  | 4 => entry 6293 c450_129_64 c446_126_63
  | 5 => entry 7047 c450_134_67 c446_131_66
  | 6 => entry 6994 c450_136_64 c446_133_63
  | 7 => entry 6988 c450_136_64 c446_133_63
  | 8 => entry 6949 c450_136_64 c446_133_63
  | 9 => entry 3144 c299_96_46 c295_93_45
  | 10 => entry 3486 c275_90_42 c271_87_41
  | 11 => entry 3344 c275_90_42 c271_87_41
  | 12 => entry 3736 c275_90_42 c271_87_41
  | 13 => entry 4084 c275_90_42 c271_87_41
  | _ => entry 1946 c299_96_46 c295_93_45
private def pr4_3_1i : List AQInterval := [⟨0, 383, 17, 524281, 564931, 22648536008, 7660531415, 0⟩, ⟨1, 384, 17, 564932, 581462, 18322400413, 0, 0⟩, ⟨1, 386, 17, 581463, 602975, 20681760732, 1990755029, 0⟩, ⟨1, 388, 17, 602976, 622119, 23068897310, 4385605716, 0⟩, ⟨2, 381, 17, 622120, 640297, 48474671248, 28743022644, 0⟩, ⟨3, 384, 18, 640298, 657306, 40700331131, 18641200333, 0⟩, ⟨4, 380, 17, 657307, 675907, 134621387549, 114461046271, 0⟩, ⟨5, 384, 18, 675908, 693642, 75952513193, 54492336578, 0⟩, ⟨6, 386, 18, 693643, 712168, 144432171379, 134250913758, 0⟩, ⟨7, 384, 17, 712169, 741152, 58976191290, 36834944298, 0⟩, ⟨8, 387, 17, 741153, 786785, 66964116004, 45117297369, 0⟩, ⟨9, 267, 12, 786786, 828151, 4229713669, 0, 0⟩, ⟨10, 247, 11, 828152, 882113, 18609367560, 16013421287, 0⟩, ⟨11, 246, 10, 882114, 967772, 18205565836, 14842649264, 0⟩, ⟨12, 245, 9, 967773, 1092478, 62003547532, 57041162098, 0⟩, ⟨13, 239, 7, 1092479, 1348557, 165276933872, 162694129584, 0⟩, ⟨14, 220, 0, 1348558, 8400000, 0, 0, 0⟩]
private theorem pr4_3_1ok : Graded 4 3 1 :=
  ⟨15, pr4_3_1, pr4_3_1i, by decide +kernel⟩

private def pr12_3_1 : Nat → Ticket 12 3 1
  | 0 => entry 676 c494_182_91 c482_179_90
  | 1 => entry 2280 c424_182_91 c412_179_90
  | 2 => entry 2584 c452_182_91 c440_179_90
  | 3 => entry 3048 c345_112_54 c333_109_53
  | 4 => entry 3000 c299_96_46 c287_93_45
  | 5 => entry 2936 c275_90_42 c263_87_41
  | 6 => entry 3547 c275_90_42 c263_87_41
  | 7 => entry 4133 c275_90_42 c263_87_41
  | 8 => entry 4637 c275_90_42 c263_87_41
  | _ => entry 5383 c299_96_46 c287_93_45
private def pr12_3_1i : List AQInterval := [⟨0, 507, 16, 1572849, 1627314, 165020848013, 119424413426, 0⟩, ⟨1, 425, 13, 1627315, 1666887, 118622440648, 96601619888, 0⟩, ⟨2, 448, 13, 1666888, 1724725, 373945792559, 350179265516, 0⟩, ⟨3, 344, 10, 1724726, 1763707, 0, 0, 0⟩, ⟨4, 293, 8, 1763708, 1816170, 45636327293, 41986860976, 0⟩, ⟨5, 268, 7, 1816171, 1935527, 33936139337, 31994433916, 0⟩, ⟨6, 272, 7, 1935528, 2116938, 0, 0, 0⟩, ⟨7, 267, 6, 2116939, 2456406, 562919782, 0, 0⟩, ⟨8, 238, 3, 2456407, 3740982, 288188746810, 286999576260, 0⟩, ⟨9, 220, 0, 3740983, 8400000, 0, 0, 0⟩]
private theorem pr12_3_1ok : Graded 12 3 1 :=
  ⟨10, pr12_3_1, pr12_3_1i, by decide +kernel⟩

private def pr13_3_1 : Nat → Ticket 13 3 1
  | 0 => entry 499 c367_132_66 c354_129_65
  | 1 => entry 3474 c367_132_66 c354_129_65
  | 2 => entry 4585 c367_132_66 c354_129_65
  | _ => entry 6052 c367_132_66 c354_129_65
private def pr13_3_1i : List AQInterval := [⟨0, 377, 11, 1703920, 1784980, 42265105406, 29790975473, 0⟩, ⟨1, 364, 10, 1784981, 1898345, 46749646522, 37857285999, 0⟩, ⟨1, 360, 9, 1898346, 2052417, 161755052410, 145267851390, 0⟩, ⟨1, 369, 9, 2052418, 2278176, 15616026867, 9433337476, 0⟩, ⟨2, 354, 7, 2278177, 2670375, 347622626405, 337016924778, 0⟩, ⟨3, 279, 1, 2670376, 8400000, 1598791227065, 1597290805593, 0⟩]
private theorem pr13_3_1ok : Graded 13 3 1 :=
  ⟨4, pr13_3_1, pr13_3_1i, by decide +kernel⟩

private def pr14_3_1 : Nat → Ticket 14 3 1
  | 0 => entry 514 c378_136_64 c364_133_63
  | 1 => entry 3579 c378_136_64 c364_133_63
  | _ => entry 4724 c378_136_64 c364_133_63
private def pr14_3_1i : List AQInterval := [⟨0, 395, 11, 1834991, 1965456, 0, 0, 0⟩, ⟨1, 382, 10, 1965457, 2106439, 12157631217, 3878076473, 0⟩, ⟨1, 379, 9, 2106440, 2314070, 97875357696, 98841097764, 0⟩, ⟨1, 377, 8, 2314071, 2606099, 88838686427, 82514511315, 0⟩, ⟨2, 361, 6, 2606100, 3181889, 516201949761, 507893902471, 0⟩, ⟨1, 278, 0, 3181890, 8400000, 0, 0, 0⟩]
private theorem pr14_3_1ok : Graded 14 3 1 :=
  ⟨3, pr14_3_1, pr14_3_1i, by decide +kernel⟩

private def pr15_3_1 : Nat → Ticket 15 3 1
  | 0 => entry 510 c375_135_66 c360_132_65
  | 1 => entry 4800 c387_135_66 c372_132_65
  | _ => entry 4695 c375_135_66 c360_132_65
private def pr15_3_1i : List AQInterval := [⟨0, 390, 10, 1966062, 2136693, 36539151964, 26269674653, 0⟩, ⟨0, 400, 10, 2136694, 2302559, 0, 0, 0⟩, ⟨1, 381, 8, 2302560, 2597409, 167654456009, 156092540382, 0⟩, ⟨2, 372, 7, 2597410, 3049944, 71062781422, 63589586545, 0⟩, ⟨2, 272, 0, 3049945, 8400000, 1952351713603, 1951692027206, 0⟩]
private theorem pr15_3_1ok : Graded 15 3 1 :=
  ⟨3, pr15_3_1, pr15_3_1i, by decide +kernel⟩

private def pr16_3_1 : Nat → Ticket 16 3 1
  | 0 => entry 363 c267_96_46 c251_93_45
  | 1 => entry 3421 c276_96_46 c260_93_45
  | 2 => entry 4406 c267_96_46 c251_93_45
  | _ => entry 5815 c267_96_46 c251_93_45
private def pr16_3_1i : List AQInterval := [⟨0, 283, 7, 2097133, 2269738, 10960818064, 8089859845, 0⟩, ⟨1, 274, 6, 2269739, 2531851, 16014890685, 13586698154, 0⟩, ⟨2, 262, 5, 2531852, 3086424, 12821352501, 10638038819, 0⟩, ⟨3, 208, 1, 3086425, 8400000, 517352838942, 516834006254, 0⟩]
private theorem pr16_3_1ok : Graded 16 3 1 :=
  ⟨4, pr16_3_1, pr16_3_1i, by decide +kernel⟩

private def pr17_3_1 : Nat → Ticket 17 3 1
  | 0 => entry 3338 c267_96_46 c250_93_45
  | _ => entry 4406 c267_96_46 c250_93_45
private def pr17_3_1i : List AQInterval := [⟨0, 265, 6, 2228204, 2419621, 8925609159, 5418220255, 0⟩, ⟨0, 259, 5, 2419622, 2746542, 111957894815, 107567715092, 0⟩, ⟨1, 252, 4, 2746543, 3404980, 156927516618, 152550192527, 0⟩, ⟨0, 196, 0, 3404981, 8400000, 684639138871, 684436709686, 0⟩]
private theorem pr17_3_1ok : Graded 17 3 1 :=
  ⟨2, pr17_3_1, pr17_3_1i, by decide +kernel⟩

private def pr18_3_1 : Nat → Ticket 18 3 1
  | 0 => entry 363 c267_96_46 c249_93_45
  | 1 => entry 3338 c267_96_46 c249_93_45
  | _ => entry 4406 c267_96_46 c249_93_45
private def pr18_3_1i : List AQInterval := [⟨0, 280, 6, 2359275, 2631642, 39412936105, 36907023181, 0⟩, ⟨1, 265, 5, 2631643, 3042501, 4312195648, 2409820704, 0⟩, ⟨2, 260, 4, 3042502, 3895459, 48632916941, 46933644406, 0⟩, ⟨2, 196, 0, 3895460, 8400000, 0, 0, 0⟩]
private theorem pr18_3_1ok : Graded 18 3 1 :=
  ⟨3, pr18_3_1, pr18_3_1i, by decide +kernel⟩

private def pr19_3_1 : Nat → Ticket 19 3 1
  | 0 => entry 423 c311_112_54 c292_109_53
  | 1 => entry 3884 c311_112_54 c292_109_53
  | _ => entry 5126 c311_112_54 c292_109_53
private def pr19_3_1i : List AQInterval := [⟨0, 330, 7, 2490346, 2747059, 0, 0, 0⟩, ⟨1, 315, 6, 2747060, 3115279, 0, 0, 0⟩, ⟨2, 310, 5, 3115280, 3834823, 0, 0, 0⟩, ⟨1, 228, 0, 3834824, 8400000, 490510888604, 490368800644, 0⟩]
private theorem pr19_3_1ok : Graded 19 3 1 :=
  ⟨3, pr19_3_1, pr19_3_1i, by decide +kernel⟩

private def pr20_3_1 : Nat → Ticket 20 3 1
  | 0 => entry 2529 c267_96_46 c247_93_45
  | 1 => entry 3338 c267_96_46 c247_93_45
  | _ => entry 5815 c267_96_46 c247_93_45
private def pr20_3_1i : List AQInterval := [⟨0, 265, 5, 2621417, 2885492, 48463729755, 46087446285, 0⟩, ⟨1, 255, 4, 2885493, 3317834, 155342157061, 152197163421, 0⟩, ⟨2, 246, 3, 3317835, 4574189, 220502739822, 217810263403, 0⟩, ⟨2, 196, 0, 4574190, 8400000, 0, 0, 0⟩]
private theorem pr20_3_1ok : Graded 20 3 1 :=
  ⟨3, pr20_3_1, pr20_3_1i, by decide +kernel⟩

private def pr21_3_1 : Nat → Ticket 21 3 1
  | 0 => entry 514 c378_136_64 c357_133_63
  | 1 => entry 3579 c378_136_64 c357_133_63
  | _ => entry 4724 c378_136_64 c357_133_63
private def pr21_3_1i : List AQInterval := [⟨0, 406, 8, 2752488, 3043336, 0, 0, 0⟩, ⟨1, 375, 6, 3043337, 3451835, 278908013022, 266046370269, 0⟩, ⟨2, 370, 5, 3451836, 4193037, 415190906276, 406534171874, 0⟩, ⟨1, 278, 0, 4193038, 8400000, 986867305429, 986369294039, 0⟩]
private theorem pr21_3_1ok : Graded 21 3 1 :=
  ⟨3, pr21_3_1, pr21_3_1i, by decide +kernel⟩

private def pr22_3_1 : Nat → Ticket 22 3 1
  | 0 => entry 363 c267_96_46 c245_93_45
  | 1 => entry 4406 c267_96_46 c245_93_45
  | _ => entry 5815 c267_96_46 c245_93_45
private def pr22_3_1i : List AQInterval := [⟨0, 281, 5, 2883559, 3273950, 28648643727, 25834253769, 0⟩, ⟨1, 264, 4, 3273951, 4042089, 34486640, 0, 0⟩, ⟨2, 215, 1, 4042090, 8400000, 461616661261, 461085701071, 0⟩]
private theorem pr22_3_1ok : Graded 22 3 1 :=
  ⟨3, pr22_3_1, pr22_3_1i, by decide +kernel⟩

private def pr23_3_1 : Nat → Ticket 23 3 1
  | 0 => entry 363 c267_96_46 c244_93_45
  | 1 => entry 4515 c276_96_46 c253_93_45
  | _ => entry 5815 c267_96_46 c244_93_45
private def pr23_3_1i : List AQInterval := [⟨0, 285, 5, 3014630, 3423562, 0, 0, 0⟩, ⟨1, 274, 4, 3423563, 4198995, 11946752502, 10346309528, 0⟩, ⟨2, 216, 1, 4198996, 8400000, 449094485604, 448565498460, 0⟩]
private theorem pr23_3_1ok : Graded 23 3 1 :=
  ⟨3, pr23_3_1, pr23_3_1i, by decide +kernel⟩

private def pr24_3_1 : Nat → Ticket 24 3 1
  | 0 => entry 2529 c267_96_46 c243_93_45
  | 1 => entry 4406 c267_96_46 c243_93_45
  | _ => entry 5815 c267_96_46 c243_93_45
private def pr24_3_1i : List AQInterval := [⟨0, 262, 4, 3145701, 3548205, 95863931965, 93630390571, 0⟩, ⟨1, 270, 4, 3548206, 4287442, 0, 0, 0⟩, ⟨2, 215, 1, 4287443, 8400000, 443193420946, 442627487230, 0⟩]
private theorem pr24_3_1ok : Graded 24 3 1 :=
  ⟨3, pr24_3_1, pr24_3_1i, by decide +kernel⟩

private def pr25_3_1 : Nat → Ticket 25 3 1
  | 0 => entry 2529 c267_96_46 c242_93_45
  | _ => entry 4406 c267_96_46 c242_93_45
private def pr25_3_1i : List AQInterval := [⟨0, 265, 4, 3276772, 3727860, 47291573154, 45457726515, 0⟩, ⟨1, 253, 3, 3727861, 4771155, 140564332926, 138746599350, 0⟩, ⟨1, 196, 0, 4771156, 8400000, 516153406329, 516000277210, 0⟩]
private theorem pr25_3_1ok : Graded 25 3 1 :=
  ⟨2, pr25_3_1, pr25_3_1i, by decide +kernel⟩

private def pr26_3_1 : Nat → Ticket 26 3 1
  | 0 => entry 363 c267_96_46 c241_93_45
  | _ => entry 4406 c267_96_46 c241_93_45
private def pr26_3_1i : List AQInterval := [⟨0, 276, 4, 3407843, 3905379, 96702173457, 93941925416, 0⟩, ⟨1, 257, 3, 3905380, 5083664, 96766641828, 95126436480, 0⟩, ⟨1, 196, 0, 5083665, 8400000, 0, 0, 0⟩]
private theorem pr26_3_1ok : Graded 26 3 1 :=
  ⟨2, pr26_3_1, pr26_3_1i, by decide +kernel⟩

private def pr27_3_1 : Nat → Ticket 27 3 1
  | 0 => entry 363 c267_96_46 c240_93_45
  | 1 => entry 4406 c267_96_46 c240_93_45
  | _ => entry 5815 c267_96_46 c240_93_45
private def pr27_3_1i : List AQInterval := [⟨0, 280, 4, 3538914, 4120893, 58359949162, 55840285223, 0⟩, ⟨1, 261, 3, 4120894, 5398846, 41316519523, 40069394449, 0⟩, ⟨2, 196, 0, 5398847, 8400000, 0, 0, 0⟩]
private theorem pr27_3_1ok : Graded 27 3 1 :=
  ⟨3, pr27_3_1, pr27_3_1i, by decide +kernel⟩

private def pr28_3_1 : Nat → Ticket 28 3 1
  | 0 => entry 2943 c311_112_54 c283_109_53
  | _ => entry 5126 c311_112_54 c283_109_53
private def pr28_3_1i : List AQInterval := [⟨0, 305, 4, 3669985, 4172627, 173571929141, 169586924389, 0⟩, ⟨1, 316, 4, 4172628, 5129481, 0, 0, 0⟩, ⟨1, 226, 0, 5129482, 8400000, 1020557501292, 1020228957446, 0⟩]
private theorem pr28_3_1ok : Graded 28 3 1 :=
  ⟨2, pr28_3_1, pr28_3_1i, by decide +kernel⟩

private def pr29_3_1 : Nat → Ticket 29 3 1
  | 0 => entry 2943 c311_112_54 c282_109_53
  | _ => entry 5126 c311_112_54 c282_109_53
private def pr29_3_1i : List AQInterval := [⟨0, 308, 4, 3801056, 4360841, 101533836167, 98216629020, 0⟩, ⟨1, 296, 3, 4360842, 5657718, 265147693646, 261212598220, 0⟩, ⟨1, 228, 0, 5657719, 8400000, 0, 0, 0⟩]
private theorem pr29_3_1ok : Graded 29 3 1 :=
  ⟨2, pr29_3_1, pr29_3_1i, by decide +kernel⟩

private def pr30_3_1 : Nat → Ticket 30 3 1
  | 0 => entry 499 c367_132_66 c337_129_65
  | _ => entry 4585 c367_132_66 c337_129_65
private def pr30_3_1i : List AQInterval := [⟨0, 384, 5, 3932127, 4503473, 200012080316, 192983645741, 0⟩, ⟨1, 365, 4, 4503474, 5535292, 134970496936, 130615593432, 0⟩, ⟨1, 269, 0, 5535293, 8400000, 1742582552017, 1741938511046, 0⟩]
private theorem pr30_3_1ok : Graded 30 3 1 :=
  ⟨2, pr30_3_1, pr30_3_1i, by decide +kernel⟩

private def pr31_3_1 : Nat → Ticket 31 3 1
  | 0 => entry 484 c356_128_63 c325_125_62
  | _ => entry 4449 c356_128_63 c325_125_62
private def pr31_3_1i : List AQInterval := [⟨0, 380, 5, 4063198, 4674393, 22350076353, 17457077332, 0⟩, ⟨1, 362, 4, 4674394, 5758736, 0, 0, 0⟩, ⟨1, 262, 0, 5758737, 8400000, 1469213651901, 1468686011743, 0⟩]
private theorem pr31_3_1ok : Graded 31 3 1 :=
  ⟨2, pr31_3_1, pr31_3_1i, by decide +kernel⟩

private def pr32_3_1 : Nat → Ticket 32 3 1
  | 0 => entry 514 c378_136_64 c346_133_63
  | _ => entry 4724 c378_136_64 c346_133_63
private def pr32_3_1i : List AQInterval := [⟨0, 400, 5, 4194269, 4832932, 142043926405, 135485338758, 0⟩, ⟨1, 381, 4, 4832933, 5970704, 69086145930, 64360044559, 0⟩, ⟨1, 278, 0, 5970705, 8400000, 1580852935149, 1580259830643, 0⟩]
private theorem pr32_3_1ok : Graded 32 3 1 :=
  ⟨2, pr32_3_1, pr32_3_1i, by decide +kernel⟩

private def pr33_3_1 : Nat → Ticket 33 3 1
  | 0 => entry 514 c378_136_64 c345_133_63
  | _ => entry 4724 c378_136_64 c345_133_63
private def pr33_3_1i : List AQInterval := [⟨0, 403, 5, 4325340, 4962506, 37179918363, 31380313032, 0⟩, ⟨1, 384, 4, 4962507, 6120266, 2207944277, 0, 0⟩, ⟨1, 278, 0, 6120267, 8400000, 1636379507573, 1635772643702, 0⟩]
private theorem pr33_3_1ok : Graded 33 3 1 :=
  ⟨2, pr33_3_1, pr33_3_1i, by decide +kernel⟩

private def pr34_3_1 : Nat → Ticket 34 3 1
  | 0 => entry 2554 c356_128_63 c322_125_62
  | 1 => entry 4449 c356_128_63 c322_125_62
  | _ => entry 5872 c356_128_63 c322_125_62
private def pr34_3_1i : List AQInterval := [⟨0, 356, 4, 4456411, 5085770, 146623101373, 142196379622, 0⟩, ⟨1, 342, 3, 5085771, 6380853, 455110837340, 448468042564, 0⟩, ⟨2, 262, 0, 6380854, 8400000, 861910003401, 861579769861, 0⟩]
private theorem pr34_3_1ok : Graded 34 3 1 :=
  ⟨3, pr34_3_1, pr34_3_1i, by decide +kernel⟩

private def pr35_3_1 : Nat → Ticket 35 3 1
  | 0 => entry 484 c356_128_63 c321_125_62
  | 1 => entry 4449 c356_128_63 c321_125_62
  | _ => entry 5872 c356_128_63 c321_125_62
private def pr35_3_1i : List AQInterval := [⟨0, 369, 4, 4587482, 5326813, 308466416114, 300899958697, 0⟩, ⟨1, 347, 3, 5326814, 6844559, 306139633223, 301955477036, 0⟩, ⟨2, 262, 0, 6844560, 8400000, 0, 0, 0⟩]
private theorem pr35_3_1ok : Graded 35 3 1 :=
  ⟨3, pr35_3_1, pr35_3_1i, by decide +kernel⟩

private def pr36_3_1 : Nat → Ticket 36 3 1
  | 0 => entry 484 c356_128_63 c320_125_62
  | 1 => entry 5872 c356_128_63 c320_125_62
  | _ => entry 7751 c356_128_63 c320_125_62
private def pr36_3_1i : List AQInterval := [⟨0, 372, 4, 4718553, 5533167, 201131905467, 195265226682, 0⟩, ⟨1, 349, 3, 5533168, 7366390, 146861294447, 143762437434, 0⟩, ⟨2, 262, 0, 7366391, 8400000, 0, 0, 0⟩]
private theorem pr36_3_1ok : Graded 36 3 1 :=
  ⟨3, pr36_3_1, pr36_3_1i, by decide +kernel⟩

private def pr37_3_1 : Nat → Ticket 37 3 1
  | 0 => entry 2943 c311_112_54 c274_109_53
  | _ => entry 6766 c311_112_54 c274_109_53
private def pr37_3_1i : List AQInterval := [⟨0, 304, 3, 4849624, 5781824, 124879322091, 122449306877, 0⟩, ⟨1, 287, 2, 5781825, 8400000, 271208423820, 269507867339, 0⟩]
private theorem pr37_3_1ok : Graded 37 3 1 :=
  ⟨2, pr37_3_1, pr37_3_1i, by decide +kernel⟩

private def pr38_3_1 : Nat → Ticket 38 3 1
  | 0 => entry 2943 c311_112_54 c273_109_53
  | _ => entry 5126 c311_112_54 c273_109_53
private def pr38_3_1i : List AQInterval := [⟨0, 307, 3, 4980695, 5999717, 88486554997, 86274632470, 0⟩, ⟨1, 292, 2, 5999718, 8400000, 266861756277, 265091133273, 0⟩]
private theorem pr38_3_1ok : Graded 38 3 1 :=
  ⟨2, pr38_3_1, pr38_3_1i, by decide +kernel⟩

private def pr39_3_1 : Nat → Ticket 39 3 1
  | 0 => entry 2943 c311_112_54 c272_109_53
  | _ => entry 3884 c311_112_54 c272_109_53
private def pr39_3_1i : List AQInterval := [⟨0, 309, 3, 5111766, 6152913, 42201360532, 40375716700, 0⟩, ⟨1, 296, 2, 6152914, 8400000, 298852497630, 296735564572, 0⟩]
private theorem pr39_3_1ok : Graded 39 3 1 :=
  ⟨2, pr39_3_1, pr39_3_1i, by decide +kernel⟩

private def pr40_3_1 : Nat → Ticket 40 3 1
  | 0 => entry 2943 c311_112_54 c271_109_53
  | _ => entry 3884 c311_112_54 c271_109_53
private def pr40_3_1i : List AQInterval := [⟨0, 311, 3, 5242837, 6293605, 1360703141, 0, 0⟩, ⟨1, 298, 2, 6293606, 8400000, 268884033483, 266829225338, 0⟩]
private theorem pr40_3_1ok : Graded 40 3 1 :=
  ⟨2, pr40_3_1, pr40_3_1i, by decide +kernel⟩

private def pr41_3_1 : Nat → Ticket 41 3 1
  | 0 => entry 423 c311_112_54 c270_109_53
  | _ => entry 3884 c311_112_54 c270_109_53
private def pr41_3_1i : List AQInterval := [⟨0, 323, 3, 5373908, 6485221, 95810097238, 93412458550, 0⟩, ⟨1, 300, 2, 6485222, 8400000, 200315128694, 198740951351, 0⟩]
private theorem pr41_3_1ok : Graded 41 3 1 :=
  ⟨2, pr41_3_1, pr41_3_1i, by decide +kernel⟩

private def pr42_3_1 : Nat → Ticket 42 3 1
  | 0 => entry 514 c378_136_64 c336_133_63
  | _ => entry 6235 c378_136_64 c336_133_63
private def pr42_3_1i : List AQInterval := [⟨0, 406, 4, 5504979, 6468775, 0, 0, 0⟩, ⟨1, 381, 3, 6468776, 8400000, 0, 0, 0⟩]
private theorem pr42_3_1ok : Graded 42 3 1 :=
  ⟨2, pr42_3_1, pr42_3_1i, by decide +kernel⟩

private def pr43_3_1 : Nat → Ticket 43 3 1
  | 0 => entry 4023 c394_136_64 c351_133_63
  | _ => entry 6034 c394_136_64 c351_133_63
private def pr43_3_1i : List AQInterval := [⟨0, 409, 4, 5636050, 6491645, 0, 0, 0⟩, ⟨1, 394, 3, 6491646, 8400000, 196837808066, 192570475459, 0⟩]
private theorem pr43_3_1ok : Graded 43 3 1 :=
  ⟨2, pr43_3_1, pr43_3_1i, by decide +kernel⟩

private def pr44_3_1 : Nat → Ticket 44 3 1
  | _ => entry 2712 c378_136_64 c334_133_63
private def pr44_3_1i : List AQInterval := [⟨0, 369, 3, 5767121, 6811023, 398667473735, 393231191944, 0⟩, ⟨0, 392, 3, 6811024, 8400000, 0, 0, 0⟩]
private theorem pr44_3_1ok : Graded 44 3 1 :=
  ⟨1, pr44_3_1, pr44_3_1i, by decide +kernel⟩

private def pr45_3_1 : Nat → Ticket 45 3 1
  | 0 => entry 395 c299_96_46 c254_93_45
  | _ => entry 4142 c299_96_46 c254_93_45
private def pr45_3_1i : List AQInterval := [⟨0, 323, 3, 5898192, 6643180, 41089571409, 38922686001, 0⟩, ⟨1, 289, 2, 6643181, 8400000, 133601605034, 132152308327, 0⟩]
private theorem pr45_3_1ok : Graded 45 3 1 :=
  ⟨2, pr45_3_1, pr45_3_1i, by decide +kernel⟩

private def pr46_3_1 : Nat → Ticket 46 3 1
  | 0 => entry 2712 c378_136_64 c332_133_63
  | _ => entry 4724 c378_136_64 c332_133_63
private def pr46_3_1i : List AQInterval := [⟨0, 374, 3, 6029263, 7227187, 247620522450, 243543884482, 0⟩, ⟨1, 357, 2, 7227188, 8400000, 719150684865, 713548605818, 0⟩]
private theorem pr46_3_1ok : Graded 46 3 1 :=
  ⟨2, pr46_3_1, pr46_3_1i, by decide +kernel⟩

private def pr47_3_1 : Nat → Ticket 47 3 1
  | 0 => entry 3039 c305_96_46 c258_93_45
  | _ => entry 4558 c305_96_46 c258_93_45
private def pr47_3_1i : List AQInterval := [⟨0, 322, 3, 6160334, 6821986, 0, 0, 0⟩, ⟨1, 295, 2, 6821987, 8400000, 169137711776, 167216430128, 0⟩]
private theorem pr47_3_1ok : Graded 47 3 1 :=
  ⟨2, pr47_3_1, pr47_3_1i, by decide +kernel⟩

private def pr48_3_1 : Nat → Ticket 48 3 1
  | 0 => entry 2438 c275_90_42 c227_87_41
  | _ => entry 3077 c299_96_46 c251_93_45
private def pr48_3_1i : List AQInterval := [⟨0, 267, 2, 6291405, 7470606, 85870518377, 84801620233, 0⟩, ⟨1, 303, 2, 7470607, 8400000, 44484910083, 43387306870, 0⟩]
private theorem pr48_3_1ok : Graded 48 3 1 :=
  ⟨2, pr48_3_1, pr48_3_1i, by decide +kernel⟩

private def pr49_3_1 : Nat → Ticket 49 3 1
  | 0 => entry 2650 c275_90_42 c226_87_41
  | _ => entry 3143 c299_96_46 c250_93_45
private def pr49_3_1i : List AQInterval := [⟨0, 268, 2, 6422476, 7701907, 55991418001, 55036139633, 0⟩, ⟨1, 306, 2, 7701908, 8400000, 9981357521, 9023779570, 0⟩]
private theorem pr49_3_1ok : Graded 49 3 1 :=
  ⟨2, pr49_3_1, pr49_3_1i, by decide +kernel⟩

private def pr50_3_1 : Nat → Ticket 50 3 1
  | 0 => entry 2405 c275_90_42 c225_87_41
  | _ => entry 3488 c299_96_46 c249_93_45
private def pr50_3_1i : List AQInterval := [⟨0, 270, 2, 6553547, 7850177, 39323192055, 38451148059, 0⟩, ⟨1, 307, 2, 7850178, 8400000, 0, 0, 0⟩]
private theorem pr50_3_1ok : Graded 50 3 1 :=
  ⟨2, pr50_3_1, pr50_3_1i, by decide +kernel⟩

private def pr51_3_1 : Nat → Ticket 51 3 1
  | _ => entry 2230 c311_112_54 c260_109_53
private def pr51_3_1i : List AQInterval := [⟨0, 299, 2, 6684618, 8400000, 148884981611, 147283336547, 0⟩]
private theorem pr51_3_1ok : Graded 51 3 1 :=
  ⟨1, pr51_3_1, pr51_3_1i, by decide +kernel⟩

private def pr52_3_1 : Nat → Ticket 52 3 1
  | _ => entry 971 c311_112_54 c259_109_53
private def pr52_3_1i : List AQInterval := [⟨0, 303, 2, 6815689, 8400000, 152638497668, 151021494677, 0⟩]
private theorem pr52_3_1ok : Graded 52 3 1 :=
  ⟨1, pr52_3_1, pr52_3_1i, by decide +kernel⟩

private def pr53_3_1 : Nat → Ticket 53 3 1
  | _ => entry 514 c378_136_64 c325_133_63
private def pr53_3_1i : List AQInterval := [⟨0, 399, 3, 6946760, 8400000, 18198590660, 14727856642, 0⟩]
private theorem pr53_3_1ok : Graded 53 3 1 :=
  ⟨1, pr53_3_1, pr53_3_1i, by decide +kernel⟩

private def pr54_3_1 : Nat → Ticket 54 3 1
  | _ => entry 2746 c299_96_46 c245_93_45
private def pr54_3_1i : List AQInterval := [⟨0, 294, 2, 7077831, 8400000, 102760450816, 101341123954, 0⟩]
private theorem pr54_3_1ok : Graded 54 3 1 :=
  ⟨1, pr54_3_1, pr54_3_1i, by decide +kernel⟩

private def pr55_3_1 : Nat → Ticket 55 3 1
  | _ => entry 1926 c299_96_46 c244_93_45
private def pr55_3_1i : List AQInterval := [⟨0, 296, 2, 7208902, 8400000, 80254688894, 78884135645, 0⟩]
private theorem pr55_3_1ok : Graded 55 3 1 :=
  ⟨1, pr55_3_1, pr55_3_1i, by decide +kernel⟩

private def pr56_3_1 : Nat → Ticket 56 3 1
  | _ => entry 766 c299_96_46 c243_93_45
private def pr56_3_1i : List AQInterval := [⟨0, 300, 2, 7339973, 8400000, 89794043297, 88527005792, 0⟩]
private theorem pr56_3_1ok : Graded 56 3 1 :=
  ⟨1, pr56_3_1, pr56_3_1i, by decide +kernel⟩

private def pr57_3_1 : Nat → Ticket 57 3 1
  | _ => entry 395 c299_96_46 c242_93_45
private def pr57_3_1i : List AQInterval := [⟨0, 303, 2, 7471044, 8400000, 85470562566, 83960219104, 0⟩]
private theorem pr57_3_1ok : Graded 57 3 1 :=
  ⟨1, pr57_3_1, pr57_3_1i, by decide +kernel⟩

private def pr58_3_1 : Nat → Ticket 58 3 1
  | _ => entry 395 c299_96_46 c241_93_45
private def pr58_3_1i : List AQInterval := [⟨0, 304, 2, 7602115, 8400000, 52223037607, 51090592404, 0⟩]
private theorem pr58_3_1ok : Graded 58 3 1 :=
  ⟨1, pr58_3_1, pr58_3_1i, by decide +kernel⟩

private def pr59_3_1 : Nat → Ticket 59 3 1
  | _ => entry 395 c299_96_46 c240_93_45
private def pr59_3_1i : List AQInterval := [⟨0, 306, 2, 7733186, 8400000, 35196086238, 34155866514, 0⟩]
private theorem pr59_3_1ok : Graded 59 3 1 :=
  ⟨1, pr59_3_1, pr59_3_1i, by decide +kernel⟩

private def pr60_3_1 : Nat → Ticket 60 3 1
  | _ => entry 395 c299_96_46 c239_93_45
private def pr60_3_1i : List AQInterval := [⟨0, 307, 2, 7864257, 8400000, 7400515958, 6379913304, 0⟩]
private theorem pr60_3_1ok : Graded 60 3 1 :=
  ⟨1, pr60_3_1, pr60_3_1i, by decide +kernel⟩

theorem group_3_1 (d : Nat) (h1 : 2 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 3 1) : Graded d 3 1 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact pr2_3_1ok
  | 3 => exact pr3_3_1ok
  | 4 => exact pr4_3_1ok
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact pr12_3_1ok
  | 13 => exact pr13_3_1ok
  | 14 => exact pr14_3_1ok
  | 15 => exact pr15_3_1ok
  | 16 => exact pr16_3_1ok
  | 17 => exact pr17_3_1ok
  | 18 => exact pr18_3_1ok
  | 19 => exact pr19_3_1ok
  | 20 => exact pr20_3_1ok
  | 21 => exact pr21_3_1ok
  | 22 => exact pr22_3_1ok
  | 23 => exact pr23_3_1ok
  | 24 => exact pr24_3_1ok
  | 25 => exact pr25_3_1ok
  | 26 => exact pr26_3_1ok
  | 27 => exact pr27_3_1ok
  | 28 => exact pr28_3_1ok
  | 29 => exact pr29_3_1ok
  | 30 => exact pr30_3_1ok
  | 31 => exact pr31_3_1ok
  | 32 => exact pr32_3_1ok
  | 33 => exact pr33_3_1ok
  | 34 => exact pr34_3_1ok
  | 35 => exact pr35_3_1ok
  | 36 => exact pr36_3_1ok
  | 37 => exact pr37_3_1ok
  | 38 => exact pr38_3_1ok
  | 39 => exact pr39_3_1ok
  | 40 => exact pr40_3_1ok
  | 41 => exact pr41_3_1ok
  | 42 => exact pr42_3_1ok
  | 43 => exact pr43_3_1ok
  | 44 => exact pr44_3_1ok
  | 45 => exact pr45_3_1ok
  | 46 => exact pr46_3_1ok
  | 47 => exact pr47_3_1ok
  | 48 => exact pr48_3_1ok
  | 49 => exact pr49_3_1ok
  | 50 => exact pr50_3_1ok
  | 51 => exact pr51_3_1ok
  | 52 => exact pr52_3_1ok
  | 53 => exact pr53_3_1ok
  | 54 => exact pr54_3_1ok
  | 55 => exact pr55_3_1ok
  | 56 => exact pr56_3_1ok
  | 57 => exact pr57_3_1ok
  | 58 => exact pr58_3_1ok
  | 59 => exact pr59_3_1ok
  | 60 => exact pr60_3_1ok
  | _ + 61 => omega

end
end Koala7049
