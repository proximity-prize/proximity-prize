import ProximityPrize.SubmissionLower.Bundle7049R37
import ProximityPrize.SubmissionLower.Bundle7049R36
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
private def pr2_3_1i : List AQInterval := [⟨2,369,20,262139,394292,129565134784,110932167144,0⟩, ⟨1,347,19,394293,463970,23452859588,8311489988,0⟩, ⟨2,364,18,463971,569195,165878823863,150300934995,0⟩, ⟨1,359,16,569196,707657,218188363653,205181282853,0⟩, ⟨2,371,13,707658,956093,500818326913,489723246721,0⟩, ⟨3,262,0,956094,8400000,0,0,0⟩]
private theorem pr2_3_1ok : Graded 2 3 1 :=
  ⟨4, pr2_3_1, pr2_3_1i, by decide +kernel⟩

private def pr3_3_1 : Nat → Ticket 3 3 1
  | 0 => entry 543 c431_112_54 c428_109_53
  | 1 => entry 8701 c431_112_54 c428_109_53
  | 2 => entry 4695 c398_112_54 c395_109_53
  | 3 => entry 5126 c311_112_54 c308_109_53
  | 4 => entry 2230 c311_112_54 c308_109_53
  | _ => entry 5176 c311_112_54 c308_109_53
private def pr3_3_1i : List AQInterval := [⟨1,348,17,393210,537560,0,0,0⟩, ⟨1,353,16,537561,645203,0,0,0⟩, ⟨1,355,14,645204,791302,218609119785,209441997030,0⟩, ⟨2,349,14,791303,913729,0,0,0⟩, ⟨5,279,11,913730,1102201,135645587721,130955455324,0⟩, ⟨4,228,0,1102202,8400000,0,0,0⟩]
private theorem pr3_3_1ok : Graded 3 3 1 :=
  ⟨6, pr3_3_1, pr3_3_1i, by decide +kernel⟩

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
  | 14 => entry 1946 c299_96_46 c295_93_45
  | 15 => entry 619 c450_119_54 c446_116_53
  | 16 => entry 3194 c299_96_46 c295_93_45
  | 17 => entry 4284 c275_90_42 c271_87_41
  | _ => entry 696 c550_146_73 c546_143_72
private def pr4_3_1i : List AQInterval := [⟨18,469,21,524281,564931,0,0,0⟩, ⟨18,471,21,564932,581462,0,0,0⟩, ⟨18,472,21,581463,591107,0,0,0⟩, ⟨15,386,17,591108,600292,20682292585,7485830408,0⟩, ⟨1,387,17,600293,602975,21871330886,8625166914,0⟩, ⟨2,383,17,602976,622119,51360372113,37218271863,0⟩, ⟨2,382,17,622120,640297,49915189568,35827477248,0⟩, ⟨3,385,18,640298,657306,42350716791,26529526830,0⟩, ⟨4,381,17,657307,675907,136567920684,121516807722,0⟩, ⟨5,385,18,675908,693642,77991685229,60974608797,0⟩, ⟨6,387,18,693643,712168,154293194750,136738432866,0⟩, ⟨7,389,18,712169,741152,0,0,0⟩, ⟨8,388,17,741153,786785,69650767779,53900985247,0⟩, ⟨16,267,12,786786,828151,4232290823,428267803,0⟩, ⟨10,248,11,828152,882113,20382683052,17525760275,0⟩, ⟨10,246,10,882114,967772,18207063571,15734814550,0⟩, ⟨12,246,9,967773,1092478,93783268833,91449329109,0⟩, ⟨17,239,7,1092479,1348557,180489552823,178672641205,0⟩, ⟨14,220,0,1348558,8400000,0,0,0⟩]
private theorem pr4_3_1ok : Graded 4 3 1 :=
  ⟨19, pr4_3_1, pr4_3_1i, by decide +kernel⟩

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
  | 9 => entry 5383 c299_96_46 c287_93_45
  | 10 => entry 672 c490_182_91 c478_179_90
  | _ => entry 3780 c424_182_91 c412_179_90
private def pr12_3_1i : List AQInterval := [⟨10, 502, 16, 1572849, 1604830, 132704981141, 103001880486, 0⟩, ⟨2, 463, 15, 1604831, 1627314, 138372398395, 113674908895, 0⟩, ⟨11, 422, 13, 1627315, 1666887, 89237305892, 71034415183, 0⟩, ⟨2, 449, 13, 1666888, 1724725, 383879677836, 363197140964, 0⟩, ⟨3, 345, 10, 1724726, 1763707, 6742892216, 1700678072, 0⟩, ⟨9, 292, 8, 1763708, 1816170, 58025320281, 55425045093, 0⟩, ⟨6, 268, 7, 1816171, 1935527, 33938838206, 32160074843, 0⟩, ⟨6, 273, 7, 1935528, 2116938, 0, 0, 0⟩, ⟨7, 268, 6, 2116939, 2456406, 53665072967, 52147076837, 0⟩, ⟨9, 238, 2, 2456407, 3740982, 565637166274, 564818652297, 0⟩, ⟨9, 220, 0, 3740983, 8400000, 0, 0, 0⟩]
private theorem pr12_3_1ok : Graded 12 3 1 :=
  ⟨12, pr12_3_1, pr12_3_1i, by decide +kernel⟩

private def pr13_3_1 : Nat → Ticket 13 3 1
  | 0 => entry 499 c367_132_66 c354_129_65
  | 1 => entry 3474 c367_132_66 c354_129_65
  | 2 => entry 4585 c367_132_66 c354_129_65
  | _ => entry 6052 c367_132_66 c354_129_65
private def pr13_3_1i : List AQInterval := [⟨1, 375, 11, 1703920, 1784980, 33959158870, 25884796455, 0⟩, ⟨1, 365, 10, 1784981, 1898345, 51994429555, 45009112130, 0⟩, ⟨1, 361, 9, 1898346, 2052417, 270204297648, 263638646184, 0⟩, ⟨1, 370, 9, 2052418, 2278176, 21713300125, 15513764044, 0⟩, ⟨3, 354, 7, 2278177, 2670375, 484293448068, 479093542485, 0⟩, ⟨3, 279, 1, 2670376, 8400000, 1650070408339, 1648796946958, 0⟩]
private theorem pr13_3_1ok : Graded 13 3 1 :=
  ⟨4, pr13_3_1, pr13_3_1i, by decide +kernel⟩

private def pr14_3_1 : Nat → Ticket 14 3 1
  | 0 => entry 514 c378_136_64 c364_133_63
  | 1 => entry 3579 c378_136_64 c364_133_63
  | 2 => entry 4724 c378_136_64 c364_133_63
  | _ => entry 4924 c378_136_64 c364_133_63
private def pr14_3_1i : List AQInterval := [⟨0, 396, 11, 1834991, 1965456, 1814872236, 0, 0⟩, ⟨1, 383, 10, 1965457, 2106439, 17942148161, 10344075239, 0⟩, ⟨1, 380, 9, 2106440, 2314070, 112112319072, 105257985712, 0⟩, ⟨1, 378, 8, 2314071, 2606099, 247433224677, 241216511694, 0⟩, ⟨3, 361, 6, 2606100, 3181889, 531399798751, 526663822131, 0⟩, ⟨1, 278, 0, 3181890, 8400000, 0, 0, 0⟩]
private theorem pr14_3_1ok : Graded 14 3 1 :=
  ⟨4, pr14_3_1, pr14_3_1i, by decide +kernel⟩

private def pr15_3_1 : Nat → Ticket 15 3 1
  | 0 => entry 510 c375_135_66 c360_132_65
  | 1 => entry 4800 c387_135_66 c372_132_65
  | _ => entry 4695 c375_135_66 c360_132_65
private def pr15_3_1i : List AQInterval := [⟨1, 389, 10, 1966062, 2136693, 37228399195, 29464794247, 0⟩, ⟨1, 400, 10, 2136694, 2302559, 95858049030, 87674878795, 0⟩, ⟨1, 382, 8, 2302560, 2597409, 258938739262, 252649866991, 0⟩, ⟨2, 373, 7, 2597410, 3049944, 249551773001, 244291800995, 0⟩, ⟨2, 272, 0, 3049945, 8400000, 1990489950000, 1989813183417, 0⟩]
private theorem pr15_3_1ok : Graded 15 3 1 :=
  ⟨3, pr15_3_1, pr15_3_1i, by decide +kernel⟩

private def pr16_3_1 : Nat → Ticket 16 3 1
  | 0 => entry 363 c267_96_46 c251_93_45
  | 1 => entry 3421 c276_96_46 c260_93_45
  | 2 => entry 4406 c267_96_46 c251_93_45
  | _ => entry 5815 c267_96_46 c251_93_45
private def pr16_3_1i : List AQInterval := [⟨1, 283, 7, 2097133, 2269738, 27823754715, 25740661041, 0⟩, ⟨1, 275, 6, 2269739, 2531851, 35445294309, 33750794285, 0⟩, ⟨2, 263, 5, 2531852, 3086424, 54873197221, 53533969351, 0⟩, ⟨3, 208, 1, 3086425, 8400000, 524594860068, 524144891233, 0⟩]
private theorem pr16_3_1ok : Graded 16 3 1 :=
  ⟨4, pr16_3_1, pr16_3_1i, by decide +kernel⟩

private def pr17_3_1 : Nat → Ticket 17 3 1
  | 0 => entry 3338 c267_96_46 c250_93_45
  | 1 => entry 4406 c267_96_46 c250_93_45
  | _ => entry 4906 c267_96_46 c250_93_45
private def pr17_3_1i : List AQInterval := [⟨0, 266, 6, 2228204, 2419621, 59476439537, 57809906910, 0⟩, ⟨1, 259, 5, 2419622, 2746542, 137388677136, 135965396064, 0⟩, ⟨2, 252, 4, 2746543, 3404980, 192468335628, 191312762702, 0⟩, ⟨0, 196, 0, 3404981, 8400000, 690044600000, 689809984836, 0⟩]
private theorem pr17_3_1ok : Graded 17 3 1 :=
  ⟨3, pr17_3_1, pr17_3_1i, by decide +kernel⟩

private def pr18_3_1 : Nat → Ticket 18 3 1
  | 0 => entry 363 c267_96_46 c249_93_45
  | 1 => entry 3338 c267_96_46 c249_93_45
  | _ => entry 4406 c267_96_46 c249_93_45
private def pr18_3_1i : List AQInterval := [⟨1, 280, 6, 2359275, 2631642, 44831129741, 43081849478, 0⟩, ⟨1, 266, 5, 2631643, 3042501, 64477612036, 63107005838, 0⟩, ⟨2, 262, 4, 3042502, 3895459, 106197504297, 105086179192, 0⟩, ⟨2, 196, 0, 3895460, 8400000, 0, 0, 0⟩]
private theorem pr18_3_1ok : Graded 18 3 1 :=
  ⟨3, pr18_3_1, pr18_3_1i, by decide +kernel⟩

private def pr19_3_1 : Nat → Ticket 19 3 1
  | 0 => entry 423 c311_112_54 c292_109_53
  | 1 => entry 3884 c311_112_54 c292_109_53
  | _ => entry 5126 c311_112_54 c292_109_53
private def pr19_3_1i : List AQInterval := [⟨0, 331, 7, 2490346, 2747059, 18819560446, 15665456010, 0⟩, ⟨1, 316, 6, 2747060, 3115279, 0, 0, 0⟩, ⟨2, 311, 5, 3115280, 3834823, 52745537601, 50680246446, 0⟩, ⟨1, 229, 0, 3834824, 8400000, 1108027350000, 1107650620701, 0⟩]
private theorem pr19_3_1ok : Graded 19 3 1 :=
  ⟨3, pr19_3_1, pr19_3_1i, by decide +kernel⟩

private def pr20_3_1 : Nat → Ticket 20 3 1
  | 0 => entry 2529 c267_96_46 c247_93_45
  | 1 => entry 3338 c267_96_46 c247_93_45
  | 2 => entry 5815 c267_96_46 c247_93_45
  | _ => entry 7315 c267_96_46 c247_93_45
private def pr20_3_1i : List AQInterval := [⟨0, 266, 5, 2621417, 2885492, 62679862037, 61309867074, 0⟩, ⟨2, 255, 4, 2885493, 3317834, 160656394949, 159519085565, 0⟩, ⟨3, 246, 3, 3317835, 4574189, 252840173227, 251933815592, 0⟩, ⟨2, 196, 0, 4574190, 8400000, 0, 0, 0⟩]
private theorem pr20_3_1ok : Graded 20 3 1 :=
  ⟨4, pr20_3_1, pr20_3_1i, by decide +kernel⟩

private def pr21_3_1 : Nat → Ticket 21 3 1
  | 0 => entry 514 c378_136_64 c357_133_63
  | 1 => entry 3579 c378_136_64 c357_133_63
  | 2 => entry 4724 c378_136_64 c357_133_63
  | _ => entry 4924 c378_136_64 c357_133_63
private def pr21_3_1i : List AQInterval := [⟨0, 407, 8, 2752488, 3043336, 0, 0, 0⟩, ⟨1, 377, 6, 3043337, 3451835, 402589138364, 397808758917, 0⟩, ⟨3, 370, 5, 3451836, 4193037, 447259010491, 443320072325, 0⟩, ⟨1, 279, 0, 4193038, 8400000, 2018877950000, 2018191531497, 0⟩]
private theorem pr21_3_1ok : Graded 21 3 1 :=
  ⟨4, pr21_3_1, pr21_3_1i, by decide +kernel⟩

private def pr22_3_1 : Nat → Ticket 22 3 1
  | 0 => entry 363 c267_96_46 c245_93_45
  | 1 => entry 4406 c267_96_46 c245_93_45
  | _ => entry 5815 c267_96_46 c245_93_45
private def pr22_3_1i : List AQInterval := [⟨0, 283, 5, 2883559, 3273950, 66531374596, 65050255512, 0⟩, ⟨1, 265, 4, 3273951, 4042089, 32522701376, 31474041840, 0⟩, ⟨2, 215, 1, 4042090, 8400000, 496507653107, 496061672880, 0⟩]
private theorem pr22_3_1ok : Graded 22 3 1 :=
  ⟨3, pr22_3_1, pr22_3_1i, by decide +kernel⟩

private def pr23_3_1 : Nat → Ticket 23 3 1
  | 0 => entry 363 c267_96_46 c244_93_45
  | 1 => entry 4515 c276_96_46 c253_93_45
  | _ => entry 5815 c267_96_46 c244_93_45
private def pr23_3_1i : List AQInterval := [⟨0, 286, 5, 3014630, 3423562, 28961947064, 27511553525, 0⟩, ⟨1, 275, 4, 3423563, 4198995, 29730843558, 28636936653, 0⟩, ⟨2, 216, 1, 4198996, 8400000, 485913853107, 485471474772, 0⟩]
private theorem pr23_3_1ok : Graded 23 3 1 :=
  ⟨3, pr23_3_1, pr23_3_1i, by decide +kernel⟩

private def pr24_3_1 : Nat → Ticket 24 3 1
  | 0 => entry 2529 c267_96_46 c243_93_45
  | 1 => entry 4406 c267_96_46 c243_93_45
  | _ => entry 5815 c267_96_46 c243_93_45
private def pr24_3_1i : List AQInterval := [⟨0, 264, 4, 3145701, 3548205, 148621998630, 147451772044, 0⟩, ⟨1, 271, 4, 3548206, 4287442, 0, 0, 0⟩, ⟨2, 215, 1, 4287443, 8400000, 480755605420, 480316828977, 0⟩]
private theorem pr24_3_1ok : Graded 24 3 1 :=
  ⟨3, pr24_3_1, pr24_3_1i, by decide +kernel⟩

private def pr25_3_1 : Nat → Ticket 25 3 1
  | 0 => entry 2529 c267_96_46 c242_93_45
  | 1 => entry 4406 c267_96_46 c242_93_45
  | _ => entry 4606 c267_96_46 c242_93_45
private def pr25_3_1i : List AQInterval := [⟨0, 266, 4, 3276772, 3727860, 75859004297, 74757994282, 0⟩, ⟨2, 253, 3, 3727861, 4771155, 146554408323, 145712228765, 0⟩, ⟨1, 197, 0, 4771156, 8400000, 657884850000, 657661169151, 0⟩]
private theorem pr25_3_1ok : Graded 25 3 1 :=
  ⟨3, pr25_3_1, pr25_3_1i, by decide +kernel⟩

private def pr26_3_1 : Nat → Ticket 26 3 1
  | 0 => entry 363 c267_96_46 c241_93_45
  | 1 => entry 4406 c267_96_46 c241_93_45
  | _ => entry 4906 c267_96_46 c241_93_45
private def pr26_3_1i : List AQInterval := [⟨1, 276, 4, 3407843, 3905379, 108805912155, 107620079501, 0⟩, ⟨2, 257, 3, 3905380, 5083664, 129573301267, 128731258338, 0⟩, ⟨1, 196, 0, 5083665, 8400000, 0, 0, 0⟩]
private theorem pr26_3_1ok : Graded 26 3 1 :=
  ⟨3, pr26_3_1, pr26_3_1i, by decide +kernel⟩

private def pr27_3_1 : Nat → Ticket 27 3 1
  | 0 => entry 363 c267_96_46 c240_93_45
  | 1 => entry 4406 c267_96_46 c240_93_45
  | _ => entry 5815 c267_96_46 c240_93_45
private def pr27_3_1i : List AQInterval := [⟨1, 280, 4, 3538914, 4120893, 118772226288, 117554347342, 0⟩, ⟨1, 263, 3, 4120894, 5398846, 87599951268, 86772179278, 0⟩, ⟨2, 196, 0, 5398847, 8400000, 0, 0, 0⟩]
private theorem pr27_3_1ok : Graded 27 3 1 :=
  ⟨3, pr27_3_1, pr27_3_1i, by decide +kernel⟩

private def pr28_3_1 : Nat → Ticket 28 3 1
  | 0 => entry 2943 c311_112_54 c283_109_53
  | _ => entry 5126 c311_112_54 c283_109_53
private def pr28_3_1i : List AQInterval := [⟨0, 306, 4, 3669985, 4172627, 202746467326, 200973525477, 0⟩, ⟨1, 317, 4, 4172628, 5129481, 0, 0, 0⟩, ⟨1, 226, 0, 5129482, 8400000, 1035948150000, 1035595927629, 0⟩]
private theorem pr28_3_1ok : Graded 28 3 1 :=
  ⟨2, pr28_3_1, pr28_3_1i, by decide +kernel⟩

private def pr29_3_1 : Nat → Ticket 29 3 1
  | 0 => entry 2943 c311_112_54 c282_109_53
  | 1 => entry 5126 c311_112_54 c282_109_53
  | _ => entry 5626 c311_112_54 c282_109_53
private def pr29_3_1i : List AQInterval := [⟨0, 309, 4, 3801056, 4360841, 161433479982, 159684697496, 0⟩, ⟨2, 296, 3, 4360842, 5657718, 296982005232, 295606810377, 0⟩, ⟨1, 228, 0, 5657719, 8400000, 0, 0, 0⟩]
private theorem pr29_3_1ok : Graded 29 3 1 :=
  ⟨3, pr29_3_1, pr29_3_1i, by decide +kernel⟩

private def pr30_3_1 : Nat → Ticket 30 3 1
  | 0 => entry 499 c367_132_66 c337_129_65
  | _ => entry 4585 c367_132_66 c337_129_65
private def pr30_3_1i : List AQInterval := [⟨0, 386, 5, 3932127, 4503473, 312949549251, 309127196372, 0⟩, ⟨1, 366, 4, 4503474, 5535292, 170399852617, 167667355713, 0⟩, ⟨1, 268, 0, 5535293, 8400000, 1745262750000, 1744669360665, 0⟩]
private theorem pr30_3_1ok : Graded 30 3 1 :=
  ⟨2, pr30_3_1, pr30_3_1i, by decide +kernel⟩

private def pr31_3_1 : Nat → Ticket 31 3 1
  | 0 => entry 484 c356_128_63 c325_125_62
  | _ => entry 4449 c356_128_63 c325_125_62
private def pr31_3_1i : List AQInterval := [⟨0, 381, 5, 4063198, 4674393, 86410090729, 83097402372, 0⟩, ⟨1, 363, 4, 4674394, 5758736, 65719384786, 63247933167, 0⟩, ⟨1, 263, 0, 5758737, 8400000, 1592305950000, 1591764565977, 0⟩]
private theorem pr31_3_1ok : Graded 31 3 1 :=
  ⟨2, pr31_3_1, pr31_3_1i, by decide +kernel⟩

private def pr32_3_1 : Nat → Ticket 32 3 1
  | 0 => entry 514 c378_136_64 c346_133_63
  | _ => entry 4724 c378_136_64 c346_133_63
private def pr32_3_1i : List AQInterval := [⟨0, 402, 5, 4194269, 4832932, 263629736810, 259534562185, 0⟩, ⟨1, 382, 4, 4832933, 5970704, 143548448001, 140581693086, 0⟩, ⟨1, 279, 0, 5970705, 8400000, 1911654500000, 1911004537470, 0⟩]
private theorem pr32_3_1ok : Graded 32 3 1 :=
  ⟨2, pr32_3_1, pr32_3_1i, by decide +kernel⟩

private def pr33_3_1 : Nat → Ticket 33 3 1
  | 0 => entry 514 c378_136_64 c345_133_63
  | _ => entry 4724 c378_136_64 c345_133_63
private def pr33_3_1i : List AQInterval := [⟨0, 404, 5, 4325340, 4962506, 82017218402, 78128883304, 0⟩, ⟨1, 385, 4, 4962507, 6120266, 81402716740, 78472063841, 0⟩, ⟨1, 279, 0, 6120267, 8400000, 1900976100000, 1900329768126, 0⟩]
private theorem pr33_3_1ok : Graded 33 3 1 :=
  ⟨2, pr33_3_1, pr33_3_1i, by decide +kernel⟩

private def pr34_3_1 : Nat → Ticket 34 3 1
  | 0 => entry 2554 c356_128_63 c322_125_62
  | 1 => entry 4449 c356_128_63 c322_125_62
  | _ => entry 5872 c356_128_63 c322_125_62
private def pr34_3_1i : List AQInterval := [⟨0, 357, 4, 4456411, 5085770, 245508385272, 242896293673, 0⟩, ⟨2, 342, 3, 5085771, 6380853, 536768108799, 534635087213, 0⟩, ⟨2, 263, 0, 6380854, 8400000, 1563880350000, 1563348630681, 0⟩]
private theorem pr34_3_1ok : Graded 34 3 1 :=
  ⟨3, pr34_3_1, pr34_3_1i, by decide +kernel⟩

private def pr35_3_1 : Nat → Ticket 35 3 1
  | 0 => entry 484 c356_128_63 c321_125_62
  | 1 => entry 4449 c356_128_63 c321_125_62
  | _ => entry 5872 c356_128_63 c321_125_62
private def pr35_3_1i : List AQInterval := [⟨1, 369, 4, 4587482, 5326813, 390740476433, 387872193474, 0⟩, ⟨2, 347, 3, 5326814, 6844559, 454934071036, 452838650390, 0⟩, ⟨2, 262, 0, 6844560, 8400000, 0, 0, 0⟩]
private theorem pr35_3_1ok : Graded 35 3 1 :=
  ⟨3, pr35_3_1, pr35_3_1i, by decide +kernel⟩

private def pr36_3_1 : Nat → Ticket 36 3 1
  | 0 => entry 484 c356_128_63 c320_125_62
  | 1 => entry 5872 c356_128_63 c320_125_62
  | _ => entry 7751 c356_128_63 c320_125_62
private def pr36_3_1i : List AQInterval := [⟨0, 374, 4, 4718553, 5533167, 281705224078, 278912080677, 0⟩, ⟨1, 351, 3, 5533168, 7366390, 243384819892, 241440311969, 0⟩, ⟨2, 262, 0, 7366391, 8400000, 0, 0, 0⟩]
private theorem pr36_3_1ok : Graded 36 3 1 :=
  ⟨3, pr36_3_1, pr36_3_1i, by decide +kernel⟩

private def pr37_3_1 : Nat → Ticket 37 3 1
  | 0 => entry 2943 c311_112_54 c274_109_53
  | _ => entry 6766 c311_112_54 c274_109_53
private def pr37_3_1i : List AQInterval := [⟨0, 305, 3, 4849624, 5781824, 160768983806, 159462932014, 0⟩, ⟨1, 288, 2, 5781825, 8400000, 337179289985, 336217695882, 0⟩]
private theorem pr37_3_1ok : Graded 37 3 1 :=
  ⟨2, pr37_3_1, pr37_3_1i, by decide +kernel⟩

private def pr38_3_1 : Nat → Ticket 38 3 1
  | 0 => entry 2943 c311_112_54 c273_109_53
  | _ => entry 5126 c311_112_54 c273_109_53
private def pr38_3_1i : List AQInterval := [⟨0, 308, 3, 4980695, 5999717, 131835783805, 130539569301, 0⟩, ⟨1, 293, 2, 5999718, 8400000, 334281721044, 333305978249, 0⟩]
private theorem pr38_3_1ok : Graded 38 3 1 :=
  ⟨2, pr38_3_1, pr38_3_1i, by decide +kernel⟩

private def pr39_3_1 : Nat → Ticket 39 3 1
  | 0 => entry 2943 c311_112_54 c272_109_53
  | _ => entry 3884 c311_112_54 c272_109_53
private def pr39_3_1i : List AQInterval := [⟨0, 310, 3, 5111766, 6152913, 97274343369, 95997521394, 0⟩, ⟨1, 295, 2, 6152914, 8400000, 278906333656, 277959495485, 0⟩]
private theorem pr39_3_1ok : Graded 39 3 1 :=
  ⟨2, pr39_3_1, pr39_3_1i, by decide +kernel⟩

private def pr40_3_1 : Nat → Ticket 40 3 1
  | 0 => entry 2943 c311_112_54 c271_109_53
  | _ => entry 3884 c311_112_54 c271_109_53
private def pr40_3_1i : List AQInterval := [⟨0, 312, 3, 5242837, 6293605, 62684702951, 61427297475, 0⟩, ⟨1, 299, 2, 6293606, 8400000, 336441346021, 335444875568, 0⟩]
private theorem pr40_3_1ok : Graded 40 3 1 :=
  ⟨2, pr40_3_1, pr40_3_1i, by decide +kernel⟩

private def pr41_3_1 : Nat → Ticket 41 3 1
  | 0 => entry 423 c311_112_54 c270_109_53
  | _ => entry 3884 c311_112_54 c270_109_53
private def pr41_3_1i : List AQInterval := [⟨0, 324, 3, 5373908, 6485221, 126719739375, 125349814724, 0⟩, ⟨1, 301, 2, 6485222, 8400000, 347420533620, 346410422639, 0⟩]
private theorem pr41_3_1ok : Graded 41 3 1 :=
  ⟨2, pr41_3_1, pr41_3_1i, by decide +kernel⟩

private def pr42_3_1 : Nat → Ticket 42 3 1
  | 0 => entry 514 c378_136_64 c336_133_63
  | _ => entry 6235 c378_136_64 c336_133_63
private def pr42_3_1i : List AQInterval := [⟨0, 407, 4, 5504979, 6468775, 79637607244, 76500217090, 0⟩, ⟨1, 381, 3, 6468776, 8400000, 0, 0, 0⟩]
private theorem pr42_3_1ok : Graded 42 3 1 :=
  ⟨2, pr42_3_1, pr42_3_1i, by decide +kernel⟩

private def pr43_3_1 : Nat → Ticket 43 3 1
  | 0 => entry 4023 c394_136_64 c351_133_63
  | _ => entry 6034 c394_136_64 c351_133_63
private def pr43_3_1i : List AQInterval := [⟨0, 410, 4, 5636050, 6491645, 0, 0, 0⟩, ⟨1, 395, 3, 6491646, 8400000, 241570018407, 239145539998, 0⟩]
private theorem pr43_3_1ok : Graded 43 3 1 :=
  ⟨2, pr43_3_1, pr43_3_1i, by decide +kernel⟩

private def pr44_3_1 : Nat → Ticket 44 3 1
  | _ => entry 2712 c378_136_64 c334_133_63
private def pr44_3_1i : List AQInterval := [⟨0, 371, 3, 5767121, 6811023, 496225464791, 493751464362, 0⟩, ⟨0, 392, 3, 6811024, 8400000, 0, 0, 0⟩]
private theorem pr44_3_1ok : Graded 44 3 1 :=
  ⟨1, pr44_3_1, pr44_3_1i, by decide +kernel⟩

private def pr45_3_1 : Nat → Ticket 45 3 1
  | 0 => entry 395 c299_96_46 c254_93_45
  | _ => entry 4142 c299_96_46 c254_93_45
private def pr45_3_1i : List AQInterval := [⟨1, 323, 3, 5898192, 6643180, 92339622302, 91287345694, 0⟩, ⟨1, 289, 2, 6643181, 8400000, 147320721042, 146648243490, 0⟩]
private theorem pr45_3_1ok : Graded 45 3 1 :=
  ⟨2, pr45_3_1, pr45_3_1i, by decide +kernel⟩

private def pr46_3_1 : Nat → Ticket 46 3 1
  | 0 => entry 2712 c378_136_64 c332_133_63
  | _ => entry 4724 c378_136_64 c332_133_63
private def pr46_3_1i : List AQInterval := [⟨0, 376, 3, 6029263, 7227187, 336963670161, 334588059391, 0⟩, ⟨1, 357, 2, 7227188, 8400000, 770285726297, 768446839782, 0⟩]
private theorem pr46_3_1ok : Graded 46 3 1 :=
  ⟨2, pr46_3_1, pr46_3_1i, by decide +kernel⟩

private def pr47_3_1 : Nat → Ticket 47 3 1
  | 0 => entry 3039 c305_96_46 c258_93_45
  | _ => entry 4558 c305_96_46 c258_93_45
private def pr47_3_1i : List AQInterval := [⟨0, 323, 3, 6160334, 6821986, 0, 0, 0⟩, ⟨1, 295, 2, 6821987, 8400000, 174731092278, 174026312755, 0⟩]
private theorem pr47_3_1ok : Graded 47 3 1 :=
  ⟨2, pr47_3_1, pr47_3_1i, by decide +kernel⟩

private def pr48_3_1 : Nat → Ticket 48 3 1
  | 0 => entry 2438 c275_90_42 c227_87_41
  | 1 => entry 3077 c299_96_46 c251_93_45
  | _ => entry 2638 c275_90_42 c227_87_41
private def pr48_3_1i : List AQInterval := [⟨2, 267, 2, 6291405, 7470606, 89590778502, 89063739725, 0⟩, ⟨1, 304, 2, 7470607, 8400000, 163942219060, 163222557363, 0⟩]
private theorem pr48_3_1ok : Graded 48 3 1 :=
  ⟨3, pr48_3_1, pr48_3_1i, by decide +kernel⟩

private def pr49_3_1 : Nat → Ticket 49 3 1
  | 0 => entry 2650 c275_90_42 c226_87_41
  | _ => entry 3143 c299_96_46 c250_93_45
private def pr49_3_1i : List AQInterval := [⟨0, 269, 2, 6422476, 7701907, 75674078501, 75151771402, 0⟩, ⟨1, 307, 2, 7701908, 8400000, 128391423734, 127687583835, 0⟩]
private theorem pr49_3_1ok : Graded 49 3 1 :=
  ⟨2, pr49_3_1, pr49_3_1i, by decide +kernel⟩

private def pr50_3_1 : Nat → Ticket 50 3 1
  | 0 => entry 2405 c275_90_42 c225_87_41
  | _ => entry 3488 c299_96_46 c249_93_45
private def pr50_3_1i : List AQInterval := [⟨0, 271, 2, 6553547, 7850177, 61757378501, 61239803080, 0⟩, ⟨1, 307, 2, 7850178, 8400000, 0, 0, 0⟩]
private theorem pr50_3_1ok : Graded 50 3 1 :=
  ⟨2, pr50_3_1, pr50_3_1i, by decide +kernel⟩

private def pr51_3_1 : Nat → Ticket 51 3 1
  | _ => entry 2230 c311_112_54 c260_109_53
private def pr51_3_1i : List AQInterval := [⟨0, 300, 2, 6684618, 8400000, 201057889984, 200142577157, 0⟩]
private theorem pr51_3_1ok : Graded 51 3 1 :=
  ⟨1, pr51_3_1, pr51_3_1i, by decide +kernel⟩

private def pr52_3_1 : Nat → Ticket 52 3 1
  | _ => entry 971 c311_112_54 c259_109_53
private def pr52_3_1i : List AQInterval := [⟨0, 304, 2, 6815689, 8400000, 190931727342, 190009755649, 0⟩]
private theorem pr52_3_1ok : Graded 52 3 1 :=
  ⟨1, pr52_3_1, pr52_3_1i, by decide +kernel⟩

private def pr53_3_1 : Nat → Ticket 53 3 1
  | _ => entry 514 c378_136_64 c325_133_63
private def pr53_3_1i : List AQInterval := [⟨0, 400, 3, 6946760, 8400000, 62981828591, 60666157203, 0⟩]
private theorem pr53_3_1ok : Graded 53 3 1 :=
  ⟨1, pr53_3_1, pr53_3_1i, by decide +kernel⟩

private def pr54_3_1 : Nat → Ticket 54 3 1
  | _ => entry 2746 c299_96_46 c245_93_45
private def pr54_3_1i : List AQInterval := [⟨0, 295, 2, 7077831, 8400000, 122321411514, 121649820853, 0⟩]
private theorem pr54_3_1ok : Graded 54 3 1 :=
  ⟨1, pr54_3_1, pr54_3_1i, by decide +kernel⟩

private def pr55_3_1 : Nat → Ticket 55 3 1
  | _ => entry 1926 c299_96_46 c244_93_45
private def pr55_3_1i : List AQInterval := [⟨0, 297, 2, 7208902, 8400000, 106430711514, 105764523691, 0⟩]
private theorem pr55_3_1ok : Graded 55 3 1 :=
  ⟨1, pr55_3_1, pr55_3_1i, by decide +kernel⟩

private def pr56_3_1 : Nat → Ticket 56 3 1
  | _ => entry 766 c299_96_46 c243_93_45
private def pr56_3_1i : List AQInterval := [⟨0, 301, 2, 7339973, 8400000, 122436542546, 121749758101, 0⟩]
private theorem pr56_3_1ok : Graded 56 3 1 :=
  ⟨1, pr56_3_1, pr56_3_1i, by decide +kernel⟩

private def pr57_3_1 : Nat → Ticket 57 3 1
  | _ => entry 395 c299_96_46 c242_93_45
private def pr57_3_1i : List AQInterval := [⟨0, 304, 2, 7471044, 8400000, 133481528421, 132779702002, 0⟩]
private theorem pr57_3_1ok : Graded 57 3 1 :=
  ⟨1, pr57_3_1, pr57_3_1i, by decide +kernel⟩

private def pr58_3_1 : Nat → Ticket 58 3 1
  | _ => entry 395 c299_96_46 c241_93_45
private def pr58_3_1i : List AQInterval := [⟨0, 305, 2, 7602115, 8400000, 136245123734, 135538613577, 0⟩]
private theorem pr58_3_1ok : Graded 58 3 1 :=
  ⟨1, pr58_3_1, pr58_3_1i, by decide +kernel⟩

private def pr59_3_1 : Nat → Ticket 59 3 1
  | _ => entry 395 c299_96_46 c240_93_45
private def pr59_3_1i : List AQInterval := [⟨0, 307, 2, 7733186, 8400000, 120354423734, 119653316415, 0⟩]
private theorem pr59_3_1ok : Graded 59 3 1 :=
  ⟨1, pr59_3_1, pr59_3_1i, by decide +kernel⟩

private def pr60_3_1 : Nat → Ticket 60 3 1
  | _ => entry 395 c299_96_46 c239_93_45
private def pr60_3_1i : List AQInterval := [⟨0, 308, 2, 7864257, 8400000, 122854819060, 122149127079, 0⟩]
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
