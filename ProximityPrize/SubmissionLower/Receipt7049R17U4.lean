import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R28
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R35
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr13_17_4 : Nat → Ticket 13 17 4
  | 0 => entry 594 c450_144_69 c437_127_65
  | 1 => entry 4139 c450_144_69 c437_127_65
  | 2 => entry 7147 c445_144_69 c432_127_65
  | 3 => entry 12041 c425_144_69 c412_127_65
  | 4 => entry 20056 c400_144_69 c387_127_65
  | _ => entry 13541 c425_144_69 c412_127_65
private def pr13_17_4i : List AQInterval := [⟨0, 365, 3, 1654682, 2296995, 348406822541, 344950572261, 0⟩, ⟨1, 366, 3, 2296996, 3077022, 79346190086, 76195189766, 0⟩, ⟨2, 375, 3, 3077023, 4309616, 0, 0, 0⟩, ⟨5, 355, 2, 4309617, 8386851, 356010861816, 353981657496, 0⟩, ⟨4, 294, 0, 8386852, 8400000, 0, 0, 0⟩]
private theorem pr13_17_4ok : Graded 13 17 4 :=
  ⟨6, pr13_17_4, pr13_17_4i, by decide +kernel⟩

private def pr14_17_4 : Nat → Ticket 14 17 4
  | 0 => entry 594 c450_144_69 c436_127_65
  | 1 => entry 4139 c450_144_69 c436_127_65
  | 2 => entry 7211 c450_144_69 c436_127_65
  | _ => entry 11786 c413_144_69 c399_127_65
private def pr14_17_4i : List AQInterval := [⟨0, 366, 3, 1785753, 2459990, 259346600581, 255982984763, 0⟩, ⟨1, 369, 3, 2459991, 3269560, 40242190086, 37104485126, 0⟩, ⟨2, 382, 3, 3269561, 4485188, 0, 0, 0⟩, ⟨3, 351, 2, 4485189, 8400000, 302536676421, 300577272741, 0⟩]
private theorem pr14_17_4ok : Graded 14 17 4 :=
  ⟨4, pr14_17_4, pr14_17_4i, by decide +kernel⟩

private def pr15_17_4 : Nat → Ticket 15 17 4
  | 0 => entry 594 c450_144_69 c435_127_65
  | 1 => entry 5463 c450_144_69 c435_127_65
  | 2 => entry 7211 c450_144_69 c435_127_65
  | _ => entry 11511 c400_144_69 c385_127_65
private def pr15_17_4i : List AQInterval := [⟨0, 369, 3, 1916824, 2675415, 220242600580, 216892280122, 0⟩, ⟨1, 371, 3, 2675416, 3588677, 0, 0, 0⟩, ⟨2, 388, 3, 3588678, 4742828, 0, 0, 0⟩, ⟨3, 344, 2, 4742829, 8400000, 236175122982, 234315434502, 0⟩]
private theorem pr15_17_4ok : Graded 15 17 4 :=
  ⟨4, pr15_17_4, pr15_17_4i, by decide +kernel⟩

private def pr16_17_4 : Nat → Ticket 16 17 4
  | 0 => entry 594 c450_144_69 c434_127_65
  | 1 => entry 5415 c445_144_69 c429_127_65
  | 2 => entry 7211 c450_144_69 c434_127_65
  | _ => entry 11511 c400_144_69 c384_127_65
private def pr16_17_4i : List AQInterval := [⟨0, 371, 3, 2047895, 2813546, 178993066264, 175669302169, 0⟩, ⟨1, 370, 3, 2813547, 3689494, 0, 0, 0⟩, ⟨2, 390, 3, 3689495, 4802723, 0, 0, 0⟩, ⟨3, 344, 2, 4802724, 8400000, 236175122981, 234315434501, 0⟩]
private theorem pr16_17_4ok : Graded 16 17 4 :=
  ⟨4, pr16_17_4, pr16_17_4i, by decide +kernel⟩

private def pr17_17_4 : Nat → Ticket 17 17 4
  | 0 => entry 594 c450_144_69 c433_127_65
  | 1 => entry 5415 c445_144_69 c428_127_65
  | 2 => entry 7211 c450_144_69 c433_127_65
  | _ => entry 11511 c400_144_69 c383_127_65
private def pr17_17_4i : List AQInterval := [⟨0, 373, 3, 2178966, 2943094, 137774081971, 134476882229, 0⟩, ⟨1, 372, 3, 2943095, 3780956, 0, 0, 0⟩, ⟨2, 391, 3, 3780957, 4815388, 0, 0, 0⟩, ⟨3, 344, 2, 4815389, 8400000, 197181593829, 195351819909, 0⟩]
private theorem pr17_17_4ok : Graded 17 17 4 :=
  ⟨4, pr17_17_4, pr17_17_4i, by decide +kernel⟩

private def pr18_17_4 : Nat → Ticket 18 17 4
  | 0 => entry 594 c450_144_69 c432_127_65
  | 1 => entry 5415 c445_144_69 c427_127_65
  | 2 => entry 7211 c450_144_69 c432_127_65
  | _ => entry 11511 c400_144_69 c382_127_65
private def pr18_17_4i : List AQInterval := [⟨0, 375, 3, 2310037, 3067127, 96585647700, 93315019502, 0⟩, ⟨1, 374, 3, 3067128, 3867335, 0, 0, 0⟩, ⟨2, 392, 3, 3867336, 4825663, 0, 0, 0⟩, ⟨3, 344, 2, 4825664, 8400000, 197181593829, 195351819909, 0⟩]
private theorem pr18_17_4ok : Graded 18 17 4 :=
  ⟨4, pr18_17_4, pr18_17_4i, by decide +kernel⟩

private def pr19_17_4 : Nat → Ticket 19 17 4
  | 0 => entry 510 c398_112_54 c379_95_50
  | 1 => entry 4994 c431_112_54 c412_95_50
  | 2 => entry 10797 c398_112_54 c379_95_50
  | 3 => entry 15560 c311_112_54 c292_95_50
  | _ => entry 2010 c398_112_54 c379_95_50
private def pr19_17_4i : List AQInterval := [⟨4, 322, 2, 2441108, 3232653, 235945495771, 234623444803, 0⟩, ⟨1, 349, 2, 3232654, 4771423, 98385837235, 97063786267, 0⟩, ⟨2, 341, 2, 4771424, 7286008, 0, 0, 0⟩, ⟨3, 228, 0, 7286009, 8400000, 0, 0, 0⟩]
private theorem pr19_17_4ok : Graded 19 17 4 :=
  ⟨5, pr19_17_4, pr19_17_4i, by decide +kernel⟩

private def pr20_17_4 : Nat → Ticket 20 17 4
  | 0 => entry 510 c398_112_54 c378_95_50
  | 1 => entry 6197 c398_112_54 c378_95_50
  | _ => entry 8931 c311_112_54 c291_95_50
private def pr20_17_4i : List AQInterval := [⟨1, 325, 2, 2572179, 3515657, 220787989321, 219465938353, 0⟩, ⟨1, 327, 2, 3515658, 5259647, 11398418955, 10251138051, 0⟩, ⟨2, 254, 1, 5259648, 8400000, 349858052684, 349301795276, 0⟩]
private theorem pr20_17_4ok : Graded 20 17 4 :=
  ⟨3, pr20_17_4, pr20_17_4i, by decide +kernel⟩

private def pr21_17_4 : Nat → Ticket 21 17 4
  | 0 => entry 510 c398_112_54 c377_95_50
  | 1 => entry 6197 c398_112_54 c377_95_50
  | _ => entry 8931 c311_112_54 c290_95_50
private def pr21_17_4i : List AQInterval := [⟨1, 327, 2, 2703250, 3736781, 204206389321, 202889976097, 0⟩, ⟨1, 330, 2, 3736782, 5484858, 0, 0, 0⟩, ⟨2, 256, 1, 5484859, 8400000, 342528399565, 341972142157, 0⟩]
private theorem pr21_17_4ok : Graded 21 17 4 :=
  ⟨3, pr21_17_4, pr21_17_4i, by decide +kernel⟩

private def pr22_17_4 : Nat → Ticket 22 17 4
  | 0 => entry 510 c398_112_54 c376_95_50
  | 1 => entry 6197 c398_112_54 c376_95_50
  | _ => entry 8931 c311_112_54 c289_95_50
private def pr22_17_4i : List AQInterval := [⟨0, 329, 2, 2834321, 3880815, 148856865160, 147579916144, 0⟩, ⟨1, 332, 2, 3880816, 5614609, 0, 0, 0⟩, ⟨2, 257, 1, 5614610, 8400000, 331473999565, 330921500653, 0⟩]
private theorem pr22_17_4ok : Graded 22 17 4 :=
  ⟨3, pr22_17_4, pr22_17_4i, by decide +kernel⟩

private def pr23_17_4 : Nat → Ticket 23 17 4
  | 0 => entry 510 c398_112_54 c375_95_50
  | 1 => entry 6592 c431_112_54 c408_95_50
  | _ => entry 8931 c311_112_54 c288_95_50
private def pr23_17_4i : List AQInterval := [⟨0, 331, 2, 2965392, 4073463, 132275265160, 131003953888, 0⟩, ⟨1, 358, 2, 4073464, 5910819, 0, 0, 0⟩, ⟨2, 261, 1, 5910820, 8400000, 316878143355, 316325645242, 0⟩]
private theorem pr23_17_4ok : Graded 23 17 4 :=
  ⟨3, pr23_17_4, pr23_17_4i, by decide +kernel⟩

private def pr24_17_4 : Nat → Ticket 24 17 4
  | 0 => entry 510 c398_112_54 c374_95_50
  | 1 => entry 6592 c431_112_54 c407_95_50
  | _ => entry 8931 c311_112_54 c287_95_50
private def pr24_17_4i : List AQInterval := [⟨0, 332, 2, 3096463, 4186664, 114325971634, 113065935850, 0⟩, ⟨1, 359, 2, 4186665, 5954394, 0, 0, 0⟩, ⟨2, 260, 1, 5954395, 8400000, 313108746455, 312560006838, 0⟩]
private theorem pr24_17_4ok : Graded 24 17 4 :=
  ⟨3, pr24_17_4, pr24_17_4i, by decide +kernel⟩

private def pr25_17_4 : Nat → Ticket 25 17 4
  | 0 => entry 510 c398_112_54 c373_95_50
  | 1 => entry 6592 c431_112_54 c406_95_50
  | _ => entry 8931 c311_112_54 c286_95_50
private def pr25_17_4i : List AQInterval := [⟨0, 334, 2, 3227534, 4363730, 97744371634, 96489973594, 0⟩, ⟨1, 361, 2, 4363731, 6072936, 0, 0, 0⟩, ⟨2, 261, 1, 6072937, 8400000, 316859343355, 316306851634, 0⟩]
private theorem pr25_17_4ok : Graded 25 17 4 :=
  ⟨3, pr25_17_4, pr25_17_4i, by decide +kernel⟩

private def pr26_17_4 : Nat → Ticket 26 17 4
  | 0 => entry 510 c398_112_54 c372_95_50
  | 1 => entry 6592 c431_112_54 c405_95_50
  | _ => entry 8931 c311_112_54 c285_95_50
private def pr26_17_4i : List AQInterval := [⟨0, 335, 2, 3358605, 4463646, 79804478112, 78561355560, 0⟩, ⟨1, 362, 2, 4463647, 6111190, 0, 0, 0⟩, ⟨2, 260, 1, 6111191, 8400000, 298308449565, 297767226940, 0⟩]
private theorem pr26_17_4ok : Graded 26 17 4 :=
  ⟨3, pr26_17_4, pr26_17_4i, by decide +kernel⟩

private def pr27_17_4 : Nat → Ticket 27 17 4
  | 0 => entry 510 c398_112_54 c371_95_50
  | 1 => entry 6592 c431_112_54 c404_95_50
  | _ => entry 8931 c311_112_54 c284_95_50
private def pr27_17_4i : List AQInterval := [⟨0, 336, 2, 3489676, 4556938, 61873984594, 60642137530, 0⟩, ⟨1, 363, 2, 4556939, 6147847, 0, 0, 0⟩, ⟨2, 259, 1, 6147848, 8400000, 294583702684, 294046238555, 0⟩]
private theorem pr27_17_4ok : Graded 27 17 4 :=
  ⟨3, pr27_17_4, pr27_17_4i, by decide +kernel⟩

private def pr28_17_4 : Nat → Ticket 28 17 4
  | 0 => entry 510 c398_112_54 c370_95_50
  | 1 => entry 6592 c431_112_54 c403_95_50
  | _ => entry 8931 c311_112_54 c283_95_50
private def pr28_17_4i : List AQInterval := [⟨0, 338, 2, 3620747, 4720759, 45292384594, 44066175274, 0⟩, ⟨1, 365, 2, 4720760, 6252176, 0, 0, 0⟩, ⟨2, 260, 1, 6252177, 8400000, 298289649565, 297748433332, 0⟩]
private theorem pr28_17_4ok : Graded 28 17 4 :=
  ⟨3, pr28_17_4, pr28_17_4i, by decide +kernel⟩

private def pr29_17_4 : Nat → Ticket 29 17 4
  | 0 => entry 510 c398_112_54 c369_95_50
  | 1 => entry 6592 c431_112_54 c402_95_50
  | _ => entry 8931 c311_112_54 c282_95_50
private def pr29_17_4i : List AQInterval := [⟨0, 339, 2, 3751818, 4805284, 27368941079, 26154007247, 0⟩, ⟨1, 366, 2, 4805285, 6281832, 0, 0, 0⟩, ⟨2, 259, 1, 6281833, 8400000, 279825705812, 279295758675, 0⟩]
private theorem pr29_17_4ok : Graded 29 17 4 :=
  ⟨3, pr29_17_4, pr29_17_4i, by decide +kernel⟩

private def pr30_17_4 : Nat → Ticket 30 17 4
  | 0 => entry 510 c398_112_54 c368_95_50
  | 1 => entry 4994 c431_112_54 c401_95_50
  | 2 => entry 8701 c431_112_54 c401_95_50
  | _ => entry 11788 c311_112_54 c281_95_50
private def pr30_17_4i : List AQInterval := [⟨0, 341, 2, 3882889, 4955764, 10787341080, 9578044992, 0⟩, ⟨1, 370, 2, 4955765, 6199978, 0, 0, 0⟩, ⟨2, 385, 2, 6199979, 7617635, 0, 0, 0⟩, ⟨3, 229, 0, 7617636, 8400000, 771044400000, 770782244904, 0⟩]
private theorem pr30_17_4ok : Graded 30 17 4 :=
  ⟨4, pr30_17_4, pr30_17_4i, by decide +kernel⟩

private def pr31_17_4 : Nat → Ticket 31 17 4
  | 0 => entry 594 c450_144_69 c419_127_65
  | 1 => entry 4059 c412_123_60 c381_106_56
  | 2 => entry 6088 c412_123_60 c381_106_56
  | 3 => entry 10144 c450_144_69 c419_127_65
  | _ => entry 2867 c412_123_60 c381_106_56
private def pr31_17_4i : List AQInterval := [⟨0, 405, 3, 4013960, 4251256, 0, 0, 0⟩, ⟨4, 345, 2, 4251257, 4263515, 215460249630, 213908546886, 0⟩, ⟨1, 346, 2, 4263516, 5079598, 192615907406, 191078183966, 0⟩, ⟨2, 357, 2, 5079599, 6923762, 0, 0, 0⟩, ⟨3, 408, 2, 6923763, 8400000, 0, 0, 0⟩]
private theorem pr31_17_4ok : Graded 31 17 4 :=
  ⟨5, pr31_17_4, pr31_17_4i, by decide +kernel⟩

private def pr32_17_4 : Nat → Ticket 32 17 4
  | 0 => entry 594 c450_144_69 c418_127_65
  | 1 => entry 2706 c412_123_60 c380_106_56
  | 2 => entry 6088 c412_123_60 c380_106_56
  | 3 => entry 6763 c450_144_69 c418_127_65
  | 4 => entry 594 c450_144_67 c418_127_63
  | 5 => entry 1381 c412_123_60 c380_106_56
  | _ => entry 7493 c412_123_60 c380_106_56
private def pr32_17_4i : List AQInterval := [⟨0, 408, 3, 4145031, 4271432, 0, 0, 0⟩, ⟨4, 400, 3, 4271433, 4280265, 0, 0, 0⟩, ⟨5, 348, 2, 4280266, 4539950, 222378626350, 220805970630, 0⟩, ⟨6, 339, 2, 4539951, 4911212, 151958627584, 150490800664, 0⟩, ⟨2, 353, 2, 4911213, 6551530, 8054027585, 6635128229, 0⟩, ⟨3, 405, 2, 6551531, 8400000, 310547380584, 308229030149, 0⟩]
private theorem pr32_17_4ok : Graded 32 17 4 :=
  ⟨7, pr32_17_4, pr32_17_4i, by decide +kernel⟩

private def pr33_17_4 : Nat → Ticket 33 17 4
  | 0 => entry 514 c391_123_60 c358_106_56
  | 1 => entry 6088 c412_123_60 c379_106_56
  | 2 => entry 6763 c450_144_69 c417_127_65
  | _ => entry 2014 c391_123_60 c358_106_56
private def pr33_17_4i : List AQInterval := [⟨3, 337, 2, 4276102, 5001839, 174243678684, 172769152948, 0⟩, ⟨1, 354, 2, 5001840, 6600274, 10263019777, 8837130769, 0⟩, ⟨2, 405, 2, 6600275, 8400000, 310498030584, 308179696928, 0⟩]
private theorem pr33_17_4ok : Graded 33 17 4 :=
  ⟨4, pr33_17_4, pr33_17_4i, by decide +kernel⟩

private def pr34_17_4 : Nat → Ticket 34 17 4
  | 0 => entry 514 c391_123_60 c357_106_56
  | 1 => entry 6088 c412_123_60 c378_106_56
  | _ => entry 6763 c450_144_69 c416_127_65
private def pr34_17_4i : List AQInterval := [⟨1, 349, 2, 4407173, 5265198, 199480234102, 197921557686, 0⟩, ⟨1, 358, 2, 5265199, 6896422, 0, 0, 0⟩, ⟨2, 408, 2, 6896423, 8400000, 0, 0, 0⟩]
private theorem pr34_17_4ok : Graded 34 17 4 :=
  ⟨3, pr34_17_4, pr34_17_4i, by decide +kernel⟩

private def pr35_17_4 : Nat → Ticket 35 17 4
  | 0 => entry 523 c400_123_60 c365_106_56
  | 1 => entry 5270 c450_123_60 c415_106_56
  | 2 => entry 10425 c370_123_60 c335_106_56
  | _ => entry 1023 c400_123_60 c365_106_56
private def pr35_17_4i : List AQInterval := [⟨3, 349, 2, 4538244, 5466529, 125457631436, 123961941788, 0⟩, ⟨1, 388, 2, 5466530, 7002058, 35417185536, 8840770845, 0⟩, ⟨2, 346, 2, 7002059, 8400000, 0, 0, 0⟩]
private theorem pr35_17_4ok : Graded 35 17 4 :=
  ⟨4, pr35_17_4, pr35_17_4i, by decide +kernel⟩

private def pr36_17_4 : Nat → Ticket 36 17 4
  | 0 => entry 523 c400_123_60 c364_106_56
  | 1 => entry 5270 c450_123_60 c414_106_56
  | _ => entry 10425 c370_123_60 c334_106_56
private def pr36_17_4i : List AQInterval := [⟨0, 352, 2, 4669315, 5658664, 107285073747, 105789420054, 0⟩, ⟨1, 391, 2, 5658665, 7212018, 17068377728, 15446778464, 0⟩, ⟨2, 349, 2, 7212019, 8400000, 0, 0, 0⟩]
private theorem pr36_17_4ok : Graded 36 17 4 :=
  ⟨3, pr36_17_4, pr36_17_4i, by decide +kernel⟩

private def pr37_17_4 : Nat → Ticket 37 17 4
  | 0 => entry 523 c400_123_60 c363_106_56
  | 1 => entry 5270 c450_123_60 c413_106_56
  | _ => entry 10631 c380_123_60 c343_106_56
private def pr37_17_4i : List AQInterval := [⟨0, 353, 2, 4800386, 5783525, 84342031435, 82860321091, 0⟩, ⟨1, 392, 2, 5783526, 7255564, 0, 0, 0⟩, ⟨2, 356, 2, 7255565, 8400000, 0, 0, 0⟩]
private theorem pr37_17_4ok : Graded 37 17 4 :=
  ⟨3, pr37_17_4, pr37_17_4i, by decide +kernel⟩

private def pr38_17_4 : Nat → Ticket 38 17 4
  | 0 => entry 523 c400_123_60 c362_106_56
  | 1 => entry 5270 c450_123_60 c412_106_56
  | _ => entry 10631 c380_123_60 c342_106_56
private def pr38_17_4i : List AQInterval := [⟨0, 355, 2, 4931457, 5955307, 63784231435, 62309510743, 0⟩, ⟨1, 394, 2, 5955308, 7372316, 0, 0, 0⟩, ⟨2, 357, 2, 7372317, 8400000, 0, 0, 0⟩]
private theorem pr38_17_4ok : Graded 38 17 4 :=
  ⟨3, pr38_17_4, pr38_17_4i, by decide +kernel⟩

private def pr39_17_4 : Nat → Ticket 39 17 4
  | 0 => entry 532 c404_128_63 c365_111_59
  | 1 => entry 5311 c450_128_63 c411_111_59
  | 2 => entry 10231 c356_128_63 c317_111_59
  | _ => entry 1032 c404_128_63 c365_111_59
private def pr39_17_4i : List AQInterval := [⟨3, 358, 2, 5062528, 5942156, 153594012124, 151953476560, 0⟩, ⟨1, 393, 2, 5942157, 7472560, 22022049984, 20296698972, 0⟩, ⟨2, 341, 2, 7472561, 8400000, 0, 0, 0⟩]
private theorem pr39_17_4ok : Graded 39 17 4 :=
  ⟨4, pr39_17_4, pr39_17_4i, by decide +kernel⟩

private def pr40_17_4 : Nat → Ticket 40 17 4
  | 0 => entry 532 c404_128_63 c364_111_59
  | 1 => entry 5311 c450_128_63 c410_111_59
  | 2 => entry 10457 c367_128_63 c327_111_59
  | _ => entry 2032 c404_128_63 c364_111_59
private def pr40_17_4i : List AQInterval := [⟨3, 360, 2, 5193599, 6156696, 131090412125, 129457527785, 0⟩, ⟨1, 396, 2, 6156697, 7686656, 2169241537, 0, 0⟩, ⟨2, 351, 2, 7686657, 8400000, 0, 0, 0⟩]
private theorem pr40_17_4ok : Graded 40 17 4 :=
  ⟨4, pr40_17_4, pr40_17_4i, by decide +kernel⟩

private def pr41_17_4 : Nat → Ticket 41 17 4
  | 0 => entry 544 c416_128_63 c375_111_59
  | 1 => entry 5311 c450_128_63 c409_111_59
  | 2 => entry 10457 c367_128_63 c326_111_59
  | _ => entry 2044 c416_128_63 c375_111_59
private def pr41_17_4i : List AQInterval := [⟨3, 370, 2, 5324670, 6302813, 157053127276, 155343622032, 0⟩, ⟨1, 398, 2, 6302814, 7807821, 0, 0, 0⟩, ⟨2, 353, 2, 7807822, 8400000, 0, 0, 0⟩]
private theorem pr41_17_4ok : Graded 41 17 4 :=
  ⟨4, pr41_17_4, pr41_17_4i, by decide +kernel⟩

private def pr42_17_4 : Nat → Ticket 42 17 4
  | 0 => entry 535 c412_123_60 c370_106_56
  | _ => entry 6763 c450_144_69 c408_127_65
private def pr42_17_4i : List AQInterval := [⟨0, 369, 2, 5455741, 6411482, 19127118607, 0, 0⟩, ⟨1, 399, 2, 6411483, 8400000, 204684685272, 202485973102, 0⟩]
private theorem pr42_17_4ok : Graded 42 17 4 :=
  ⟨2, pr42_17_4, pr42_17_4i, by decide +kernel⟩

private def pr43_17_4 : Nat → Ticket 43 17 4
  | 0 => entry 544 c416_128_63 c373_111_59
  | 1 => entry 5311 c450_128_63 c407_111_59
  | _ => entry 10694 c378_128_63 c335_111_59
private def pr43_17_4i : List AQInterval := [⟨0, 375, 2, 5586812, 6608354, 87041935563, 85362855440, 0⟩, ⟨1, 402, 2, 6608355, 8028978, 0, 0, 0⟩, ⟨2, 362, 2, 8028979, 8400000, 0, 0, 0⟩]
private theorem pr43_17_4ok : Graded 43 17 4 :=
  ⟨3, pr43_17_4, pr43_17_4i, by decide +kernel⟩

private def pr44_17_4 : Nat → Ticket 44 17 4
  | 0 => entry 558 c435_123_60 c391_106_56
  | 1 => entry 6763 c450_144_69 c406_127_65
  | _ => entry 1058 c435_123_60 c391_106_56
private def pr44_17_4i : List AQInterval := [⟨2, 388, 2, 5717883, 6617366, 35572285602, 33950686338, 0⟩, ⟨1, 400, 2, 6617367, 8400000, 170807095816, 168628326686, 0⟩]
private theorem pr44_17_4ok : Graded 44 17 4 :=
  ⟨3, pr44_17_4, pr44_17_4i, by decide +kernel⟩

private def pr45_17_4 : Nat → Ticket 45 17 4
  | 0 => entry 560 c437_123_60 c392_106_56
  | 1 => entry 5270 c450_123_60 c405_106_56
  | _ => entry 8977 c437_123_60 c392_106_56
private def pr45_17_4i : List AQInterval := [⟨1, 391, 2, 5848954, 6713906, 42044162113, 40401593893, 0⟩, ⟨1, 402, 2, 6713907, 7629691, 0, 0, 0⟩, ⟨2, 401, 2, 7629692, 8400000, 0, 0, 0⟩]
private theorem pr45_17_4ok : Graded 45 17 4 :=
  ⟨3, pr45_17_4, pr45_17_4i, by decide +kernel⟩

private def pr46_17_4 : Nat → Ticket 46 17 4
  | 0 => entry 544 c416_128_63 c370_111_59
  | 1 => entry 5311 c450_128_63 c404_111_59
  | _ => entry 8388 c396_128_63 c350_111_59
private def pr46_17_4i : List AQInterval := [⟨0, 378, 2, 5980025, 6944211, 11191010507, 9557649963, 0⟩, ⟨1, 405, 2, 6944212, 8121937, 0, 0, 0⟩, ⟨2, 375, 2, 8121938, 8400000, 0, 0, 0⟩]
private theorem pr46_17_4ok : Graded 46 17 4 :=
  ⟨3, pr46_17_4, pr46_17_4i, by decide +kernel⟩

private def pr47_17_4 : Nat → Ticket 47 17 4
  | 0 => entry 562 c434_128_63 c387_111_59
  | 1 => entry 5311 c450_128_63 c403_111_59
  | _ => entry 8528 c404_128_63 c357_111_59
private def pr47_17_4i : List AQInterval := [⟨0, 394, 2, 6111096, 7083864, 53253525135, 51497701062, 0⟩, ⟨1, 407, 2, 7083865, 8210208, 0, 0, 0⟩, ⟨2, 383, 2, 8210209, 8400000, 0, 0, 0⟩]
private theorem pr47_17_4ok : Graded 47 17 4 :=
  ⟨3, pr47_17_4, pr47_17_4i, by decide +kernel⟩

private def pr48_17_4 : Nat → Ticket 48 17 4
  | 0 => entry 562 c434_128_63 c386_111_59
  | 1 => entry 5311 c450_128_63 c402_111_59
  | _ => entry 6607 c416_128_63 c368_111_59
private def pr48_17_4i : List AQInterval := [⟨0, 395, 2, 6242167, 7166411, 28005133499, 26264575919, 0⟩, ⟨1, 407, 2, 7166412, 8168286, 0, 0, 0⟩, ⟨2, 392, 2, 8168287, 8400000, 0, 0, 0⟩]
private theorem pr48_17_4ok : Graded 48 17 4 :=
  ⟨3, pr48_17_4, pr48_17_4i, by decide +kernel⟩

private def pr49_17_4 : Nat → Ticket 49 17 4
  | 0 => entry 557 c413_144_69 c364_127_65
  | 1 => entry 5125 c413_144_69 c364_127_65
  | _ => entry 573 c435_138_66 c386_121_62
private def pr49_17_4i : List AQInterval := [⟨2, 393, 2, 6373238, 7123172, 144823360652, 142825080029, 0⟩, ⟨1, 378, 2, 7123173, 8400000, 0, 0, 0⟩]
private theorem pr49_17_4ok : Graded 49 17 4 :=
  ⟨3, pr49_17_4, pr49_17_4i, by decide +kernel⟩

private def pr50_17_4 : Nat → Ticket 50 17 4
  | 0 => entry 557 c413_144_69 c363_127_65
  | _ => entry 3793 c400_144_69 c350_127_65
private def pr50_17_4i : List AQInterval := [⟨1, 372, 2, 6504309, 7415697, 158528589180, 156548443460, 0⟩, ⟨1, 375, 2, 7415698, 8400000, 0, 0, 0⟩]
private theorem pr50_17_4ok : Graded 50 17 4 :=
  ⟨2, pr50_17_4, pr50_17_4i, by decide +kernel⟩

private def pr51_17_4 : Nat → Ticket 51 17 4
  | 0 => entry 569 c425_144_69 c374_127_65
  | 1 => entry 2874 c400_144_69 c349_127_65
  | _ => entry 2069 c425_144_69 c374_127_65
private def pr51_17_4i : List AQInterval := [⟨2, 391, 2, 6635380, 7655087, 205316903914, 203172822570, 0⟩, ⟨1, 379, 2, 7655088, 8400000, 0, 0, 0⟩]
private theorem pr51_17_4ok : Graded 51 17 4 :=
  ⟨3, pr51_17_4, pr51_17_4i, by decide +kernel⟩

private def pr52_17_4 : Nat → Ticket 52 17 4
  | 0 => entry 583 c439_144_69 c387_127_65
  | _ => entry 3006 c450_144_69 c398_127_65
private def pr52_17_4i : List AQInterval := [⟨1, 407, 2, 6766451, 7793424, 238064001397, 235786924106, 0⟩, ⟨1, 418, 2, 7793425, 8400000, 0, 0, 0⟩]
private theorem pr52_17_4ok : Graded 52 17 4 :=
  ⟨2, pr52_17_4, pr52_17_4i, by decide +kernel⟩

private def pr53_17_4 : Nat → Ticket 53 17 4
  | 0 => entry 583 c439_144_69 c386_127_65
  | _ => entry 3006 c450_144_69 c397_127_65
private def pr53_17_4i : List AQInterval := [⟨1, 408, 2, 6897522, 8015677, 166967132741, 164739272252, 0⟩, ⟨1, 420, 2, 8015678, 8400000, 0, 0, 0⟩]
private theorem pr53_17_4ok : Graded 53 17 4 :=
  ⟨2, pr53_17_4, pr53_17_4i, by decide +kernel⟩

private def pr54_17_4 : Nat → Ticket 54 17 4
  | 0 => entry 583 c439_144_69 c385_127_65
  | _ => entry 3006 c450_144_69 c396_127_65
private def pr54_17_4i : List AQInterval := [⟨0, 408, 2, 7028593, 8170416, 128751456226, 126555353589, 0⟩, ⟨1, 422, 2, 8170417, 8400000, 0, 0, 0⟩]
private theorem pr54_17_4ok : Graded 54 17 4 :=
  ⟨2, pr54_17_4, pr54_17_4i, by decide +kernel⟩

private def pr55_17_4 : Nat → Ticket 55 17 4
  | 0 => entry 583 c439_144_69 c384_127_65
  | _ => entry 3006 c450_144_69 c395_127_65
private def pr55_17_4i : List AQInterval := [⟨0, 410, 2, 7159664, 8355863, 99423456225, 97237325109, 0⟩, ⟨1, 424, 2, 8355864, 8400000, 0, 0, 0⟩]
private theorem pr55_17_4ok : Graded 55 17 4 :=
  ⟨2, pr55_17_4, pr55_17_4i, by decide +kernel⟩

private def pr56_17_4 : Nat → Ticket 56 17 4
  | _ => entry 594 c450_144_69 c394_127_65
private def pr56_17_4i : List AQInterval := [⟨0, 418, 2, 7290735, 8400000, 96276740982, 94039549771, 0⟩]
private theorem pr56_17_4ok : Graded 56 17 4 :=
  ⟨1, pr56_17_4, pr56_17_4i, by decide +kernel⟩

private def pr57_17_4 : Nat → Ticket 57 17 4
  | _ => entry 594 c450_144_69 c393_127_65
private def pr57_17_4i : List AQInterval := [⟨0, 417, 2, 7421806, 8400000, 53990872276, 51793062976, 0⟩]
private theorem pr57_17_4ok : Graded 57 17 4 :=
  ⟨1, pr57_17_4, pr57_17_4i, by decide +kernel⟩

private def pr58_17_4 : Nat → Ticket 58 17 4
  | _ => entry 594 c450_144_69 c392_127_65
private def pr58_17_4i : List AQInterval := [⟨0, 416, 2, 7552877, 8400000, 0, 0, 0⟩]
private theorem pr58_17_4ok : Graded 58 17 4 :=
  ⟨1, pr58_17_4, pr58_17_4i, by decide +kernel⟩

private def pr59_17_4 : Nat → Ticket 59 17 4
  | _ => entry 594 c450_144_69 c391_127_65
private def pr59_17_4i : List AQInterval := [⟨0, 416, 2, 7683948, 8400000, 0, 0, 0⟩]
private theorem pr59_17_4ok : Graded 59 17 4 :=
  ⟨1, pr59_17_4, pr59_17_4i, by decide +kernel⟩

private def pr60_17_4 : Nat → Ticket 60 17 4
  | _ => entry 594 c450_144_69 c390_127_65
private def pr60_17_4i : List AQInterval := [⟨0, 418, 2, 7815019, 8400000, 0, 0, 0⟩]
private theorem pr60_17_4ok : Graded 60 17 4 :=
  ⟨1, pr60_17_4, pr60_17_4i, by decide +kernel⟩

theorem group_17_4 (d : Nat) (h1 : 13 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 17 4) : Graded d 17 4 := by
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
  | 10 => omega
  | 11 => omega
  | 12 => omega
  | 13 => exact pr13_17_4ok
  | 14 => exact pr14_17_4ok
  | 15 => exact pr15_17_4ok
  | 16 => exact pr16_17_4ok
  | 17 => exact pr17_17_4ok
  | 18 => exact pr18_17_4ok
  | 19 => exact pr19_17_4ok
  | 20 => exact pr20_17_4ok
  | 21 => exact pr21_17_4ok
  | 22 => exact pr22_17_4ok
  | 23 => exact pr23_17_4ok
  | 24 => exact pr24_17_4ok
  | 25 => exact pr25_17_4ok
  | 26 => exact pr26_17_4ok
  | 27 => exact pr27_17_4ok
  | 28 => exact pr28_17_4ok
  | 29 => exact pr29_17_4ok
  | 30 => exact pr30_17_4ok
  | 31 => exact pr31_17_4ok
  | 32 => exact pr32_17_4ok
  | 33 => exact pr33_17_4ok
  | 34 => exact pr34_17_4ok
  | 35 => exact pr35_17_4ok
  | 36 => exact pr36_17_4ok
  | 37 => exact pr37_17_4ok
  | 38 => exact pr38_17_4ok
  | 39 => exact pr39_17_4ok
  | 40 => exact pr40_17_4ok
  | 41 => exact pr41_17_4ok
  | 42 => exact pr42_17_4ok
  | 43 => exact pr43_17_4ok
  | 44 => exact pr44_17_4ok
  | 45 => exact pr45_17_4ok
  | 46 => exact pr46_17_4ok
  | 47 => exact pr47_17_4ok
  | 48 => exact pr48_17_4ok
  | 49 => exact pr49_17_4ok
  | 50 => exact pr50_17_4ok
  | 51 => exact pr51_17_4ok
  | 52 => exact pr52_17_4ok
  | 53 => exact pr53_17_4ok
  | 54 => exact pr54_17_4ok
  | 55 => exact pr55_17_4ok
  | 56 => exact pr56_17_4ok
  | 57 => exact pr57_17_4ok
  | 58 => exact pr58_17_4ok
  | 59 => exact pr59_17_4ok
  | 60 => exact pr60_17_4ok
  | _ + 61 => omega

end
end Koala7049
