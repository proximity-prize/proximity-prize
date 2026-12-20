import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R35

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
  | _ => entry 20056 c400_144_69 c387_127_65
private def pr13_17_4i : List AQInterval := [⟨0, 363, 3, 1654780, 2296995, 296367615904, 288098036270, 0⟩, ⟨1, 365, 3, 2296996, 3077022, 33374566248, 29409254310, 0⟩, ⟨2, 374, 3, 3077023, 4309616, 0, 0, 0⟩, ⟨3, 355, 2, 4309617, 8386851, 262728321733, 259746300162, 0⟩, ⟨4, 294, 0, 8386852, 8400000, 0, 0, 0⟩]
private theorem pr13_17_4ok : Graded 13 17 4 :=
  ⟨5, pr13_17_4, pr13_17_4i, by decide +kernel⟩

private def pr14_17_4 : Nat → Ticket 14 17 4
  | 0 => entry 594 c450_144_69 c436_127_65
  | 1 => entry 4139 c450_144_69 c436_127_65
  | 2 => entry 7211 c450_144_69 c436_127_65
  | _ => entry 11786 c413_144_69 c399_127_65
private def pr14_17_4i : List AQInterval := [⟨0, 365, 3, 1785851, 2459990, 234660085036, 227193530785, 0⟩, ⟨1, 368, 3, 2459991, 3269560, 0, 0, 0⟩, ⟨2, 381, 3, 3269561, 4485188, 0, 0, 0⟩, ⟨3, 348, 2, 4485189, 8400000, 178829521590, 176008865983, 0⟩]
private theorem pr14_17_4ok : Graded 14 17 4 :=
  ⟨4, pr14_17_4, pr14_17_4i, by decide +kernel⟩

private def pr15_17_4 : Nat → Ticket 15 17 4
  | 0 => entry 594 c450_144_69 c435_127_65
  | 1 => entry 5463 c450_144_69 c435_127_65
  | 2 => entry 7211 c450_144_69 c435_127_65
  | _ => entry 11511 c400_144_69 c385_127_65
private def pr15_17_4i : List AQInterval := [⟨0, 368, 3, 1916922, 2675415, 179137407202, 172331866445, 0⟩, ⟨1, 370, 3, 2675416, 3588677, 0, 0, 0⟩, ⟨2, 387, 3, 3588678, 4742828, 0, 0, 0⟩, ⟨3, 343, 2, 4742829, 8400000, 96010283084, 93325612191, 0⟩]
private theorem pr15_17_4ok : Graded 15 17 4 :=
  ⟨4, pr15_17_4, pr15_17_4i, by decide +kernel⟩

private def pr16_17_4 : Nat → Ticket 16 17 4
  | 0 => entry 594 c450_144_69 c434_127_65
  | 1 => entry 5415 c445_144_69 c429_127_65
  | 2 => entry 7211 c450_144_69 c434_127_65
  | _ => entry 11511 c400_144_69 c384_127_65
private def pr16_17_4i : List AQInterval := [⟨0, 370, 3, 2047993, 2813546, 131626738108, 124384946040, 0⟩, ⟨1, 369, 3, 2813547, 3689494, 0, 0, 0⟩, ⟨2, 389, 3, 3689495, 4802723, 0, 0, 0⟩, ⟨3, 343, 2, 4802724, 8400000, 95386985934, 92723770971, 0⟩]
private theorem pr16_17_4ok : Graded 16 17 4 :=
  ⟨4, pr16_17_4, pr16_17_4i, by decide +kernel⟩

private def pr17_17_4 : Nat → Ticket 17 17 4
  | 0 => entry 594 c450_144_69 c433_127_65
  | 1 => entry 5415 c445_144_69 c428_127_65
  | 2 => entry 7211 c450_144_69 c433_127_65
  | _ => entry 11511 c400_144_69 c383_127_65
private def pr17_17_4i : List AQInterval := [⟨0, 372, 3, 2179064, 2943094, 90535222962, 81736632003, 0⟩, ⟨1, 371, 3, 2943095, 3780956, 0, 0, 0⟩, ⟨2, 390, 3, 3780957, 4815388, 0, 0, 0⟩, ⟨3, 343, 2, 4815389, 8400000, 128762619059, 126101797481, 0⟩]
private theorem pr17_17_4ok : Graded 17 17 4 :=
  ⟨4, pr17_17_4, pr17_17_4i, by decide +kernel⟩

private def pr18_17_4 : Nat → Ticket 18 17 4
  | 0 => entry 594 c450_144_69 c432_127_65
  | 1 => entry 5415 c445_144_69 c427_127_65
  | 2 => entry 7211 c450_144_69 c432_127_65
  | _ => entry 11511 c400_144_69 c382_127_65
private def pr18_17_4i : List AQInterval := [⟨0, 374, 3, 2310135, 3067127, 49475158893, 42783405418, 0⟩, ⟨1, 373, 3, 3067128, 3867335, 0, 0, 0⟩, ⟨2, 391, 3, 3867336, 4825663, 0, 0, 0⟩, ⟨3, 342, 2, 4825664, 8400000, 126885109678, 124132485741, 0⟩]
private theorem pr18_17_4ok : Graded 18 17 4 :=
  ⟨4, pr18_17_4, pr18_17_4i, by decide +kernel⟩

private def pr19_17_4 : Nat → Ticket 19 17 4
  | 0 => entry 510 c398_112_54 c379_95_50
  | 1 => entry 4994 c431_112_54 c412_95_50
  | 2 => entry 10797 c398_112_54 c379_95_50
  | _ => entry 15560 c311_112_54 c292_95_50
private def pr19_17_4i : List AQInterval := [⟨0, 323, 2, 2441206, 3232653, 214348617633, 208112837267, 0⟩, ⟨1, 348, 2, 3232654, 4771423, 70504277516, 68266221550, 0⟩, ⟨2, 340, 2, 4771424, 7286008, 0, 0, 0⟩, ⟨3, 228, 0, 7286009, 8400000, 0, 0, 0⟩]
private theorem pr19_17_4ok : Graded 19 17 4 :=
  ⟨4, pr19_17_4, pr19_17_4i, by decide +kernel⟩

private def pr20_17_4 : Nat → Ticket 20 17 4
  | 0 => entry 510 c398_112_54 c378_95_50
  | 1 => entry 6197 c398_112_54 c378_95_50
  | _ => entry 8931 c311_112_54 c291_95_50
private def pr20_17_4i : List AQInterval := [⟨0, 325, 2, 2572277, 3515657, 180158189057, 176458674901, 0⟩, ⟨1, 326, 2, 3515658, 5259647, 0, 0, 0⟩, ⟨2, 254, 1, 5259648, 8400000, 334563361125, 333120234932, 0⟩]
private theorem pr20_17_4ok : Graded 20 17 4 :=
  ⟨3, pr20_17_4, pr20_17_4i, by decide +kernel⟩

private def pr21_17_4 : Nat → Ticket 21 17 4
  | 0 => entry 510 c398_112_54 c377_95_50
  | 1 => entry 6197 c398_112_54 c377_95_50
  | _ => entry 8931 c311_112_54 c290_95_50
private def pr21_17_4i : List AQInterval := [⟨0, 327, 2, 2703348, 3736781, 156523457803, 153185867424, 0⟩, ⟨1, 329, 2, 3736782, 5484858, 0, 0, 0⟩, ⟨2, 256, 1, 5484859, 8400000, 285839285757, 284885825081, 0⟩]
private theorem pr21_17_4ok : Graded 21 17 4 :=
  ⟨3, pr21_17_4, pr21_17_4i, by decide +kernel⟩

private def pr22_17_4 : Nat → Ticket 22 17 4
  | 0 => entry 510 c398_112_54 c376_95_50
  | 1 => entry 6197 c398_112_54 c376_95_50
  | _ => entry 8931 c311_112_54 c289_95_50
private def pr22_17_4i : List AQInterval := [⟨0, 328, 2, 2834419, 3880815, 130322815649, 127293977298, 0⟩, ⟨1, 331, 2, 3880816, 5614609, 0, 0, 0⟩, ⟨2, 257, 1, 5614610, 8400000, 284738300259, 283799831053, 0⟩]
private theorem pr22_17_4ok : Graded 22 17 4 :=
  ⟨3, pr22_17_4, pr22_17_4i, by decide +kernel⟩

private def pr23_17_4 : Nat → Ticket 23 17 4
  | 0 => entry 510 c398_112_54 c375_95_50
  | 1 => entry 6592 c431_112_54 c408_95_50
  | _ => entry 8931 c311_112_54 c288_95_50
private def pr23_17_4i : List AQInterval := [⟨0, 330, 2, 2965490, 4073463, 111658670272, 109220975986, 0⟩, ⟨1, 357, 2, 4073464, 5910819, 0, 0, 0⟩, ⟨2, 261, 1, 5910820, 8400000, 272100672152, 271215165659, 0⟩]
private theorem pr23_17_4ok : Graded 23 17 4 :=
  ⟨3, pr23_17_4, pr23_17_4i, by decide +kernel⟩

private def pr24_17_4 : Nat → Ticket 24 17 4
  | 0 => entry 510 c398_112_54 c374_95_50
  | 1 => entry 6592 c431_112_54 c407_95_50
  | _ => entry 8931 c311_112_54 c287_95_50
private def pr24_17_4i : List AQInterval := [⟨0, 331, 2, 3096561, 4186664, 90671380076, 88403178002, 0⟩, ⟨1, 358, 2, 4186665, 5954394, 0, 0, 0⟩, ⟨2, 260, 1, 5954395, 8400000, 259775693659, 258841145675, 0⟩]
private theorem pr24_17_4ok : Graded 24 17 4 :=
  ⟨3, pr24_17_4, pr24_17_4i, by decide +kernel⟩

private def pr25_17_4 : Nat → Ticket 25 17 4
  | 0 => entry 510 c398_112_54 c373_95_50
  | 1 => entry 6592 c431_112_54 c406_95_50
  | _ => entry 8931 c311_112_54 c286_95_50
private def pr25_17_4i : List AQInterval := [⟨0, 333, 2, 3227632, 4363730, 74788357923, 72646429156, 0⟩, ⟨1, 360, 2, 4363731, 6072936, 0, 0, 0⟩, ⟨2, 261, 1, 6072937, 8400000, 265818787243, 264768113659, 0⟩]
private theorem pr25_17_4ok : Graded 25 17 4 :=
  ⟨3, pr25_17_4, pr25_17_4i, by decide +kernel⟩

private def pr26_17_4 : Nat → Ticket 26 17 4
  | 0 => entry 510 c398_112_54 c372_95_50
  | 1 => entry 6592 c431_112_54 c405_95_50
  | _ => entry 8931 c311_112_54 c285_95_50
private def pr26_17_4i : List AQInterval := [⟨0, 334, 2, 3358703, 4463646, 56092301111, 53989869904, 0⟩, ⟨1, 361, 2, 4463647, 6111190, 0, 0, 0⟩, ⟨2, 260, 1, 6111191, 8400000, 254019137423, 253050953962, 0⟩]
private theorem pr26_17_4ok : Graded 26 17 4 :=
  ⟨3, pr26_17_4, pr26_17_4i, by decide +kernel⟩

private def pr27_17_4 : Nat → Ticket 27 17 4
  | 0 => entry 510 c398_112_54 c371_95_50
  | 1 => entry 6592 c431_112_54 c404_95_50
  | _ => entry 8931 c311_112_54 c284_95_50
private def pr27_17_4i : List AQInterval := [⟨0, 335, 2, 3489774, 4556938, 38429823389, 36450793331, 0⟩, ⟨1, 362, 2, 4556939, 6147847, 0, 0, 0⟩, ⟨2, 259, 1, 6147848, 8400000, 245311108998, 244291816180, 0⟩]
private theorem pr27_17_4ok : Graded 27 17 4 :=
  ⟨3, pr27_17_4, pr27_17_4i, by decide +kernel⟩

private def pr28_17_4 : Nat → Ticket 28 17 4
  | 0 => entry 510 c398_112_54 c370_95_50
  | 1 => entry 6592 c431_112_54 c403_95_50
  | _ => entry 8931 c311_112_54 c283_95_50
private def pr28_17_4i : List AQInterval := [⟨0, 337, 2, 3620845, 4720759, 24931173205, 23019896371, 0⟩, ⟨1, 364, 2, 4720760, 6252176, 0, 0, 0⟩, ⟨2, 260, 1, 6252177, 8400000, 258815450026, 257357485202, 0⟩]
private theorem pr28_17_4ok : Graded 28 17 4 :=
  ⟨3, pr28_17_4, pr28_17_4i, by decide +kernel⟩

private def pr29_17_4 : Nat → Ticket 29 17 4
  | 0 => entry 510 c398_112_54 c369_95_50
  | 1 => entry 6592 c431_112_54 c402_95_50
  | _ => entry 8931 c311_112_54 c282_95_50
private def pr29_17_4i : List AQInterval := [⟨0, 338, 2, 3751916, 4805284, 8912077856, 7030592786, 0⟩, ⟨1, 365, 2, 4805285, 6281832, 0, 0, 0⟩, ⟨2, 259, 1, 6281833, 8400000, 252259302799, 250662763983, 0⟩]
private theorem pr29_17_4ok : Graded 29 17 4 :=
  ⟨3, pr29_17_4, pr29_17_4i, by decide +kernel⟩

private def pr30_17_4 : Nat → Ticket 30 17 4
  | 0 => entry 510 c398_112_54 c368_95_50
  | 1 => entry 4994 c431_112_54 c401_95_50
  | 2 => entry 8701 c431_112_54 c401_95_50
  | _ => entry 11788 c311_112_54 c281_95_50
private def pr30_17_4i : List AQInterval := [⟨0, 340, 2, 3882987, 4955764, 0, 0, 0⟩, ⟨1, 369, 2, 4955765, 6199978, 0, 0, 0⟩, ⟨2, 384, 2, 6199979, 7617635, 0, 0, 0⟩, ⟨3, 228, 0, 7617636, 8400000, 711631921312, 711394711818, 0⟩]
private theorem pr30_17_4ok : Graded 30 17 4 :=
  ⟨4, pr30_17_4, pr30_17_4i, by decide +kernel⟩

private def pr31_17_4 : Nat → Ticket 31 17 4
  | 0 => entry 594 c450_144_69 c419_127_65
  | 1 => entry 4059 c412_123_60 c381_106_56
  | 2 => entry 6088 c412_123_60 c381_106_56
  | _ => entry 10144 c450_144_69 c419_127_65
private def pr31_17_4i : List AQInterval := [⟨0, 403, 3, 4014058, 4263515, 0, 0, 0⟩, ⟨1, 345, 2, 4263516, 5079598, 175620537664, 169402990513, 0⟩, ⟨2, 356, 2, 5079599, 6923762, 0, 0, 0⟩, ⟨3, 408, 2, 6923763, 8400000, 0, 0, 0⟩]
private theorem pr31_17_4ok : Graded 31 17 4 :=
  ⟨4, pr31_17_4, pr31_17_4i, by decide +kernel⟩

private def pr32_17_4 : Nat → Ticket 32 17 4
  | 0 => entry 594 c450_144_69 c418_127_65
  | 1 => entry 2706 c412_123_60 c380_106_56
  | 2 => entry 6088 c412_123_60 c380_106_56
  | _ => entry 6763 c450_144_69 c418_127_65
private def pr32_17_4i : List AQInterval := [⟨0, 405, 3, 4145129, 4280265, 0, 0, 0⟩, ⟨1, 347, 2, 4280266, 4911212, 185555562816, 178910897879, 0⟩, ⟨2, 352, 2, 4911213, 6551530, 0, 0, 0⟩, ⟨3, 404, 2, 6551531, 8400000, 35104648009, 31896967065, 0⟩]
private theorem pr32_17_4ok : Graded 32 17 4 :=
  ⟨4, pr32_17_4, pr32_17_4i, by decide +kernel⟩

private def pr33_17_4 : Nat → Ticket 33 17 4
  | 0 => entry 514 c391_123_60 c358_106_56
  | 1 => entry 6088 c412_123_60 c379_106_56
  | _ => entry 6763 c450_144_69 c417_127_65
private def pr33_17_4i : List AQInterval := [⟨0, 339, 2, 4276200, 5001839, 167151868008, 160818504946, 0⟩, ⟨1, 353, 2, 5001840, 6600274, 0, 0, 0⟩, ⟨2, 404, 2, 6600275, 8400000, 17646858499, 14446138056, 0⟩]
private theorem pr33_17_4ok : Graded 33 17 4 :=
  ⟨3, pr33_17_4, pr33_17_4i, by decide +kernel⟩

private def pr34_17_4 : Nat → Ticket 34 17 4
  | 0 => entry 514 c391_123_60 c357_106_56
  | 1 => entry 6088 c412_123_60 c378_106_56
  | _ => entry 6763 c450_144_69 c416_127_65
private def pr34_17_4i : List AQInterval := [⟨0, 341, 2, 4407271, 5265198, 129449621859, 125915313482, 0⟩, ⟨1, 357, 2, 5265199, 6896422, 0, 0, 0⟩, ⟨2, 408, 2, 6896423, 8400000, 0, 0, 0⟩]
private theorem pr34_17_4ok : Graded 34 17 4 :=
  ⟨3, pr34_17_4, pr34_17_4i, by decide +kernel⟩

private def pr35_17_4 : Nat → Ticket 35 17 4
  | 0 => entry 523 c400_123_60 c365_106_56
  | 1 => entry 5270 c450_123_60 c415_106_56
  | _ => entry 10425 c370_123_60 c335_106_56
private def pr35_17_4i : List AQInterval := [⟨0, 349, 2, 4538342, 5466529, 113546874172, 110322234359, 0⟩, ⟨1, 387, 2, 5466530, 7002058, 0, 0, 0⟩, ⟨2, 346, 2, 7002059, 8400000, 0, 0, 0⟩]
private theorem pr35_17_4ok : Graded 35 17 4 :=
  ⟨3, pr35_17_4, pr35_17_4i, by decide +kernel⟩

private def pr36_17_4 : Nat → Ticket 36 17 4
  | 0 => entry 523 c400_123_60 c364_106_56
  | 1 => entry 5270 c450_123_60 c414_106_56
  | _ => entry 10425 c370_123_60 c334_106_56
private def pr36_17_4i : List AQInterval := [⟨0, 351, 2, 4669413, 5658664, 90168111409, 87049690462, 0⟩, ⟨1, 390, 2, 5658665, 7212018, 0, 0, 0⟩, ⟨2, 349, 2, 7212019, 8400000, 0, 0, 0⟩]
private theorem pr36_17_4ok : Graded 36 17 4 :=
  ⟨3, pr36_17_4, pr36_17_4i, by decide +kernel⟩

private def pr37_17_4 : Nat → Ticket 37 17 4
  | 0 => entry 523 c400_123_60 c363_106_56
  | 1 => entry 5270 c450_123_60 c413_106_56
  | _ => entry 10631 c380_123_60 c343_106_56
private def pr37_17_4i : List AQInterval := [⟨0, 352, 2, 4800484, 5783525, 62348463351, 59529821010, 0⟩, ⟨1, 391, 2, 5783526, 7255564, 0, 0, 0⟩, ⟨2, 356, 2, 7255565, 8400000, 0, 0, 0⟩]
private theorem pr37_17_4ok : Graded 37 17 4 :=
  ⟨3, pr37_17_4, pr37_17_4i, by decide +kernel⟩

private def pr38_17_4 : Nat → Ticket 38 17 4
  | 0 => entry 523 c400_123_60 c362_106_56
  | 1 => entry 5270 c450_123_60 c412_106_56
  | _ => entry 10631 c380_123_60 c342_106_56
private def pr38_17_4i : List AQInterval := [⟨0, 354, 2, 4931555, 5955307, 43189749260, 40620698608, 0⟩, ⟨1, 393, 2, 5955308, 7372316, 0, 0, 0⟩, ⟨2, 357, 2, 7372317, 8400000, 0, 0, 0⟩]
private theorem pr38_17_4ok : Graded 38 17 4 :=
  ⟨3, pr38_17_4, pr38_17_4i, by decide +kernel⟩

private def pr39_17_4 : Nat → Ticket 39 17 4
  | 0 => entry 532 c404_128_63 c365_111_59
  | 1 => entry 5311 c450_128_63 c411_111_59
  | _ => entry 10231 c356_128_63 c317_111_59
private def pr39_17_4i : List AQInterval := [⟨0, 358, 2, 5062626, 5942156, 132390944267, 127805862959, 0⟩, ⟨1, 392, 2, 5942157, 7472560, 0, 0, 0⟩, ⟨2, 341, 2, 7472561, 8400000, 0, 0, 0⟩]
private theorem pr39_17_4ok : Graded 39 17 4 :=
  ⟨3, pr39_17_4, pr39_17_4i, by decide +kernel⟩

private def pr40_17_4 : Nat → Ticket 40 17 4
  | 0 => entry 532 c404_128_63 c364_111_59
  | 1 => entry 5311 c450_128_63 c410_111_59
  | _ => entry 10457 c367_128_63 c327_111_59
private def pr40_17_4i : List AQInterval := [⟨0, 360, 2, 5193697, 6156696, 101779080069, 98638244650, 0⟩, ⟨1, 395, 2, 6156697, 7686656, 0, 0, 0⟩, ⟨2, 351, 2, 7686657, 8400000, 0, 0, 0⟩]
private theorem pr40_17_4ok : Graded 40 17 4 :=
  ⟨3, pr40_17_4, pr40_17_4i, by decide +kernel⟩

private def pr41_17_4 : Nat → Ticket 41 17 4
  | 0 => entry 544 c416_128_63 c375_111_59
  | 1 => entry 5311 c450_128_63 c409_111_59
  | _ => entry 10457 c367_128_63 c326_111_59
private def pr41_17_4i : List AQInterval := [⟨0, 370, 2, 5324768, 6302813, 102802331207, 99175104752, 0⟩, ⟨1, 397, 2, 6302814, 7807821, 0, 0, 0⟩, ⟨2, 353, 2, 7807822, 8400000, 0, 0, 0⟩]
private theorem pr41_17_4ok : Graded 41 17 4 :=
  ⟨3, pr41_17_4, pr41_17_4i, by decide +kernel⟩

private def pr42_17_4 : Nat → Ticket 42 17 4
  | 0 => entry 535 c412_123_60 c370_106_56
  | _ => entry 6763 c450_144_69 c408_127_65
private def pr42_17_4i : List AQInterval := [⟨0, 368, 2, 5455839, 6411482, 0, 0, 0⟩, ⟨1, 397, 2, 6411483, 8400000, 144138425787, 139979340106, 0⟩]
private theorem pr42_17_4ok : Graded 42 17 4 :=
  ⟨2, pr42_17_4, pr42_17_4i, by decide +kernel⟩

private def pr43_17_4 : Nat → Ticket 43 17 4
  | 0 => entry 544 c416_128_63 c373_111_59
  | 1 => entry 5311 c450_128_63 c407_111_59
  | _ => entry 10694 c378_128_63 c335_111_59
private def pr43_17_4i : List AQInterval := [⟨0, 373, 2, 5586910, 6608354, 49451506794, 46796107984, 0⟩, ⟨1, 401, 2, 6608355, 8028978, 0, 0, 0⟩, ⟨2, 362, 2, 8028979, 8400000, 0, 0, 0⟩]
private theorem pr43_17_4ok : Graded 43 17 4 :=
  ⟨3, pr43_17_4, pr43_17_4i, by decide +kernel⟩

private def pr44_17_4 : Nat → Ticket 44 17 4
  | 0 => entry 558 c435_123_60 c391_106_56
  | _ => entry 6763 c450_144_69 c406_127_65
private def pr44_17_4i : List AQInterval := [⟨0, 388, 2, 5717981, 6617366, 14957400062, 12367274614, 0⟩, ⟨1, 399, 2, 6617367, 8400000, 85954198196, 82380342964, 0⟩]
private theorem pr44_17_4ok : Graded 44 17 4 :=
  ⟨2, pr44_17_4, pr44_17_4i, by decide +kernel⟩

private def pr45_17_4 : Nat → Ticket 45 17 4
  | 0 => entry 560 c437_123_60 c392_106_56
  | 1 => entry 5270 c450_123_60 c405_106_56
  | _ => entry 8977 c437_123_60 c392_106_56
private def pr45_17_4i : List AQInterval := [⟨0, 391, 2, 5849052, 6713906, 6921983986, 4569795615, 0⟩, ⟨1, 401, 2, 6713907, 7629691, 0, 0, 0⟩, ⟨2, 401, 2, 7629692, 8400000, 0, 0, 0⟩]
private theorem pr45_17_4ok : Graded 45 17 4 :=
  ⟨3, pr45_17_4, pr45_17_4i, by decide +kernel⟩

private def pr46_17_4 : Nat → Ticket 46 17 4
  | 0 => entry 544 c416_128_63 c370_111_59
  | 1 => entry 5311 c450_128_63 c404_111_59
  | _ => entry 8388 c396_128_63 c350_111_59
private def pr46_17_4i : List AQInterval := [⟨0, 377, 2, 5980123, 6944211, 0, 0, 0⟩, ⟨1, 404, 2, 6944212, 8121937, 0, 0, 0⟩, ⟨2, 376, 2, 8121938, 8400000, 0, 0, 0⟩]
private theorem pr46_17_4ok : Graded 46 17 4 :=
  ⟨3, pr46_17_4, pr46_17_4i, by decide +kernel⟩

private def pr47_17_4 : Nat → Ticket 47 17 4
  | 0 => entry 562 c434_128_63 c387_111_59
  | 1 => entry 5311 c450_128_63 c403_111_59
  | _ => entry 8528 c404_128_63 c357_111_59
private def pr47_17_4i : List AQInterval := [⟨0, 392, 2, 6111194, 7083864, 17220718616, 14668627795, 0⟩, ⟨1, 406, 2, 7083865, 8210208, 0, 0, 0⟩, ⟨2, 383, 2, 8210209, 8400000, 0, 0, 0⟩]
private theorem pr47_17_4ok : Graded 47 17 4 :=
  ⟨3, pr47_17_4, pr47_17_4i, by decide +kernel⟩

private def pr48_17_4 : Nat → Ticket 48 17 4
  | 0 => entry 562 c434_128_63 c386_111_59
  | 1 => entry 5311 c450_128_63 c402_111_59
  | _ => entry 6607 c416_128_63 c368_111_59
private def pr48_17_4i : List AQInterval := [⟨0, 393, 2, 6242265, 7166411, 0, 0, 0⟩, ⟨1, 406, 2, 7166412, 8168286, 0, 0, 0⟩, ⟨2, 393, 2, 8168287, 8400000, 0, 0, 0⟩]
private theorem pr48_17_4ok : Graded 48 17 4 :=
  ⟨3, pr48_17_4, pr48_17_4i, by decide +kernel⟩

private def pr49_17_4 : Nat → Ticket 49 17 4
  | 0 => entry 557 c413_144_69 c364_127_65
  | _ => entry 5125 c413_144_69 c364_127_65
private def pr49_17_4i : List AQInterval := [⟨0, 378, 2, 6373336, 7123172, 187135135181, 180783439876, 0⟩, ⟨1, 378, 2, 7123173, 8400000, 0, 0, 0⟩]
private theorem pr49_17_4ok : Graded 49 17 4 :=
  ⟨2, pr49_17_4, pr49_17_4i, by decide +kernel⟩

private def pr50_17_4 : Nat → Ticket 50 17 4
  | 0 => entry 557 c413_144_69 c363_127_65
  | _ => entry 3793 c400_144_69 c350_127_65
private def pr50_17_4i : List AQInterval := [⟨0, 380, 2, 6504407, 7415697, 124156339996, 119383631891, 0⟩, ⟨1, 375, 2, 7415698, 8400000, 0, 0, 0⟩]
private theorem pr50_17_4ok : Graded 50 17 4 :=
  ⟨2, pr50_17_4, pr50_17_4i, by decide +kernel⟩

private def pr51_17_4 : Nat → Ticket 51 17 4
  | 0 => entry 569 c425_144_69 c374_127_65
  | _ => entry 2874 c400_144_69 c349_127_65
private def pr51_17_4i : List AQInterval := [⟨0, 391, 2, 6635478, 7655087, 134479293927, 129496258546, 0⟩, ⟨1, 379, 2, 7655088, 8400000, 0, 0, 0⟩]
private theorem pr51_17_4ok : Graded 51 17 4 :=
  ⟨2, pr51_17_4, pr51_17_4i, by decide +kernel⟩

private def pr52_17_4 : Nat → Ticket 52 17 4
  | 0 => entry 583 c439_144_69 c387_127_65
  | _ => entry 3006 c450_144_69 c398_127_65
private def pr52_17_4i : List AQInterval := [⟨0, 403, 2, 6766549, 7793424, 170834403895, 165664957301, 0⟩, ⟨1, 418, 2, 7793425, 8400000, 0, 0, 0⟩]
private theorem pr52_17_4ok : Graded 52 17 4 :=
  ⟨2, pr52_17_4, pr52_17_4i, by decide +kernel⟩

private def pr53_17_4 : Nat → Ticket 53 17 4
  | 0 => entry 583 c439_144_69 c386_127_65
  | _ => entry 3006 c450_144_69 c397_127_65
private def pr53_17_4i : List AQInterval := [⟨0, 405, 2, 6897620, 8015677, 128708169240, 123768941226, 0⟩, ⟨1, 420, 2, 8015678, 8400000, 0, 0, 0⟩]
private theorem pr53_17_4ok : Graded 53 17 4 :=
  ⟨2, pr53_17_4, pr53_17_4i, by decide +kernel⟩

private def pr54_17_4 : Nat → Ticket 54 17 4
  | 0 => entry 583 c439_144_69 c385_127_65
  | _ => entry 3006 c450_144_69 c396_127_65
private def pr54_17_4i : List AQInterval := [⟨0, 406, 2, 7028691, 8170416, 79942493103, 76155100863, 0⟩, ⟨1, 422, 2, 8170417, 8400000, 0, 0, 0⟩]
private theorem pr54_17_4ok : Graded 54 17 4 :=
  ⟨2, pr54_17_4, pr54_17_4i, by decide +kernel⟩

private def pr55_17_4 : Nat → Ticket 55 17 4
  | 0 => entry 583 c439_144_69 c384_127_65
  | _ => entry 3006 c450_144_69 c395_127_65
private def pr55_17_4i : List AQInterval := [⟨0, 408, 2, 7159762, 8355863, 48747362138, 45255718532, 0⟩, ⟨1, 424, 2, 8355864, 8400000, 0, 0, 0⟩]
private theorem pr55_17_4ok : Graded 55 17 4 :=
  ⟨2, pr55_17_4, pr55_17_4i, by decide +kernel⟩

private def pr56_17_4 : Nat → Ticket 56 17 4
  | _ => entry 594 c450_144_69 c394_127_65
private def pr56_17_4i : List AQInterval := [⟨0, 417, 2, 7290833, 8400000, 67747031077, 63745174286, 0⟩]
private theorem pr56_17_4ok : Graded 56 17 4 :=
  ⟨1, pr56_17_4, pr56_17_4i, by decide +kernel⟩

private def pr57_17_4 : Nat → Ticket 57 17 4
  | _ => entry 594 c450_144_69 c393_127_65
private def pr57_17_4i : List AQInterval := [⟨0, 416, 2, 7421904, 8400000, 7424126734, 4126804893, 0⟩]
private theorem pr57_17_4ok : Graded 57 17 4 :=
  ⟨1, pr57_17_4, pr57_17_4i, by decide +kernel⟩

private def pr58_17_4 : Nat → Ticket 58 17 4
  | _ => entry 594 c450_144_69 c392_127_65
private def pr58_17_4i : List AQInterval := [⟨0, 416, 2, 7552975, 8400000, 0, 0, 0⟩]
private theorem pr58_17_4ok : Graded 58 17 4 :=
  ⟨1, pr58_17_4, pr58_17_4i, by decide +kernel⟩

private def pr59_17_4 : Nat → Ticket 59 17 4
  | _ => entry 594 c450_144_69 c391_127_65
private def pr59_17_4i : List AQInterval := [⟨0, 416, 2, 7684046, 8400000, 0, 0, 0⟩]
private theorem pr59_17_4ok : Graded 59 17 4 :=
  ⟨1, pr59_17_4, pr59_17_4i, by decide +kernel⟩

private def pr60_17_4 : Nat → Ticket 60 17 4
  | _ => entry 594 c450_144_69 c390_127_65
private def pr60_17_4i : List AQInterval := [⟨0, 418, 2, 7815117, 8400000, 0, 0, 0⟩]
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
