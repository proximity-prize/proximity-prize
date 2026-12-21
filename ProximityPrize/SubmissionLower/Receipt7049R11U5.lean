import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R35
import ProximityPrize.SubmissionLower.Bundle7049R4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr6_11_5 : Nat → Ticket 6 11 5
  | 0 => entry 466 c370_96_46 c364_85_41
  | 1 => entry 3245 c370_96_46 c364_85_41
  | 2 => entry 5653 c370_96_46 c364_85_41
  | _ => entry 7675 c267_96_46 c261_85_41
private def pr6_11_5i : List AQInterval := [⟨0, 294, 4, 758287, 1134843, 0, 0, 0⟩, ⟨1, 288, 3, 1134844, 1687300, 153505132363, 152200397323, 0⟩, ⟨2, 296, 3, 1687301, 2801913, 38237704272, 37029616272, 0⟩, ⟨3, 194, 0, 2801914, 8400000, 606257700000, 606051572382, 0⟩]
private theorem pr6_11_5ok : Graded 6 11 5 :=
  ⟨4, pr6_11_5, pr6_11_5i, by decide +kernel⟩

private def pr7_11_5 : Nat → Ticket 7 11 5
  | 0 => entry 573 c450_123_60 c443_112_55
  | 1 => entry 3993 c450_123_60 c443_112_55
  | 2 => entry 6801 c437_123_60 c430_112_55
  | _ => entry 7440 c342_123_60 c335_112_55
private def pr7_11_5i : List AQInterval := [⟨0, 361, 5, 889358, 1360006, 0, 0, 0⟩, ⟨1, 357, 4, 1360007, 1911310, 225671171072, 222375328032, 0⟩, ⟨2, 359, 4, 1911311, 2893365, 0, 0, 0⟩, ⟨3, 263, 1, 2893366, 8400000, 965012677158, 964107021844, 0⟩]
private theorem pr7_11_5ok : Graded 7 11 5 :=
  ⟨4, pr7_11_5, pr7_11_5i, by decide +kernel⟩

private def pr8_11_5 : Nat → Ticket 8 11 5
  | 0 => entry 582 c450_132_66 c442_121_61
  | 1 => entry 5326 c447_132_66 c439_121_61
  | 2 => entry 9279 c447_132_66 c439_121_61
  | 3 => entry 10544 c367_132_66 c359_121_61
  | _ => entry 9779 c447_132_66 c439_121_61
private def pr8_11_5i : List AQInterval := [⟨0, 365, 5, 1020429, 1520623, 0, 0, 0⟩, ⟨0, 379, 5, 1520624, 1929946, 0, 0, 0⟩, ⟨1, 368, 4, 1929947, 2731561, 201599687935, 197965951790, 0⟩, ⟨4, 368, 3, 2731562, 4860821, 501963723651, 499135302003, 0⟩, ⟨3, 270, 0, 4860822, 8400000, 0, 0, 0⟩]
private theorem pr8_11_5ok : Graded 8 11 5 :=
  ⟨5, pr8_11_5, pr8_11_5i, by decide +kernel⟩

private def pr9_11_5 : Nat → Ticket 9 11 5
  | 0 => entry 573 c450_123_60 c441_112_55
  | 1 => entry 3993 c450_123_60 c441_112_55
  | 2 => entry 6801 c437_123_60 c428_112_55
  | _ => entry 7440 c342_123_60 c333_112_55
private def pr9_11_5i : List AQInterval := [⟨1, 361, 4, 1151500, 1643244, 364074171408, 360531789727, 0⟩, ⟨1, 364, 4, 1643245, 2250046, 147876786688, 144619870928, 0⟩, ⟨2, 367, 4, 2250047, 3203267, 0, 0, 0⟩, ⟨3, 265, 1, 3203268, 8400000, 956038023399, 955132416025, 0⟩]
private theorem pr9_11_5ok : Graded 9 11 5 :=
  ⟨4, pr9_11_5, pr9_11_5i, by decide +kernel⟩

private def pr10_11_5 : Nat → Ticket 10 11 5
  | 0 => entry 573 c450_123_60 c440_112_55
  | 1 => entry 5153 c437_123_60 c427_112_55
  | 2 => entry 6956 c450_123_60 c440_112_55
  | _ => entry 9820 c342_123_60 c332_112_55
private def pr10_11_5i : List AQInterval := [⟨0, 365, 4, 1282571, 1825146, 281521083718, 278056555798, 0⟩, ⟨1, 357, 4, 1825147, 2498091, 49553020928, 46516693088, 0⟩, ⟨2, 382, 4, 2498092, 3443997, 0, 0, 0⟩, ⟨3, 246, 0, 3443998, 8400000, 1305145350000, 1304701600581, 0⟩]
private theorem pr10_11_5ok : Graded 10 11 5 :=
  ⟨4, pr10_11_5, pr10_11_5i, by decide +kernel⟩

private def pr11_11_5 : Nat → Ticket 11 11 5
  | 0 => entry 573 c450_123_60 c439_112_55
  | 1 => entry 3993 c450_123_60 c439_112_55
  | 2 => entry 6956 c450_123_60 c439_112_55
  | _ => entry 7440 c342_123_60 c331_112_55
private def pr11_11_5i : List AQInterval := [⟨0, 368, 4, 1413642, 1985524, 241850749317, 238412172917, 0⟩, ⟨1, 372, 4, 1985525, 2619536, 27519249152, 24353163712, 0⟩, ⟨2, 385, 4, 2619537, 3538888, 0, 0, 0⟩, ⟨3, 267, 1, 3538889, 8400000, 925506823399, 924611596633, 0⟩]
private theorem pr11_11_5ok : Graded 11 11 5 :=
  ⟨4, pr11_11_5, pr11_11_5i, by decide +kernel⟩

private def pr12_11_5 : Nat → Ticket 12 11 5
  | 0 => entry 573 c450_123_60 c438_112_55
  | 1 => entry 5153 c437_123_60 c425_112_55
  | 2 => entry 7619 c353_123_60 c341_112_55
  | 3 => entry 7440 c342_123_60 c330_112_55
  | _ => entry 8119 c353_123_60 c341_112_55
private def pr12_11_5i : List AQInterval := [⟨0, 371, 4, 1544713, 2131032, 202194514922, 198781890042, 0⟩, ⟨1, 364, 4, 2131033, 2801963, 0, 0, 0⟩, ⟨4, 300, 3, 2801964, 4071153, 238186732348, 236333843358, 0⟩, ⟨3, 251, 0, 4071154, 8400000, 0, 0, 0⟩]
private theorem pr12_11_5ok : Graded 12 11 5 :=
  ⟨5, pr12_11_5, pr12_11_5i, by decide +kernel⟩

private def pr13_11_5 : Nat → Ticket 13 11 5
  | 0 => entry 573 c450_123_60 c437_112_55
  | 1 => entry 5153 c437_123_60 c424_112_55
  | 2 => entry 7619 c353_123_60 c340_112_55
  | 3 => entry 7440 c342_123_60 c329_112_55
  | _ => entry 8119 c353_123_60 c340_112_55
private def pr13_11_5i : List AQInterval := [⟨0, 374, 4, 1675784, 2271435, 162550030532, 159163357172, 0⟩, ⟨1, 367, 4, 2271436, 2916464, 0, 0, 0⟩, ⟨4, 302, 3, 2916465, 4244752, 204161093828, 202328946878, 0⟩, ⟨3, 251, 0, 4244753, 8400000, 0, 0, 0⟩]
private theorem pr13_11_5ok : Graded 13 11 5 :=
  ⟨5, pr13_11_5, pr13_11_5i, by decide +kernel⟩

private def pr14_11_5 : Nat → Ticket 14 11 5
  | 0 => entry 573 c450_123_60 c436_112_55
  | 1 => entry 5153 c437_123_60 c423_112_55
  | 2 => entry 7619 c353_123_60 c339_112_55
  | 3 => entry 7440 c342_123_60 c328_112_55
  | _ => entry 8119 c353_123_60 c339_112_55
private def pr14_11_5i : List AQInterval := [⟨0, 377, 4, 1806855, 2406502, 122912596145, 119551874305, 0⟩, ⟨1, 370, 4, 2406503, 3024671, 0, 0, 0⟩, ⟨4, 304, 3, 3024672, 4382454, 170168355330, 168356956013, 0⟩, ⟨3, 251, 0, 4382455, 8400000, 0, 0, 0⟩]
private theorem pr14_11_5ok : Graded 14 11 5 :=
  ⟨5, pr14_11_5, pr14_11_5i, by decide +kernel⟩

private def pr15_11_5 : Nat → Ticket 15 11 5
  | 0 => entry 466 c370_96_46 c355_85_41
  | 1 => entry 4283 c370_96_46 c355_85_41
  | 2 => entry 7675 c267_96_46 c252_85_41
  | _ => entry 10131 c267_96_46 c252_85_41
private def pr15_11_5i : List AQInterval := [⟨0, 311, 3, 1937926, 2582021, 71612274834, 70289418474, 0⟩, ⟨1, 312, 3, 2582022, 3285873, 0, 0, 0⟩, ⟨3, 227, 2, 3285874, 5276791, 122286267807, 121699618037, 0⟩, ⟨3, 196, 0, 5276792, 8400000, 0, 0, 0⟩]
private theorem pr15_11_5ok : Graded 15 11 5 :=
  ⟨4, pr15_11_5, pr15_11_5i, by decide +kernel⟩

private def pr16_11_5 : Nat → Ticket 16 11 5
  | 0 => entry 466 c370_96_46 c354_85_41
  | 1 => entry 4283 c370_96_46 c354_85_41
  | 2 => entry 7675 c267_96_46 c251_85_41
  | _ => entry 10131 c267_96_46 c251_85_41
private def pr16_11_5i : List AQInterval := [⟨0, 312, 3, 2068997, 2694276, 52111989216, 50807254176, 0⟩, ⟨1, 314, 3, 2694277, 3358587, 0, 0, 0⟩, ⟨3, 228, 2, 3358588, 5325808, 124575163160, 123984022211, 0⟩, ⟨3, 196, 0, 5325809, 8400000, 0, 0, 0⟩]
private theorem pr16_11_5ok : Graded 16 11 5 :=
  ⟨4, pr16_11_5, pr16_11_5i, by decide +kernel⟩

private def pr17_11_5 : Nat → Ticket 17 11 5
  | 0 => entry 466 c370_96_46 c353_85_41
  | 1 => entry 4283 c370_96_46 c353_85_41
  | 2 => entry 5815 c267_96_46 c250_85_41
  | _ => entry 7675 c267_96_46 c250_85_41
private def pr17_11_5i : List AQInterval := [⟨0, 314, 3, 2200068, 2800544, 33478846407, 32186192247, 0⟩, ⟨1, 315, 3, 2800545, 3377121, 0, 0, 0⟩, ⟨3, 228, 2, 3377122, 4747107, 124490563160, 123899450975, 0⟩, ⟨3, 197, 0, 4747108, 8400000, 570690450000, 570496415247, 0⟩]
private theorem pr17_11_5ok : Graded 17 11 5 :=
  ⟨4, pr17_11_5, pr17_11_5i, by decide +kernel⟩

private def pr18_11_5 : Nat → Ticket 18 11 5
  | 0 => entry 466 c370_96_46 c352_85_41
  | 1 => entry 4283 c370_96_46 c352_85_41
  | 2 => entry 6161 c289_96_46 c271_85_41
  | 3 => entry 7675 c267_96_46 c249_85_41
  | _ => entry 6361 c289_96_46 c271_85_41
private def pr18_11_5i : List AQInterval := [⟨0, 317, 3, 2331139, 2944275, 15712846408, 14426232688, 0⟩, ⟨1, 318, 3, 2944276, 3484081, 0, 0, 0⟩, ⟨4, 245, 2, 3484082, 4965885, 122805549954, 122164508259, 0⟩, ⟨3, 197, 0, 4965886, 8400000, 566248950000, 566056425357, 0⟩]
private theorem pr18_11_5ok : Graded 18 11 5 :=
  ⟨5, pr18_11_5, pr18_11_5i, by decide +kernel⟩

private def pr19_11_5 : Nat → Ticket 19 11 5
  | 0 => entry 578 c450_128_63 c431_117_58
  | 1 => entry 5163 c434_128_63 c415_117_58
  | 2 => entry 6355 c396_128_63 c377_117_58
  | 3 => entry 10231 c356_128_63 c337_117_58
  | _ => entry 6555 c396_128_63 c377_117_58
private def pr19_11_5i : List AQInterval := [⟨0, 392, 4, 2462210, 3032663, 38507364839, 34950576389, 0⟩, ⟨1, 382, 4, 3032664, 3542824, 0, 0, 0⟩, ⟨4, 345, 3, 3542825, 4728696, 227456100632, 225182018792, 0⟩, ⟨3, 283, 1, 4728697, 8400000, 949063136263, 948090278657, 0⟩]
private theorem pr19_11_5ok : Graded 19 11 5 :=
  ⟨5, pr19_11_5, pr19_11_5i, by decide +kernel⟩

private def pr20_11_5 : Nat → Ticket 20 11 5
  | 0 => entry 582 c450_132_66 c430_121_61
  | 1 => entry 4055 c450_132_66 c430_121_61
  | 2 => entry 6313 c389_132_66 c369_121_61
  | _ => entry 10798 c379_132_66 c359_121_61
private def pr20_11_5i : List AQInterval := [⟨0, 394, 4, 2593281, 3106983, 100420186890, 96620267534, 0⟩, ⟨1, 397, 4, 3106984, 3631214, 0, 0, 0⟩, ⟨3, 333, 3, 3631215, 4726592, 276101078723, 273792953091, 0⟩, ⟨3, 326, 2, 4726593, 8400000, 445522959709, 443941037986, 0⟩]
private theorem pr20_11_5ok : Graded 20 11 5 :=
  ⟨4, pr20_11_5, pr20_11_5i, by decide +kernel⟩

private def pr21_11_5 : Nat → Ticket 21 11 5
  | 0 => entry 582 c450_132_66 c429_121_61
  | 1 => entry 4055 c450_132_66 c429_121_61
  | 2 => entry 6313 c389_132_66 c368_121_61
  | 3 => entry 8181 c379_132_66 c358_121_61
  | _ => entry 13918 c367_132_66 c346_121_61
private def pr21_11_5i : List AQInterval := [⟨0, 397, 4, 2724352, 3238110, 53575304765, 49805594800, 0⟩, ⟨1, 399, 4, 3238111, 3691123, 0, 0, 0⟩, ⟨3, 334, 3, 3691124, 4756124, 280074915607, 277754959182, 0⟩, ⟨4, 318, 2, 4756125, 7767753, 557077462354, 555459726255, 0⟩, ⟨4, 270, 0, 7767754, 8400000, 0, 0, 0⟩]
private theorem pr21_11_5ok : Graded 21 11 5 :=
  ⟨5, pr21_11_5, pr21_11_5i, by decide +kernel⟩

private def pr22_11_5 : Nat → Ticket 22 11 5
  | 0 => entry 578 c450_128_63 c428_117_58
  | 1 => entry 4024 c450_128_63 c428_117_58
  | 2 => entry 6225 c385_128_63 c363_117_58
  | 3 => entry 7751 c356_128_63 c334_117_58
  | 4 => entry 13504 c356_128_63 c334_117_58
  | _ => entry 6725 c385_128_63 c363_117_58
private def pr22_11_5i : List AQInterval := [⟨0, 400, 4, 2855423, 3340576, 0, 0, 0⟩, ⟨1, 402, 4, 3340577, 3696007, 0, 0, 0⟩, ⟨5, 339, 3, 3696008, 4762983, 207760827348, 205554738810, 0⟩, ⟨4, 310, 2, 4762984, 7467062, 469638818457, 468175537847, 0⟩, ⟨4, 262, 0, 7467063, 8400000, 0, 0, 0⟩]
private theorem pr22_11_5ok : Graded 22 11 5 :=
  ⟨6, pr22_11_5, pr22_11_5i, by decide +kernel⟩

private def pr23_11_5 : Nat → Ticket 23 11 5
  | 0 => entry 582 c450_132_66 c427_121_61
  | 1 => entry 4055 c450_132_66 c427_121_61
  | 2 => entry 6198 c379_132_66 c356_121_61
  | 3 => entry 8181 c379_132_66 c356_121_61
  | _ => entry 13918 c367_132_66 c344_121_61
private def pr23_11_5i : List AQInterval := [⟨0, 403, 4, 2986494, 3480228, 0, 0, 0⟩, ⟨1, 405, 4, 3480229, 3866725, 0, 0, 0⟩, ⟨2, 339, 3, 3866726, 4931457, 204646978724, 202363147486, 0⟩, ⟨4, 320, 2, 4931458, 7745024, 530132362354, 528523787589, 0⟩, ⟨4, 270, 0, 7745025, 8400000, 0, 0, 0⟩]
private theorem pr23_11_5ok : Graded 23 11 5 :=
  ⟨5, pr23_11_5, pr23_11_5i, by decide +kernel⟩

private def pr24_11_5 : Nat → Ticket 24 11 5
  | 0 => entry 594 c450_144_69 c426_133_64
  | 1 => entry 4103 c445_144_69 c421_133_64
  | 2 => entry 5415 c445_144_69 c421_133_64
  | 3 => entry 7003 c433_144_69 c409_133_64
  | 4 => entry 8721 c400_144_69 c376_133_64
  | 5 => entry 2094 c450_144_69 c426_133_64
  | _ => entry 7503 c433_144_69 c409_133_64
private def pr24_11_5i : List AQInterval := [⟨5, 405, 4, 3117565, 3531710, 272009249030, 267441588951, 0⟩, ⟨1, 402, 4, 3531711, 4005709, 0, 0, 0⟩, ⟨2, 413, 4, 4005710, 4617412, 0, 0, 0⟩, ⟨6, 392, 3, 4617413, 6289410, 255981750541, 252898896931, 0⟩, ⟨4, 294, 0, 6289411, 8400000, 0, 0, 0⟩]
private theorem pr24_11_5ok : Graded 24 11 5 :=
  ⟨7, pr24_11_5, pr24_11_5i, by decide +kernel⟩

private def pr25_11_5 : Nat → Ticket 25 11 5
  | 0 => entry 582 c450_132_66 c425_121_61
  | 1 => entry 4055 c450_132_66 c425_121_61
  | 2 => entry 4696 c379_132_66 c354_121_61
  | 3 => entry 6809 c429_132_66 c404_121_61
  | 4 => entry 7988 c367_132_66 c342_121_61
  | _ => entry 4896 c379_132_66 c354_121_61
private def pr25_11_5i : List AQInterval := [⟨0, 409, 4, 3248636, 3678184, 0, 0, 0⟩, ⟨1, 409, 4, 3678185, 3936739, 0, 0, 0⟩, ⟨5, 339, 3, 3936740, 4643801, 203791578724, 201508038322, 0⟩, ⟨3, 391, 3, 4643802, 6216926, 72003158378, 69428569442, 0⟩, ⟨4, 271, 0, 6216927, 8400000, 1568044550000, 1567511414853, 0⟩]
private theorem pr25_11_5ok : Graded 25 11 5 :=
  ⟨6, pr25_11_5, pr25_11_5i, by decide +kernel⟩

private def pr26_11_5 : Nat → Ticket 26 11 5
  | 0 => entry 594 c450_144_69 c424_133_64
  | 1 => entry 3827 c395_123_60 c369_112_55
  | 2 => entry 4654 c299_96_46 c273_85_41
  | _ => entry 6918 c299_96_46 c273_85_41
private def pr26_11_5i : List AQInterval := [⟨0, 412, 4, 3379707, 3857535, 94452752810, 90028381396, 0⟩, ⟨1, 350, 3, 3857536, 4387331, 147861756079, 145738938522, 0⟩, ⟨2, 265, 2, 4387332, 5770960, 41537821042, 40901309677, 0⟩, ⟨3, 250, 1, 5770961, 8400000, 313195842735, 312763951275, 0⟩]
private theorem pr26_11_5ok : Graded 26 11 5 :=
  ⟨4, pr26_11_5, pr26_11_5i, by decide +kernel⟩

private def pr27_11_5 : Nat → Ticket 27 11 5
  | 0 => entry 594 c450_144_69 c423_133_64
  | 1 => entry 3607 c395_123_60 c368_112_55
  | 2 => entry 6284 c395_123_60 c368_112_55
  | _ => entry 8294 c395_123_60 c368_112_55
private def pr27_11_5i : List AQInterval := [⟨0, 415, 4, 3510778, 3998380, 37303123673, 32914852677, 0⟩, ⟨1, 354, 3, 3998381, 4626389, 120481894445, 118359090471, 0⟩, ⟨2, 364, 3, 4626390, 5754207, 0, 0, 0⟩, ⟨3, 353, 2, 5754208, 8400000, 415889478175, 414332386975, 0⟩]
private theorem pr27_11_5ok : Graded 27 11 5 :=
  ⟨4, pr27_11_5, pr27_11_5i, by decide +kernel⟩

private def pr28_11_5 : Nat → Ticket 28 11 5
  | 0 => entry 594 c450_144_69 c422_133_64
  | 1 => entry 3901 c391_123_60 c363_112_55
  | 2 => entry 6634 c439_144_69 c411_133_64
  | _ => entry 10144 c450_144_69 c422_133_64
private def pr28_11_5i : List AQInterval := [⟨0, 418, 4, 3641849, 4118101, 0, 0, 0⟩, ⟨1, 354, 3, 4118102, 4865718, 81084179672, 79002917306, 0⟩, ⟨3, 401, 3, 4865719, 6402136, 242337553725, 239181983125, 0⟩, ⟨3, 364, 1, 6402137, 8400000, 1643135083524, 1641484602807, 0⟩]
private theorem pr28_11_5ok : Graded 28 11 5 :=
  ⟨4, pr28_11_5, pr28_11_5i, by decide +kernel⟩

private def pr29_11_5 : Nat → Ticket 29 11 5
  | 0 => entry 594 c450_144_69 c421_133_64
  | 1 => entry 3901 c391_123_60 c362_112_55
  | 2 => entry 6634 c439_144_69 c410_133_64
  | _ => entry 10144 c450_144_69 c421_133_64
private def pr29_11_5i : List AQInterval := [⟨0, 421, 4, 3772920, 4227152, 0, 0, 0⟩, ⟨1, 355, 3, 4227153, 4932997, 44236202927, 42186049626, 0⟩, ⟨2, 403, 3, 4932998, 6434025, 255835923260, 252651422468, 0⟩, ⟨3, 361, 1, 6434026, 8400000, 1615922099231, 1614293420827, 0⟩]
private theorem pr29_11_5ok : Graded 29 11 5 :=
  ⟨4, pr29_11_5, pr29_11_5i, by decide +kernel⟩

private def pr30_11_5 : Nat → Ticket 30 11 5
  | 0 => entry 594 c450_144_69 c420_133_64
  | 1 => entry 3901 c391_123_60 c361_112_55
  | 2 => entry 6634 c439_144_69 c409_133_64
  | _ => entry 6763 c450_144_69 c420_133_64
private def pr30_11_5i : List AQInterval := [⟨0, 424, 4, 3903991, 4325886, 0, 0, 0⟩, ⟨1, 358, 3, 4325887, 5041033, 53629118065, 51547916423, 0⟩, ⟨2, 405, 3, 5041034, 6559326, 207435339011, 204279878673, 0⟩, ⟨3, 405, 2, 6559327, 8400000, 853268130584, 850765255094, 0⟩]
private theorem pr30_11_5ok : Graded 30 11 5 :=
  ⟨4, pr30_11_5, pr30_11_5i, by decide +kernel⟩

private def pr31_11_5 : Nat → Ticket 31 11 5
  | 0 => entry 594 c450_144_69 c419_133_64
  | 1 => entry 3901 c391_123_60 c360_112_55
  | 2 => entry 6634 c439_144_69 c408_133_64
  | _ => entry 10144 c450_144_69 c419_133_64
private def pr31_11_5i : List AQInterval := [⟨0, 427, 4, 4035062, 4410866, 0, 0, 0⟩, ⟨1, 358, 3, 4410867, 5071687, 13665052927, 11625293817, 0⟩, ⟨2, 405, 3, 5071688, 6538461, 207308439010, 204153021818, 0⟩, ⟨3, 402, 2, 6538462, 8400000, 830649411828, 828179190669, 0⟩]
private theorem pr31_11_5ok : Graded 31 11 5 :=
  ⟨4, pr31_11_5, pr31_11_5i, by decide +kernel⟩

private def pr32_11_5 : Nat → Ticket 32 11 5
  | 0 => entry 594 c450_144_69 c418_133_64
  | 1 => entry 3607 c395_123_60 c363_112_55
  | 2 => entry 5463 c450_144_69 c418_133_64
  | 3 => entry 8294 c395_123_60 c363_112_55
  | 4 => entry 1392 c450_144_69 c418_133_64
  | _ => entry 5963 c450_144_69 c418_133_64
private def pr32_11_5i : List AQInterval := [⟨4, 429, 4, 4166133, 4469430, 0, 0, 0⟩, ⟨1, 361, 3, 4469431, 5000095, 22533917724, 20463016790, 0⟩, ⟨5, 409, 3, 5000096, 6072003, 285626776641, 282354947546, 0⟩, ⟨3, 354, 2, 6072004, 8400000, 388192385887, 386650873589, 0⟩]
private theorem pr32_11_5ok : Graded 32 11 5 :=
  ⟨6, pr32_11_5, pr32_11_5i, by decide +kernel⟩

private def pr33_11_5 : Nat → Ticket 33 11 5
  | 0 => entry 518 c395_123_60 c362_112_55
  | 1 => entry 3607 c395_123_60 c362_112_55
  | 2 => entry 5463 c450_144_69 c417_133_64
  | _ => entry 6284 c395_123_60 c362_112_55
private def pr33_11_5i : List AQInterval := [⟨1, 362, 3, 4297204, 4722961, 104551186489, 102387492891, 0⟩, ⟨1, 366, 3, 4722962, 5278976, 0, 0, 0⟩, ⟨2, 417, 3, 5278977, 6537903, 211192845010, 207921050272, 0⟩, ⟨3, 363, 2, 6537904, 8400000, 333883862787, 332342358479, 0⟩]
private theorem pr33_11_5ok : Graded 33 11 5 :=
  ⟨4, pr33_11_5, pr33_11_5i, by decide +kernel⟩

private def pr34_11_5 : Nat → Ticket 34 11 5
  | 0 => entry 514 c391_123_60 c357_112_55
  | 1 => entry 4558 c305_96_46 c271_85_41
  | _ => entry 8776 c391_123_60 c357_112_55
private def pr34_11_5i : List AQInterval := [⟨2, 365, 3, 4428275, 4950538, 112571702984, 110378511904, 0⟩, ⟨1, 277, 2, 4950539, 6085748, 49015473250, 48338233659, 0⟩, ⟨2, 350, 2, 6085749, 8400000, 337634532575, 336147513675, 0⟩]
private theorem pr34_11_5ok : Graded 34 11 5 :=
  ⟨3, pr34_11_5, pr34_11_5i, by decide +kernel⟩

private def pr35_11_5 : Nat → Ticket 35 11 5
  | 0 => entry 518 c395_123_60 c360_112_55
  | 1 => entry 4783 c299_96_46 c264_85_41
  | _ => entry 8294 c395_123_60 c360_112_55
private def pr35_11_5i : List AQInterval := [⟨2, 371, 3, 4559346, 5074554, 91189017548, 88974783205, 0⟩, ⟨1, 272, 2, 5074555, 6167734, 3676966275, 3049518766, 0⟩, ⟨2, 353, 2, 6167735, 8400000, 318897974599, 317410952503, 0⟩]
private theorem pr35_11_5ok : Graded 35 11 5 :=
  ⟨3, pr35_11_5, pr35_11_5i, by decide +kernel⟩

private def pr36_11_5 : Nat → Ticket 36 11 5
  | 0 => entry 514 c391_123_60 c355_112_55
  | 1 => entry 4558 c305_96_46 c269_85_41
  | _ => entry 8776 c391_123_60 c355_112_55
private def pr36_11_5i : List AQInterval := [⟨0, 371, 3, 4690417, 5196553, 12912937291, 10781041496, 0⟩, ⟨1, 280, 2, 5196554, 6337678, 20244427996, 19580762616, 0⟩, ⟨2, 354, 2, 6337679, 8400000, 324138467119, 322643687532, 0⟩]
private theorem pr36_11_5ok : Graded 36 11 5 :=
  ⟨3, pr36_11_5, pr36_11_5i, by decide +kernel⟩

private def pr37_11_5 : Nat → Ticket 37 11 5
  | 0 => entry 514 c391_123_60 c354_112_55
  | 1 => entry 4558 c305_96_46 c268_85_41
  | _ => entry 8776 c391_123_60 c354_112_55
private def pr37_11_5i : List AQInterval := [⟨0, 373, 3, 4821488, 5275665, 0, 0, 0⟩, ⟨1, 279, 2, 5275666, 6293310, 581992278, 0, 0⟩, ⟨2, 353, 2, 6293311, 8400000, 319389124842, 317902130711, 0⟩]
private theorem pr37_11_5ok : Graded 37 11 5 :=
  ⟨3, pr37_11_5, pr37_11_5i, by decide +kernel⟩

private def pr38_11_5 : Nat → Ticket 38 11 5
  | 0 => entry 529 c397_132_66 c359_121_61
  | 1 => entry 5326 c447_132_66 c409_121_61
  | _ => entry 4585 c367_132_66 c329_121_61
private def pr38_11_5i : List AQInterval := [⟨0, 383, 3, 4952559, 5625940, 85346532202, 82826391920, 0⟩, ⟨1, 418, 3, 5625941, 6487863, 0, 0, 0⟩, ⟨2, 343, 2, 6487864, 8400000, 278947886510, 277404064303, 0⟩]
private theorem pr38_11_5ok : Graded 38 11 5 :=
  ⟨3, pr38_11_5, pr38_11_5i, by decide +kernel⟩

private def pr39_11_5 : Nat → Ticket 39 11 5
  | 0 => entry 552 c420_132_66 c381_121_61
  | 1 => entry 4509 c450_144_69 c411_133_64
  | 2 => entry 5851 c391_123_60 c352_112_55
  | _ => entry 2052 c420_132_66 c381_121_61
private def pr39_11_5i : List AQInterval := [⟨3, 398, 3, 5083630, 5628419, 144660326576, 141955725159, 0⟩, ⟨1, 423, 3, 5628420, 6632782, 124952545010, 121710071974, 0⟩, ⟨2, 359, 2, 6632783, 8400000, 283001709407, 281514754427, 0⟩]
private theorem pr39_11_5ok : Graded 39 11 5 :=
  ⟨4, pr39_11_5, pr39_11_5i, by decide +kernel⟩

private def pr40_11_5 : Nat → Ticket 40 11 5
  | 0 => entry 552 c420_132_66 c380_121_61
  | 1 => entry 4509 c450_144_69 c410_133_64
  | 2 => entry 5851 c391_123_60 c351_112_55
  | _ => entry 2052 c420_132_66 c380_121_61
private def pr40_11_5i : List AQInterval := [⟨3, 401, 3, 5214701, 5811227, 109109526576, 106417012431, 0⟩, ⟨1, 425, 3, 5811228, 6824611, 17950058336, 14794563641, 0⟩, ⟨2, 362, 2, 6824612, 8400000, 264822101707, 263335175491, 0⟩]
private theorem pr40_11_5ok : Graded 40 11 5 :=
  ⟨4, pr40_11_5, pr40_11_5i, by decide +kernel⟩

private def pr41_11_5 : Nat → Ticket 41 11 5
  | 0 => entry 385 c289_96_46 c248_85_41
  | 1 => entry 4947 c312_96_46 c271_85_41
  | 2 => entry 7675 c267_96_46 c226_85_41
  | _ => entry 885 c289_96_46 c248_85_41
private def pr41_11_5i : List AQInterval := [⟨3, 276, 2, 5345772, 5935236, 10320398441, 9676443592, 0⟩, ⟨1, 291, 2, 5935237, 6772698, 0, 0, 0⟩, ⟨2, 227, 1, 6772699, 8400000, 177784210067, 177452156853, 0⟩]
private theorem pr41_11_5ok : Graded 41 11 5 :=
  ⟨4, pr41_11_5, pr41_11_5i, by decide +kernel⟩

private def pr42_11_5 : Nat → Ticket 42 11 5
  | 0 => entry 540 c408_132_66 c366_121_61
  | 1 => entry 5326 c447_132_66 c405_121_61
  | _ => entry 3474 c367_132_66 c325_121_61
private def pr42_11_5i : List AQInterval := [⟨0, 397, 3, 5476843, 6018172, 0, 0, 0⟩, ⟨1, 424, 3, 6018173, 6667604, 0, 0, 0⟩, ⟨2, 345, 2, 6667605, 8400000, 212734303718, 211226743327, 0⟩]
private theorem pr42_11_5ok : Graded 42 11 5 :=
  ⟨3, pr42_11_5, pr42_11_5i, by decide +kernel⟩

private def pr43_11_5 : Nat → Ticket 43 11 5
  | 0 => entry 594 c450_144_69 c407_133_64
  | 1 => entry 4139 c450_144_69 c407_133_64
  | _ => entry 6284 c395_123_60 c352_112_55
private def pr43_11_5i : List AQInterval := [⟨1, 423, 3, 5607914, 6034357, 238539700580, 235183159108, 0⟩, ⟨1, 428, 3, 6034358, 6866414, 0, 0, 0⟩, ⟨2, 363, 2, 6866415, 8400000, 268692543610, 267197831938, 0⟩]
private theorem pr43_11_5ok : Graded 43 11 5 :=
  ⟨3, pr43_11_5, pr43_11_5i, by decide +kernel⟩

private def pr44_11_5 : Nat → Ticket 44 11 5
  | 0 => entry 594 c450_144_69 c406_133_64
  | 1 => entry 4139 c450_144_69 c406_133_64
  | _ => entry 4761 c395_123_60 c351_112_55
private def pr44_11_5i : List AQInterval := [⟨1, 429, 3, 5738985, 6330361, 210673353676, 207288810450, 0⟩, ⟨1, 433, 3, 6330362, 7127897, 0, 0, 0⟩, ⟨2, 368, 2, 7127898, 8400000, 259731970475, 258221820525, 0⟩]
private theorem pr44_11_5ok : Graded 44 11 5 :=
  ⟨3, pr44_11_5, pr44_11_5i, by decide +kernel⟩

private def pr45_11_5 : Nat → Ticket 45 11 5
  | 0 => entry 583 c439_144_69 c394_133_64
  | _ => entry 5670 c375_123_60 c330_112_55
private def pr45_11_5i : List AQInterval := [⟨0, 428, 3, 5870056, 6656287, 88285467081, 85033145571, 0⟩, ⟨1, 346, 2, 6656288, 8400000, 159316642048, 157977719396, 0⟩]
private theorem pr45_11_5ok : Graded 45 11 5 :=
  ⟨2, pr45_11_5, pr45_11_5i, by decide +kernel⟩

private def pr46_11_5 : Nat → Ticket 46 11 5
  | 0 => entry 583 c439_144_69 c393_133_64
  | _ => entry 5670 c375_123_60 c329_112_55
private def pr46_11_5i : List AQInterval := [⟨0, 429, 3, 6001127, 6774081, 35600848100, 32391224351, 0⟩, ⟨1, 348, 2, 6774082, 8400000, 200086761273, 198709387545, 0⟩]
private theorem pr46_11_5ok : Graded 46 11 5 :=
  ⟨2, pr46_11_5, pr46_11_5i, by decide +kernel⟩

private def pr47_11_5 : Nat → Ticket 47 11 5
  | 0 => entry 3236 c342_123_60 c295_112_55
  | _ => entry 3736 c342_123_60 c295_112_55
private def pr47_11_5i : List AQInterval := [⟨1, 314, 2, 6132198, 6967043, 168944765632, 167741263892, 0⟩, ⟨0, 328, 2, 6967044, 8400000, 0, 0, 0⟩]
private theorem pr47_11_5ok : Graded 47 11 5 :=
  ⟨2, pr47_11_5, pr47_11_5i, by decide +kernel⟩

private def pr48_11_5 : Nat → Ticket 48 11 5
  | 0 => entry 2452 c342_123_60 c294_112_55
  | _ => entry 3236 c342_123_60 c294_112_55
private def pr48_11_5i : List AQInterval := [⟨0, 318, 2, 6263269, 7189088, 124102065632, 122913810410, 0⟩, ⟨1, 331, 2, 7189089, 8400000, 0, 0, 0⟩]
private theorem pr48_11_5ok : Graded 48 11 5 :=
  ⟨2, pr48_11_5, pr48_11_5i, by decide +kernel⟩

private def pr49_11_5 : Nat → Ticket 49 11 5
  | 0 => entry 2554 c356_128_63 c307_117_58
  | _ => entry 4054 c356_128_63 c307_117_58
private def pr49_11_5i : List AQInterval := [⟨1, 328, 2, 6394340, 7212731, 232279418457, 230896840043, 0⟩, ⟨0, 342, 2, 7212732, 8400000, 0, 0, 0⟩]
private theorem pr49_11_5ok : Graded 49 11 5 :=
  ⟨2, pr49_11_5, pr49_11_5i, by decide +kernel⟩

private def pr50_11_5 : Nat → Ticket 50 11 5
  | _ => entry 2554 c356_128_63 c306_117_58
private def pr50_11_5i : List AQInterval := [⟨0, 331, 2, 6525411, 7535074, 145594992961, 144261465157, 0⟩, ⟨0, 346, 2, 7535075, 8400000, 0, 0, 0⟩]
private theorem pr50_11_5ok : Graded 50 11 5 :=
  ⟨1, pr50_11_5, pr50_11_5i, by decide +kernel⟩

private def pr51_11_5 : Nat → Ticket 51 11 5
  | _ => entry 2632 c367_132_66 c316_121_61
private def pr51_11_5i : List AQInterval := [⟨0, 340, 2, 6656482, 7627421, 214193679691, 212706375548, 0⟩, ⟨0, 355, 2, 7627422, 8400000, 0, 0, 0⟩]
private theorem pr51_11_5ok : Graded 51 11 5 :=
  ⟨1, pr51_11_5, pr51_11_5i, by decide +kernel⟩

private def pr52_11_5 : Nat → Ticket 52 11 5
  | 0 => entry 594 c450_144_69 c398_133_64
  | _ => entry 3901 c391_123_60 c339_112_55
private def pr52_11_5i : List AQInterval := [⟨0, 450, 3, 6787553, 7327378, 0, 0, 0⟩, ⟨1, 366, 2, 7327379, 8400000, 216628301707, 215157761383, 0⟩]
private theorem pr52_11_5ok : Graded 52 11 5 :=
  ⟨2, pr52_11_5, pr52_11_5i, by decide +kernel⟩

private def pr53_11_5 : Nat → Ticket 53 11 5
  | 0 => entry 499 c367_132_66 c314_121_61
  | _ => entry 3474 c367_132_66 c314_121_61
private def pr53_11_5i : List AQInterval := [⟨1, 351, 2, 6918624, 8147863, 264351985458, 262772336091, 0⟩, ⟨1, 361, 2, 8147864, 8400000, 0, 0, 0⟩]
private theorem pr53_11_5ok : Graded 53 11 5 :=
  ⟨2, pr53_11_5, pr53_11_5i, by decide +kernel⟩

private def pr54_11_5 : Nat → Ticket 54 11 5
  | 0 => entry 499 c367_132_66 c313_121_61
  | _ => entry 999 c367_132_66 c313_121_61
private def pr54_11_5i : List AQInterval := [⟨1, 353, 2, 7049695, 8400000, 169327419394, 167807192456, 0⟩]
private theorem pr54_11_5ok : Graded 54 11 5 :=
  ⟨2, pr54_11_5, pr54_11_5i, by decide +kernel⟩

private def pr55_11_5 : Nat → Ticket 55 11 5
  | _ => entry 484 c356_128_63 c301_117_58
private def pr55_11_5i : List AQInterval := [⟨0, 344, 2, 7180766, 8400000, 0, 0, 0⟩]
private theorem pr55_11_5ok : Graded 55 11 5 :=
  ⟨1, pr55_11_5, pr55_11_5i, by decide +kernel⟩

private def pr56_11_5 : Nat → Ticket 56 11 5
  | _ => entry 484 c356_128_63 c300_117_58
private def pr56_11_5i : List AQInterval := [⟨0, 344, 2, 7311837, 8400000, 0, 0, 0⟩]
private theorem pr56_11_5ok : Graded 56 11 5 :=
  ⟨1, pr56_11_5, pr56_11_5i, by decide +kernel⟩

private def pr57_11_5 : Nat → Ticket 57 11 5
  | _ => entry 484 c356_128_63 c299_117_58
private def pr57_11_5i : List AQInterval := [⟨0, 345, 2, 7442908, 8400000, 0, 0, 0⟩]
private theorem pr57_11_5ok : Graded 57 11 5 :=
  ⟨1, pr57_11_5, pr57_11_5i, by decide +kernel⟩

private def pr58_11_5 : Nat → Ticket 58 11 5
  | _ => entry 3901 c391_123_60 c333_112_55
private def pr58_11_5i : List AQInterval := [⟨0, 367, 2, 7573979, 8400000, 156057074842, 154625613608, 0⟩]
private theorem pr58_11_5ok : Graded 58 11 5 :=
  ⟨1, pr58_11_5, pr58_11_5i, by decide +kernel⟩

private def pr59_11_5 : Nat → Ticket 59 11 5
  | _ => entry 1734 c391_123_60 c332_112_55
private def pr59_11_5i : List AQInterval := [⟨0, 372, 2, 7705050, 8400000, 145855701707, 144409224067, 0⟩]
private theorem pr59_11_5ok : Graded 59 11 5 :=
  ⟨1, pr59_11_5, pr59_11_5i, by decide +kernel⟩

private def pr60_11_5 : Nat → Ticket 60 11 5
  | 0 => entry 1190 c395_123_60 c335_112_55
  | _ => entry 1390 c395_123_60 c335_112_55
private def pr60_11_5i : List AQInterval := [⟨1, 375, 2, 7836121, 8400000, 128458643610, 127011611464, 0⟩]
private theorem pr60_11_5ok : Graded 60 11 5 :=
  ⟨2, pr60_11_5, pr60_11_5i, by decide +kernel⟩

theorem group_11_5 (d : Nat) (h1 : 6 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 11 5) : Graded d 11 5 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact pr6_11_5ok
  | 7 => exact pr7_11_5ok
  | 8 => exact pr8_11_5ok
  | 9 => exact pr9_11_5ok
  | 10 => exact pr10_11_5ok
  | 11 => exact pr11_11_5ok
  | 12 => exact pr12_11_5ok
  | 13 => exact pr13_11_5ok
  | 14 => exact pr14_11_5ok
  | 15 => exact pr15_11_5ok
  | 16 => exact pr16_11_5ok
  | 17 => exact pr17_11_5ok
  | 18 => exact pr18_11_5ok
  | 19 => exact pr19_11_5ok
  | 20 => exact pr20_11_5ok
  | 21 => exact pr21_11_5ok
  | 22 => exact pr22_11_5ok
  | 23 => exact pr23_11_5ok
  | 24 => exact pr24_11_5ok
  | 25 => exact pr25_11_5ok
  | 26 => exact pr26_11_5ok
  | 27 => exact pr27_11_5ok
  | 28 => exact pr28_11_5ok
  | 29 => exact pr29_11_5ok
  | 30 => exact pr30_11_5ok
  | 31 => exact pr31_11_5ok
  | 32 => exact pr32_11_5ok
  | 33 => exact pr33_11_5ok
  | 34 => exact pr34_11_5ok
  | 35 => exact pr35_11_5ok
  | 36 => exact pr36_11_5ok
  | 37 => exact pr37_11_5ok
  | 38 => exact pr38_11_5ok
  | 39 => exact pr39_11_5ok
  | 40 => exact pr40_11_5ok
  | 41 => exact pr41_11_5ok
  | 42 => exact pr42_11_5ok
  | 43 => exact pr43_11_5ok
  | 44 => exact pr44_11_5ok
  | 45 => exact pr45_11_5ok
  | 46 => exact pr46_11_5ok
  | 47 => exact pr47_11_5ok
  | 48 => exact pr48_11_5ok
  | 49 => exact pr49_11_5ok
  | 50 => exact pr50_11_5ok
  | 51 => exact pr51_11_5ok
  | 52 => exact pr52_11_5ok
  | 53 => exact pr53_11_5ok
  | 54 => exact pr54_11_5ok
  | 55 => exact pr55_11_5ok
  | 56 => exact pr56_11_5ok
  | 57 => exact pr57_11_5ok
  | 58 => exact pr58_11_5ok
  | 59 => exact pr59_11_5ok
  | 60 => exact pr60_11_5ok
  | _ + 61 => omega

end
end Koala7049
