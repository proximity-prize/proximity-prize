import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr12_18_6 : Nat → Ticket 12 18 6
  | 0 => entry 487 c375_112_54 c363_94_48
  | 1 => entry 5541 c375_112_54 c363_94_48
  | _ => entry 14553 c432_136_64 c420_118_58
private def pr12_18_6i : List AQInterval := [⟨0, 297, 2, 1520199, 2510965, 186420464002, 182654400912, 0⟩, ⟨1, 300, 2, 2510966, 4289389, 149943177, 0, 0⟩, ⟨2, 359, 2, 4289390, 8400000, 0, 0, 0⟩]
private theorem pr12_18_6ok : Graded 12 18 6 :=
  ⟨3, pr12_18_6, pr12_18_6i, by decide +kernel⟩

private def pr13_18_6 : Nat → Ticket 13 18 6
  | 0 => entry 487 c375_112_54 c362_94_48
  | 1 => entry 5541 c375_112_54 c362_94_48
  | _ => entry 14553 c432_136_64 c419_118_58
private def pr13_18_6i : List AQInterval := [⟨0, 299, 2, 1651270, 2756691, 159161313908, 156358602713, 0⟩, ⟨1, 304, 2, 2756692, 4611645, 0, 0, 0⟩, ⟨2, 338, 1, 4611646, 8400000, 1052751515339, 1050701673192, 0⟩]
private theorem pr13_18_6ok : Graded 13 18 6 :=
  ⟨3, pr13_18_6, pr13_18_6i, by decide +kernel⟩

private def pr14_18_6 : Nat → Ticket 14 18 6
  | 0 => entry 543 c431_112_54 c417_94_48
  | 1 => entry 6592 c431_112_54 c417_94_48
  | _ => entry 8931 c311_112_54 c297_94_48
private def pr14_18_6i : List AQInterval := [⟨0, 341, 2, 1782341, 3091613, 156287154938, 153302737954, 0⟩, ⟨1, 347, 2, 3091614, 5179723, 0, 0, 0⟩, ⟨2, 228, 0, 5179724, 8400000, 804003890982, 803736447706, 0⟩]
private theorem pr14_18_6ok : Graded 14 18 6 :=
  ⟨3, pr14_18_6, pr14_18_6i, by decide +kernel⟩

private def pr15_18_6 : Nat → Ticket 15 18 6
  | 0 => entry 487 c375_112_54 c360_94_48
  | 1 => entry 6088 c412_123_60 c397_105_54
  | _ => entry 9702 c432_136_64 c417_118_58
private def pr15_18_6i : List AQInterval := [⟨0, 302, 2, 1913412, 3100206, 114179157778, 111759399468, 0⟩, ⟨1, 334, 2, 3100207, 5047923, 158378889057, 155198114517, 0⟩, ⟨2, 343, 1, 5047924, 8400000, 1011448822850, 1009547901836, 0⟩]
private theorem pr15_18_6ok : Graded 15 18 6 :=
  ⟨3, pr15_18_6, pr15_18_6i, by decide +kernel⟩

private def pr16_18_6 : Nat → Ticket 16 18 6
  | 0 => entry 487 c375_112_54 c359_94_48
  | 1 => entry 6088 c412_123_60 c396_105_54
  | _ => entry 9702 c432_136_64 c416_118_58
private def pr16_18_6i : List AQInterval := [⟨0, 303, 2, 2044483, 3217702, 92990451554, 90733021082, 0⟩, ⟨1, 336, 2, 3217703, 5224049, 143534876160, 140547828005, 0⟩, ⟨2, 345, 1, 5224050, 8400000, 1040690143326, 1038071270431, 0⟩]
private theorem pr16_18_6ok : Graded 16 18 6 :=
  ⟨3, pr16_18_6, pr16_18_6i, by decide +kernel⟩

private def pr17_18_6 : Nat → Ticket 17 18 6
  | 0 => entry 487 c375_112_54 c358_94_48
  | 1 => entry 6088 c412_123_60 c395_105_54
  | _ => entry 9702 c432_136_64 c415_118_58
private def pr17_18_6i : List AQInterval := [⟨0, 305, 2, 2175554, 3404647, 75680221219, 73495655695, 0⟩, ⟨1, 338, 2, 3404648, 5461229, 102132626560, 99513557865, 0⟩, ⟨2, 347, 1, 5461230, 8400000, 971531331387, 969759726178, 0⟩]
private theorem pr17_18_6ok : Graded 17 18 6 :=
  ⟨3, pr17_18_6, pr17_18_6i, by decide +kernel⟩

private def pr18_18_6 : Nat → Ticket 18 18 6
  | 0 => entry 543 c431_112_54 c413_94_48
  | 1 => entry 6592 c431_112_54 c413_94_48
  | _ => entry 8931 c311_112_54 c293_94_48
private def pr18_18_6i : List AQInterval := [⟨0, 347, 2, 2306625, 3655830, 86686299633, 84266523341, 0⟩, ⟨1, 353, 2, 3655831, 5509358, 0, 0, 0⟩, ⟨2, 258, 1, 5509359, 8400000, 187352109673, 186652778116, 0⟩]
private theorem pr18_18_6ok : Graded 18 18 6 :=
  ⟨3, pr18_18_6, pr18_18_6i, by decide +kernel⟩

private def pr19_18_6 : Nat → Ticket 19 18 6
  | 0 => entry 487 c375_112_54 c356_94_48
  | 1 => entry 6088 c412_123_60 c393_105_54
  | _ => entry 9702 c432_136_64 c413_118_58
private def pr19_18_6i : List AQInterval := [⟨0, 308, 2, 2437696, 3681995, 41686023567, 39788889370, 0⟩, ⟨1, 341, 2, 3681996, 5757620, 52911919284, 50546968119, 0⟩, ⟨2, 349, 1, 5757621, 8400000, 984879216419, 982748917249, 0⟩]
private theorem pr19_18_6ok : Graded 19 18 6 :=
  ⟨3, pr19_18_6, pr19_18_6i, by decide +kernel⟩

private def pr20_18_6 : Nat → Ticket 20 18 6
  | 0 => entry 543 c431_112_54 c411_94_48
  | 1 => entry 6592 c431_112_54 c411_94_48
  | _ => entry 8931 c311_112_54 c291_94_48
private def pr20_18_6i : List AQInterval := [⟨0, 350, 2, 2568767, 3912384, 56339643036, 54146912421, 0⟩, ⟨1, 356, 2, 3912385, 5654619, 0, 0, 0⟩, ⟨2, 259, 1, 5654620, 8400000, 219696052940, 218985870163, 0⟩]
private theorem pr20_18_6ok : Graded 20 18 6 :=
  ⟨3, pr20_18_6, pr20_18_6i, by decide +kernel⟩

private def pr21_18_6 : Nat → Ticket 21 18 6
  | 0 => entry 594 c450_144_69 c429_126_63
  | 1 => entry 6088 c412_123_60 c391_105_54
  | _ => entry 10005 c450_136_64 c429_118_58
private def pr21_18_6i : List AQInterval := [⟨0, 381, 3, 2699838, 3381960, 0, 0, 0⟩, ⟨1, 335, 2, 3381961, 4974748, 133980776627, 130847326633, 0⟩, ⟨2, 384, 2, 4974749, 8400000, 90150460208, 86905925800, 0⟩]
private theorem pr21_18_6ok : Graded 21 18 6 :=
  ⟨3, pr21_18_6, pr21_18_6i, by decide +kernel⟩

private def pr22_18_6 : Nat → Ticket 22 18 6
  | 0 => entry 543 c431_112_54 c409_94_48
  | 1 => entry 6592 c431_112_54 c409_94_48
  | _ => entry 8931 c311_112_54 c289_94_48
private def pr22_18_6i : List AQInterval := [⟨0, 353, 2, 2830909, 4156870, 28077040816, 26080214767, 0⟩, ⟨1, 359, 2, 4156871, 5785025, 0, 0, 0⟩, ⟨2, 260, 1, 5785026, 8400000, 257352360385, 256287298981, 0⟩]
private theorem pr22_18_6ok : Graded 22 18 6 :=
  ⟨3, pr22_18_6, pr22_18_6i, by decide +kernel⟩

private def pr23_18_6 : Nat → Ticket 23 18 6
  | 0 => entry 457 c345_112_54 c322_94_48
  | 1 => entry 6284 c395_123_60 c372_105_54
  | _ => entry 7114 c450_136_64 c427_118_58
private def pr23_18_6i : List AQInterval := [⟨0, 291, 2, 2961980, 3844642, 0, 0, 0⟩, ⟨1, 327, 2, 3844643, 5477539, 20229824331, 18104329015, 0⟩, ⟨2, 392, 2, 5477540, 8400000, 13404668351, 10402873936, 0⟩]
private theorem pr23_18_6ok : Graded 23 18 6 :=
  ⟨3, pr23_18_6, pr23_18_6i, by decide +kernel⟩

private def pr24_18_6 : Nat → Ticket 24 18 6
  | 0 => entry 457 c345_112_54 c321_94_48
  | 1 => entry 4761 c395_123_60 c371_105_54
  | _ => entry 9390 c450_136_64 c426_118_58
private def pr24_18_6i : List AQInterval := [⟨0, 292, 2, 3093051, 3919857, 0, 0, 0⟩, ⟨1, 330, 2, 3919858, 5360280, 22540822105, 20369910300, 0⟩, ⟨2, 387, 2, 5360281, 8400000, 0, 0, 0⟩]
private theorem pr24_18_6ok : Graded 24 18 6 :=
  ⟨3, pr24_18_6, pr24_18_6i, by decide +kernel⟩

private def pr25_18_6 : Nat → Ticket 25 18 6
  | 0 => entry 535 c412_123_60 c387_105_54
  | 1 => entry 6088 c412_123_60 c387_105_54
  | _ => entry 9702 c432_136_64 c407_118_58
private def pr25_18_6i : List AQInterval := [⟨0, 342, 2, 3224122, 3932781, 254814616133, 245546862801, 0⟩, ⟨1, 341, 2, 3932782, 5582600, 33234481748, 30997030912, 0⟩, ⟨2, 378, 2, 5582601, 8400000, 0, 0, 0⟩]
private theorem pr25_18_6ok : Graded 25 18 6 :=
  ⟨3, pr25_18_6, pr25_18_6i, by decide +kernel⟩

private def pr26_18_6 : Nat → Ticket 26 18 6
  | 0 => entry 540 c417_123_60 c391_105_54
  | 1 => entry 6548 c417_123_60 c391_105_54
  | _ => entry 11408 c417_123_60 c391_105_54
private def pr26_18_6i : List AQInterval := [⟨0, 348, 2, 3355193, 4292208, 213240032786, 208156291900, 0⟩, ⟨1, 348, 2, 4292209, 6034043, 0, 0, 0⟩, ⟨2, 369, 2, 6034044, 8400000, 0, 0, 0⟩]
private theorem pr26_18_6ok : Graded 26 18 6 :=
  ⟨3, pr26_18_6, pr26_18_6i, by decide +kernel⟩

private def pr27_18_6 : Nat → Ticket 27 18 6
  | 0 => entry 535 c412_123_60 c385_105_54
  | 1 => entry 6351 c435_123_60 c408_105_54
  | _ => entry 9702 c432_136_64 c405_118_58
private def pr27_18_6i : List AQInterval := [⟨0, 346, 2, 3486264, 4497481, 172341099126, 168148457382, 0⟩, ⟨1, 365, 2, 4497482, 6362385, 0, 0, 0⟩, ⟨2, 388, 2, 6362386, 8400000, 0, 0, 0⟩]
private theorem pr27_18_6ok : Graded 27 18 6 :=
  ⟨3, pr27_18_6, pr27_18_6i, by decide +kernel⟩

private def pr28_18_6 : Nat → Ticket 28 18 6
  | 0 => entry 558 c435_123_60 c407_105_54
  | 1 => entry 6351 c435_123_60 c407_105_54
  | _ => entry 9702 c432_136_64 c404_118_58
private def pr28_18_6i : List AQInterval := [⟨0, 365, 2, 3617335, 4710504, 190131998116, 185647558407, 0⟩, ⟨1, 368, 2, 4710505, 6571331, 0, 0, 0⟩, ⟨2, 390, 2, 6571332, 8400000, 0, 0, 0⟩]
private theorem pr28_18_6ok : Graded 28 18 6 :=
  ⟨3, pr28_18_6, pr28_18_6i, by decide +kernel⟩

private def pr29_18_6 : Nat → Ticket 29 18 6
  | 0 => entry 560 c437_123_60 c408_105_54
  | 1 => entry 6801 c437_123_60 c408_105_54
  | _ => entry 9820 c342_123_60 c313_105_54
private def pr29_18_6i : List AQInterval := [⟨0, 367, 2, 3748406, 4828451, 158773502324, 154900959037, 0⟩, ⟨1, 369, 2, 4828452, 6602960, 0, 0, 0⟩, ⟨2, 284, 1, 6602961, 8400000, 385685020839, 383750532937, 0⟩]
private theorem pr29_18_6ok : Graded 29 18 6 :=
  ⟨3, pr29_18_6, pr29_18_6i, by decide +kernel⟩

private def pr30_18_6 : Nat → Ticket 30 18 6
  | 0 => entry 558 c435_123_60 c405_105_54
  | 1 => entry 6670 c450_136_64 c420_118_58
  | _ => entry 14553 c432_136_64 c402_118_58
private def pr30_18_6i : List AQInterval := [⟨0, 368, 2, 3879477, 5046890, 135750481116, 132395109427, 0⟩, ⟨1, 383, 2, 5046891, 7106601, 176702867267, 172370371272, 0⟩, ⟨2, 351, 1, 7106602, 8400000, 807540262950, 805214800822, 0⟩]
private theorem pr30_18_6ok : Graded 30 18 6 :=
  ⟨3, pr30_18_6, pr30_18_6i, by decide +kernel⟩

private def pr31_18_6 : Nat → Ticket 31 18 6
  | 0 => entry 535 c412_123_60 c381_105_54
  | 1 => entry 6670 c450_136_64 c419_118_58
  | _ => entry 10144 c450_144_69 c419_126_63
private def pr31_18_6i : List AQInterval := [⟨0, 352, 2, 4010548, 5131095, 71491754295, 68804223673, 0⟩, ⟨1, 384, 2, 5131096, 7184791, 162753613308, 158806570443, 0⟩, ⟨2, 411, 2, 7184792, 8400000, 0, 0, 0⟩]
private theorem pr31_18_6ok : Graded 31 18 6 :=
  ⟨3, pr31_18_6, pr31_18_6i, by decide +kernel⟩

private def pr32_18_6 : Nat → Ticket 32 18 6
  | 0 => entry 560 c437_123_60 c405_105_54
  | 1 => entry 6801 c437_123_60 c405_105_54
  | _ => entry 9820 c342_123_60 c310_105_54
private def pr32_18_6i : List AQInterval := [⟨0, 372, 2, 4141619, 5306091, 92198728268, 89368086749, 0⟩, ⟨1, 375, 2, 5306092, 6944821, 0, 0, 0⟩, ⟨2, 286, 1, 6944822, 8400000, 362035579903, 360031228093, 0⟩]
private theorem pr32_18_6ok : Graded 32 18 6 :=
  ⟨3, pr32_18_6, pr32_18_6i, by decide +kernel⟩

private def pr33_18_6 : Nat → Ticket 33 18 6
  | 0 => entry 518 c395_123_60 c362_105_54
  | 1 => entry 5390 c450_136_64 c417_118_58
  | _ => entry 7114 c450_136_64 c417_118_58
private def pr33_18_6i : List AQInterval := [⟨0, 342, 2, 4272690, 5289785, 12550213953, 10436376326, 0⟩, ⟨1, 386, 2, 5289786, 7037032, 138076529462, 134354188168, 0⟩, ⟨2, 409, 2, 7037033, 8400000, 0, 0, 0⟩]
private theorem pr33_18_6ok : Graded 33 18 6 :=
  ⟨3, pr33_18_6, pr33_18_6i, by decide +kernel⟩

private def pr34_18_6 : Nat → Ticket 34 18 6
  | 0 => entry 518 c395_123_60 c361_105_54
  | 1 => entry 5390 c450_136_64 c416_118_58
  | _ => entry 7114 c450_136_64 c416_118_58
private def pr34_18_6i : List AQInterval := [⟨0, 344, 2, 4403761, 5450598, 0, 0, 0⟩, ⟨1, 388, 2, 5450599, 7249943, 98862160345, 95359271225, 0⟩, ⟨2, 412, 2, 7249944, 8400000, 0, 0, 0⟩]
private theorem pr34_18_6ok : Graded 34 18 6 :=
  ⟨3, pr34_18_6, pr34_18_6i, by decide +kernel⟩

private def pr35_18_6 : Nat → Ticket 35 18 6
  | 0 => entry 518 c395_123_60 c360_105_54
  | 1 => entry 5390 c450_136_64 c415_118_58
  | _ => entry 7114 c450_136_64 c415_118_58
private def pr35_18_6i : List AQInterval := [⟨0, 345, 2, 4534832, 5523217, 0, 0, 0⟩, ⟨1, 388, 2, 5523218, 7252479, 78110748832, 74877332301, 0⟩, ⟨2, 412, 2, 7252480, 8400000, 0, 0, 0⟩]
private theorem pr35_18_6ok : Graded 35 18 6 :=
  ⟨3, pr35_18_6, pr35_18_6i, by decide +kernel⟩

private def pr36_18_6 : Nat → Ticket 36 18 6
  | 0 => entry 573 c450_123_60 c414_105_54
  | 1 => entry 5270 c450_123_60 c414_105_54
  | _ => entry 11408 c417_123_60 c381_105_54
private def pr36_18_6i : List AQInterval := [⟨0, 388, 2, 4665903, 5817528, 49615478728, 46880771988, 0⟩, ⟨1, 393, 2, 5817529, 7127588, 0, 0, 0⟩, ⟨2, 380, 2, 7127589, 8400000, 0, 0, 0⟩]
private theorem pr36_18_6ok : Graded 36 18 6 :=
  ⟨3, pr36_18_6, pr36_18_6i, by decide +kernel⟩

private def pr37_18_6 : Nat → Ticket 37 18 6
  | 0 => entry 518 c395_123_60 c358_105_54
  | 1 => entry 5390 c450_136_64 c413_118_58
  | _ => entry 7114 c450_136_64 c413_118_58
private def pr37_18_6i : List AQInterval := [⟨0, 348, 2, 4796974, 5719575, 0, 0, 0⟩, ⟨1, 390, 2, 5719576, 7421663, 40774431882, 37547909509, 0⟩, ⟨2, 413, 2, 7421664, 8400000, 0, 0, 0⟩]
private theorem pr37_18_6ok : Graded 37 18 6 :=
  ⟨3, pr37_18_6, pr37_18_6i, by decide +kernel⟩

private def pr38_18_6 : Nat → Ticket 38 18 6
  | 0 => entry 558 c435_123_60 c397_105_54
  | 1 => entry 6763 c450_144_69 c412_126_63
  | _ => entry 14553 c432_136_64 c394_118_58
private def pr38_18_6i : List AQInterval := [⟨0, 380, 2, 4928045, 6055388, 0, 0, 0⟩, ⟨1, 394, 2, 6055389, 8172679, 85770564121, 82186125890, 0⟩, ⟨2, 357, 1, 8172680, 8400000, 756205185046, 751596888036, 0⟩]
private theorem pr38_18_6ok : Graded 38 18 6 :=
  ⟨3, pr38_18_6, pr38_18_6i, by decide +kernel⟩

private def pr39_18_6 : Nat → Ticket 39 18 6
  | 0 => entry 558 c435_123_60 c396_105_54
  | 1 => entry 6763 c450_144_69 c411_126_63
  | _ => entry 9702 c432_136_64 c393_118_58
private def pr39_18_6i : List AQInterval := [⟨0, 381, 2, 5059116, 6115119, 0, 0, 0⟩, ⟨1, 394, 2, 6115120, 8167882, 68540386609, 64938807267, 0⟩, ⟨2, 408, 2, 8167883, 8400000, 0, 0, 0⟩]
private theorem pr39_18_6ok : Graded 39 18 6 :=
  ⟨3, pr39_18_6, pr39_18_6i, by decide +kernel⟩

private def pr40_18_6 : Nat → Ticket 40 18 6
  | 0 => entry 535 c412_123_60 c372_105_54
  | 1 => entry 6763 c450_144_69 c410_126_63
  | _ => entry 10144 c450_144_69 c410_126_63
private def pr40_18_6i : List AQInterval := [⟨0, 366, 2, 5190187, 6129227, 0, 0, 0⟩, ⟨1, 394, 2, 6129228, 8112163, 79431782688, 75820618130, 0⟩, ⟨2, 421, 2, 8112164, 8400000, 0, 0, 0⟩]
private theorem pr40_18_6ok : Graded 40 18 6 :=
  ⟨3, pr40_18_6, pr40_18_6i, by decide +kernel⟩

private def pr41_18_6 : Nat → Ticket 41 18 6
  | 0 => entry 518 c395_123_60 c354_105_54
  | 1 => entry 4084 c450_136_64 c409_118_58
  | _ => entry 5390 c450_136_64 c409_118_58
private def pr41_18_6i : List AQInterval := [⟨0, 354, 2, 5321258, 6032852, 0, 0, 0⟩, ⟨1, 394, 2, 6032853, 7381940, 2828309129, 0, 0⟩, ⟨2, 413, 2, 7381941, 8400000, 0, 0, 0⟩]
private theorem pr41_18_6ok : Graded 41 18 6 :=
  ⟨3, pr41_18_6, pr41_18_6i, by decide +kernel⟩

private def pr42_18_6 : Nat → Ticket 42 18 6
  | 0 => entry 578 c450_128_63 c408_110_57
  | 1 => entry 6815 c434_128_63 c392_110_57
  | _ => entry 8995 c434_128_63 c392_110_57
private def pr42_18_6i : List AQInterval := [⟨0, 396, 2, 5452329, 6514375, 18903686173, 16091653565, 0⟩, ⟨1, 386, 2, 6514376, 7676888, 0, 0, 0⟩, ⟨2, 401, 2, 7676889, 8400000, 0, 0, 0⟩]
private theorem pr42_18_6ok : Graded 42 18 6 :=
  ⟨3, pr42_18_6, pr42_18_6i, by decide +kernel⟩

private def pr43_18_6 : Nat → Ticket 43 18 6
  | 0 => entry 568 c432_136_64 c389_118_58
  | _ => entry 6763 c450_144_69 c407_126_63
private def pr43_18_6i : List AQInterval := [⟨0, 384, 2, 5583400, 6562733, 130582238469, 126421601037, 0⟩, ⟨1, 399, 2, 6562734, 8400000, 0, 0, 0⟩]
private theorem pr43_18_6ok : Graded 43 18 6 :=
  ⟨2, pr43_18_6, pr43_18_6i, by decide +kernel⟩

private def pr44_18_6 : Nat → Ticket 44 18 6
  | 0 => entry 586 c450_136_64 c406_118_58
  | _ => entry 4509 c450_144_69 c406_126_63
private def pr44_18_6i : List AQInterval := [⟨0, 399, 2, 5714471, 6701639, 166588564805, 160891529364, 0⟩, ⟨1, 404, 2, 6701640, 8400000, 0, 0, 0⟩]
private theorem pr44_18_6ok : Graded 44 18 6 :=
  ⟨2, pr44_18_6, pr44_18_6i, by decide +kernel⟩

private def pr45_18_6 : Nat → Ticket 45 18 6
  | 0 => entry 586 c450_136_64 c405_118_58
  | _ => entry 4139 c450_144_69 c405_126_63
private def pr45_18_6i : List AQInterval := [⟨0, 401, 2, 5845542, 6898834, 136500644518, 131917234807, 0⟩, ⟨1, 406, 2, 6898835, 8400000, 0, 0, 0⟩]
private theorem pr45_18_6ok : Graded 45 18 6 :=
  ⟨2, pr45_18_6, pr45_18_6i, by decide +kernel⟩

private def pr46_18_6 : Nat → Ticket 46 18 6
  | 0 => entry 586 c450_136_64 c404_118_58
  | _ => entry 3136 c450_144_69 c404_126_63
private def pr46_18_6i : List AQInterval := [⟨0, 402, 2, 5976613, 7031468, 100058656283, 96284093398, 0⟩, ⟨1, 409, 2, 7031469, 8400000, 0, 0, 0⟩]
private theorem pr46_18_6ok : Graded 46 18 6 :=
  ⟨2, pr46_18_6, pr46_18_6i, by decide +kernel⟩

private def pr47_18_6 : Nat → Ticket 47 18 6
  | 0 => entry 578 c442_136_64 c395_118_58
  | _ => entry 6878 c430_136_64 c383_118_58
private def pr47_18_6i : List AQInterval := [⟨0, 398, 2, 6107684, 7214234, 45905265738, 42734734988, 0⟩, ⟨1, 391, 2, 7214235, 8400000, 0, 0, 0⟩]
private theorem pr47_18_6ok : Graded 47 18 6 :=
  ⟨2, pr47_18_6, pr47_18_6i, by decide +kernel⟩

private def pr48_18_6 : Nat → Ticket 48 18 6
  | 0 => entry 586 c450_136_64 c402_118_58
  | _ => entry 4084 c450_136_64 c402_118_58
private def pr48_18_6i : List AQInterval := [⟨0, 405, 2, 6238755, 7318323, 44622148283, 41414196396, 0⟩, ⟨1, 411, 2, 7318324, 8400000, 0, 0, 0⟩]
private theorem pr48_18_6ok : Graded 48 18 6 :=
  ⟨2, pr48_18_6, pr48_18_6i, by decide +kernel⟩

private def pr49_18_6 : Nat → Ticket 49 18 6
  | 0 => entry 589 c445_144_69 c396_126_63
  | _ => entry 3883 c413_144_69 c364_126_63
private def pr49_18_6i : List AQInterval := [⟨0, 403, 2, 6369826, 7427801, 143384768625, 138319554565, 0⟩, ⟨1, 385, 2, 7427802, 8400000, 0, 0, 0⟩]
private theorem pr49_18_6ok : Graded 49 18 6 :=
  ⟨2, pr49_18_6, pr49_18_6i, by decide +kernel⟩

private def pr50_18_6 : Nat → Ticket 50 18 6
  | 0 => entry 594 c450_144_69 c400_126_63
  | _ => entry 6607 c400_144_69 c350_126_63
private def pr50_18_6i : List AQInterval := [⟨0, 408, 2, 6500897, 7586742, 122476253648, 117539113485, 0⟩, ⟨1, 373, 2, 7586743, 8400000, 0, 0, 0⟩]
private theorem pr50_18_6ok : Graded 50 18 6 :=
  ⟨2, pr50_18_6, pr50_18_6i, by decide +kernel⟩

private def pr51_18_6 : Nat → Ticket 51 18 6
  | 0 => entry 583 c439_144_69 c388_126_63
  | _ => entry 4509 c450_144_69 c399_126_63
private def pr51_18_6i : List AQInterval := [⟨0, 402, 2, 6631968, 7784348, 47003875604, 43508353807, 0⟩, ⟨1, 417, 2, 7784349, 8400000, 0, 0, 0⟩]
private theorem pr51_18_6ok : Graded 51 18 6 :=
  ⟨2, pr51_18_6, pr51_18_6i, by decide +kernel⟩

private def pr52_18_6 : Nat → Ticket 52 18 6
  | 0 => entry 594 c450_144_69 c398_126_63
  | _ => entry 4312 c432_136_64 c380_118_58
private def pr52_18_6i : List AQInterval := [⟨0, 411, 2, 6763039, 7903094, 50544193008, 46966465386, 0⟩, ⟨1, 405, 2, 7903095, 8400000, 0, 0, 0⟩]
private theorem pr52_18_6ok : Graded 52 18 6 :=
  ⟨2, pr52_18_6, pr52_18_6i, by decide +kernel⟩

private def pr53_18_6 : Nat → Ticket 53 18 6
  | 0 => entry 594 c450_144_69 c397_126_63
  | _ => entry 3006 c450_144_69 c397_126_63
private def pr53_18_6i : List AQInterval := [⟨0, 413, 2, 6894110, 8078419, 22817238954, 19493680072, 0⟩, ⟨1, 421, 2, 8078420, 8400000, 0, 0, 0⟩]
private theorem pr53_18_6ok : Graded 53 18 6 :=
  ⟨2, pr53_18_6, pr53_18_6i, by decide +kernel⟩

private def pr54_18_6 : Nat → Ticket 54 18 6
  | 0 => entry 594 c450_144_69 c396_126_63
  | _ => entry 3006 c450_144_69 c396_126_63
private def pr54_18_6i : List AQInterval := [⟨0, 414, 2, 7025181, 8170467, 0, 0, 0⟩, ⟨1, 422, 2, 8170468, 8400000, 0, 0, 0⟩]
private theorem pr54_18_6ok : Graded 54 18 6 :=
  ⟨2, pr54_18_6, pr54_18_6i, by decide +kernel⟩

private def pr55_18_6 : Nat → Ticket 55 18 6
  | 0 => entry 586 c450_136_64 c395_118_58
  | _ => entry 4084 c450_136_64 c395_118_58
private def pr55_18_6i : List AQInterval := [⟨0, 415, 2, 7156252, 7955508, 0, 0, 0⟩, ⟨1, 416, 2, 7955509, 8400000, 0, 0, 0⟩]
private theorem pr55_18_6ok : Graded 55 18 6 :=
  ⟨2, pr55_18_6, pr55_18_6i, by decide +kernel⟩

private def pr56_18_6 : Nat → Ticket 56 18 6
  | 0 => entry 586 c450_136_64 c394_118_58
  | _ => entry 4084 c450_136_64 c394_118_58
private def pr56_18_6i : List AQInterval := [⟨0, 417, 2, 7287323, 8037714, 0, 0, 0⟩, ⟨1, 417, 2, 8037715, 8400000, 0, 0, 0⟩]
private theorem pr56_18_6ok : Graded 56 18 6 :=
  ⟨2, pr56_18_6, pr56_18_6i, by decide +kernel⟩

private def pr57_18_6 : Nat → Ticket 57 18 6
  | _ => entry 594 c450_144_69 c393_126_63
private def pr57_18_6i : List AQInterval := [⟨0, 418, 2, 7418394, 8400000, 0, 0, 0⟩]
private theorem pr57_18_6ok : Graded 57 18 6 :=
  ⟨1, pr57_18_6, pr57_18_6i, by decide +kernel⟩

private def pr58_18_6 : Nat → Ticket 58 18 6
  | _ => entry 594 c450_144_69 c392_126_63
private def pr58_18_6i : List AQInterval := [⟨0, 418, 2, 7549465, 8400000, 0, 0, 0⟩]
private theorem pr58_18_6ok : Graded 58 18 6 :=
  ⟨1, pr58_18_6, pr58_18_6i, by decide +kernel⟩

private def pr59_18_6 : Nat → Ticket 59 18 6
  | _ => entry 594 c450_144_69 c391_126_63
private def pr59_18_6i : List AQInterval := [⟨0, 418, 2, 7680536, 8400000, 0, 0, 0⟩]
private theorem pr59_18_6ok : Graded 59 18 6 :=
  ⟨1, pr59_18_6, pr59_18_6i, by decide +kernel⟩

private def pr60_18_6 : Nat → Ticket 60 18 6
  | _ => entry 594 c450_144_69 c390_126_63
private def pr60_18_6i : List AQInterval := [⟨0, 418, 2, 7811607, 8400000, 0, 0, 0⟩]
private theorem pr60_18_6ok : Graded 60 18 6 :=
  ⟨1, pr60_18_6, pr60_18_6i, by decide +kernel⟩

theorem group_18_6 (d : Nat) (h1 : 12 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 18 6) : Graded d 18 6 := by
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
  | 12 => exact pr12_18_6ok
  | 13 => exact pr13_18_6ok
  | 14 => exact pr14_18_6ok
  | 15 => exact pr15_18_6ok
  | 16 => exact pr16_18_6ok
  | 17 => exact pr17_18_6ok
  | 18 => exact pr18_18_6ok
  | 19 => exact pr19_18_6ok
  | 20 => exact pr20_18_6ok
  | 21 => exact pr21_18_6ok
  | 22 => exact pr22_18_6ok
  | 23 => exact pr23_18_6ok
  | 24 => exact pr24_18_6ok
  | 25 => exact pr25_18_6ok
  | 26 => exact pr26_18_6ok
  | 27 => exact pr27_18_6ok
  | 28 => exact pr28_18_6ok
  | 29 => exact pr29_18_6ok
  | 30 => exact pr30_18_6ok
  | 31 => exact pr31_18_6ok
  | 32 => exact pr32_18_6ok
  | 33 => exact pr33_18_6ok
  | 34 => exact pr34_18_6ok
  | 35 => exact pr35_18_6ok
  | 36 => exact pr36_18_6ok
  | 37 => exact pr37_18_6ok
  | 38 => exact pr38_18_6ok
  | 39 => exact pr39_18_6ok
  | 40 => exact pr40_18_6ok
  | 41 => exact pr41_18_6ok
  | 42 => exact pr42_18_6ok
  | 43 => exact pr43_18_6ok
  | 44 => exact pr44_18_6ok
  | 45 => exact pr45_18_6ok
  | 46 => exact pr46_18_6ok
  | 47 => exact pr47_18_6ok
  | 48 => exact pr48_18_6ok
  | 49 => exact pr49_18_6ok
  | 50 => exact pr50_18_6ok
  | 51 => exact pr51_18_6ok
  | 52 => exact pr52_18_6ok
  | 53 => exact pr53_18_6ok
  | 54 => exact pr54_18_6ok
  | 55 => exact pr55_18_6ok
  | 56 => exact pr56_18_6ok
  | 57 => exact pr57_18_6ok
  | 58 => exact pr58_18_6ok
  | 59 => exact pr59_18_6ok
  | 60 => exact pr60_18_6ok
  | _ + 61 => omega

end
end Koala7049
