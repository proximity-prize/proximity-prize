import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R23
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr7_13_6 : Nat → Ticket 7 13 6
  | 0 => entry 573 c450_123_60 c443_110_54
  | 1 => entry 5270 c450_123_60 c443_110_54
  | 2 => entry 6956 c450_123_60 c443_110_54
  | _ => entry 7440 c342_123_60 c335_110_54
private def pr7_13_6i : List AQInterval := [⟨0, 356, 4, 882324, 1592632, 0, 0, 0⟩, ⟨1, 362, 4, 1592633, 2181994, 0, 0, 0⟩, ⟨2, 364, 3, 2181995, 3662780, 233873695873, 231393879523, 0⟩, ⟨3, 251, 0, 3662781, 8400000, 0, 0, 0⟩]
private theorem pr7_13_6ok : Graded 7 13 6 :=
  ⟨4, pr7_13_6, pr7_13_6i, by decide +kernel⟩

private def pr8_13_6 : Nat → Ticket 8 13 6
  | 0 => entry 573 c450_123_60 c442_110_54
  | 1 => entry 5270 c450_123_60 c442_110_54
  | 2 => entry 6801 c437_123_60 c429_110_54
  | _ => entry 7440 c342_123_60 c334_110_54
private def pr8_13_6i : List AQInterval := [⟨0, 359, 4, 1013395, 1699741, 0, 0, 0⟩, ⟨1, 364, 4, 1699742, 2225013, 0, 0, 0⟩, ⟨2, 354, 3, 2225014, 3624422, 179109448129, 176769904219, 0⟩, ⟨3, 252, 0, 3624423, 8400000, 1303911600000, 1303468270056, 0⟩]
private theorem pr8_13_6ok : Graded 8 13 6 :=
  ⟨4, pr8_13_6, pr8_13_6i, by decide +kernel⟩

private def pr9_13_6 : Nat → Ticket 9 13 6
  | 0 => entry 543 c431_112_54 c422_99_48
  | 1 => entry 4994 c431_112_54 c422_99_48
  | 2 => entry 9340 c330_112_54 c321_99_48
  | 3 => entry 11788 c311_112_54 c302_99_48
  | _ => entry 9840 c330_112_54 c321_99_48
private def pr9_13_6i : List AQInterval := [⟨0, 343, 3, 1144466, 1909383, 260652370230, 258502510518, 0⟩, ⟨1, 345, 3, 1909384, 2968739, 45406684395, 43501126923, 0⟩, ⟨4, 270, 2, 2968740, 5696682, 266963548521, 265952748003, 0⟩, ⟨3, 228, 0, 5696683, 8400000, 0, 0, 0⟩]
private theorem pr9_13_6ok : Graded 9 13 6 :=
  ⟨5, pr9_13_6, pr9_13_6i, by decide +kernel⟩

private def pr10_13_6 : Nat → Ticket 10 13 6
  | 0 => entry 578 c450_128_63 c440_115_57
  | 1 => entry 4024 c450_128_63 c440_115_57
  | 2 => entry 7010 c450_128_63 c440_115_57
  | 3 => entry 7751 c356_128_63 c346_115_57
  | _ => entry 7210 c450_128_63 c440_115_57
private def pr10_13_6i : List AQInterval := [⟨0, 365, 4, 1275537, 1950272, 0, 0, 0⟩, ⟨1, 372, 4, 1950273, 2481846, 0, 0, 0⟩, ⟨4, 367, 3, 2481847, 3869842, 284779181312, 282110623584, 0⟩, ⟨3, 261, 0, 3869843, 8400000, 1467483350000, 1466984405661, 0⟩]
private theorem pr10_13_6ok : Graded 10 13 6 :=
  ⟨5, pr10_13_6, pr10_13_6i, by decide +kernel⟩

private def pr11_13_6 : Nat → Ticket 11 13 6
  | 0 => entry 543 c431_112_54 c420_99_48
  | 1 => entry 4994 c431_112_54 c420_99_48
  | 2 => entry 9340 c330_112_54 c319_99_48
  | 3 => entry 15560 c311_112_54 c300_99_48
  | _ => entry 9540 c330_112_54 c319_99_48
private def pr11_13_6i : List AQInterval := [⟨0, 346, 3, 1406608, 2210464, 182345728636, 180269159595, 0⟩, ⟨1, 350, 3, 2210465, 3245356, 0, 0, 0⟩, ⟨4, 273, 2, 3245357, 6008828, 204408917766, 203434762584, 0⟩, ⟨3, 228, 0, 6008829, 8400000, 0, 0, 0⟩]
private theorem pr11_13_6ok : Graded 11 13 6 :=
  ⟨5, pr11_13_6, pr11_13_6i, by decide +kernel⟩

private def pr12_13_6 : Nat → Ticket 12 13 6
  | 0 => entry 543 c431_112_54 c419_99_48
  | 1 => entry 4994 c431_112_54 c419_99_48
  | 2 => entry 9340 c330_112_54 c318_99_48
  | 3 => entry 11788 c311_112_54 c299_99_48
  | _ => entry 9840 c330_112_54 c318_99_48
private def pr12_13_6i : List AQInterval := [⟨0, 348, 3, 1537679, 2343785, 157320588370, 155260306146, 0⟩, ⟨1, 352, 3, 2343786, 3343470, 0, 0, 0⟩, ⟨4, 274, 2, 3343471, 6058657, 207273561341, 206293298603, 0⟩, ⟨3, 228, 0, 6058658, 8400000, 0, 0, 0⟩]
private theorem pr12_13_6ok : Graded 12 13 6 :=
  ⟨5, pr12_13_6, pr12_13_6i, by decide +kernel⟩

private def pr13_13_6 : Nat → Ticket 13 13 6
  | 0 => entry 543 c431_112_54 c418_99_48
  | 1 => entry 4994 c431_112_54 c418_99_48
  | 2 => entry 9340 c330_112_54 c317_99_48
  | 3 => entry 15560 c311_112_54 c298_99_48
  | _ => entry 9840 c330_112_54 c317_99_48
private def pr13_13_6i : List AQInterval := [⟨0, 350, 3, 1668750, 2469663, 132295448105, 130251452697, 0⟩, ⟨1, 355, 3, 2469664, 3495243, 0, 0, 0⟩, ⟨4, 276, 2, 3495244, 6265512, 189310161341, 188336006159, 0⟩, ⟨3, 228, 0, 6265513, 8400000, 0, 0, 0⟩]
private theorem pr13_13_6ok : Graded 13 13 6 :=
  ⟨5, pr13_13_6, pr13_13_6i, by decide +kernel⟩

private def pr14_13_6 : Nat → Ticket 14 13 6
  | 0 => entry 543 c431_112_54 c417_99_48
  | 1 => entry 6197 c398_112_54 c384_99_48
  | 2 => entry 9684 c346_112_54 c332_99_48
  | 3 => entry 15560 c311_112_54 c297_99_48
  | _ => entry 10184 c346_112_54 c332_99_48
private def pr14_13_6i : List AQInterval := [⟨0, 353, 3, 1799821, 2645521, 108344248105, 106308396105, 0⟩, ⟨1, 332, 3, 2645522, 3647650, 0, 0, 0⟩, ⟨4, 289, 2, 3647651, 6582770, 177108902641, 176091994567, 0⟩, ⟨3, 228, 0, 6582771, 8400000, 0, 0, 0⟩]
private theorem pr14_13_6ok : Graded 14 13 6 :=
  ⟨5, pr14_13_6, pr14_13_6i, by decide +kernel⟩

private def pr15_13_6 : Nat → Ticket 15 13 6
  | 0 => entry 543 c431_112_54 c416_99_48
  | 1 => entry 4994 c431_112_54 c416_99_48
  | 2 => entry 9340 c330_112_54 c315_99_48
  | 3 => entry 11788 c311_112_54 c296_99_48
  | _ => entry 9840 c330_112_54 c315_99_48
private def pr15_13_6i : List AQInterval := [⟨0, 355, 3, 1930892, 2761327, 83319107840, 81299542656, 0⟩, ⟨1, 360, 3, 2761328, 3717071, 0, 0, 0⟩, ⟨4, 278, 2, 3717072, 6460238, 147675224200, 146725499242, 0⟩, ⟨3, 228, 0, 6460239, 8400000, 0, 0, 0⟩]
private theorem pr15_13_6ok : Graded 15 13 6 :=
  ⟨5, pr15_13_6, pr15_13_6i, by decide +kernel⟩

private def pr16_13_6 : Nat → Ticket 16 13 6
  | 0 => entry 543 c431_112_54 c415_99_48
  | 1 => entry 4994 c431_112_54 c415_99_48
  | 2 => entry 9340 c330_112_54 c314_99_48
  | 3 => entry 11788 c311_112_54 c295_99_48
  | _ => entry 9540 c330_112_54 c314_99_48
private def pr16_13_6i : List AQInterval := [⟨0, 357, 3, 2061963, 2872754, 58293967576, 56290689208, 0⟩, ⟨1, 361, 3, 2872755, 3743197, 0, 0, 0⟩, ⟨4, 278, 2, 3743198, 6369751, 147675224200, 146725499242, 0⟩, ⟨3, 228, 0, 6369752, 8400000, 0, 0, 0⟩]
private theorem pr16_13_6ok : Graded 16 13 6 :=
  ⟨5, pr16_13_6, pr16_13_6i, by decide +kernel⟩

private def pr17_13_6 : Nat → Ticket 17 13 6
  | 0 => entry 543 c431_112_54 c414_99_48
  | 1 => entry 4994 c431_112_54 c414_99_48
  | 2 => entry 8931 c311_112_54 c294_99_48
  | _ => entry 11788 c311_112_54 c294_99_48
private def pr17_13_6i : List AQInterval := [⟨0, 359, 3, 2193034, 2983814, 60441848105, 58422282921, 0⟩, ⟨1, 363, 3, 2983815, 3816727, 0, 0, 0⟩, ⟨3, 265, 2, 3816728, 6268490, 185773471043, 184848221053, 0⟩, ⟨3, 228, 0, 6268491, 8400000, 0, 0, 0⟩]
private theorem pr17_13_6ok : Graded 17 13 6 :=
  ⟨4, pr17_13_6, pr17_13_6i, by decide +kernel⟩

private def pr18_13_6 : Nat → Ticket 18 13 6
  | 0 => entry 543 c431_112_54 c413_99_48
  | 1 => entry 4994 c431_112_54 c413_99_48
  | 2 => entry 7337 c346_112_54 c328_99_48
  | 3 => entry 11788 c311_112_54 c293_99_48
  | _ => entry 7537 c346_112_54 c328_99_48
private def pr18_13_6i : List AQInterval := [⟨0, 361, 3, 2324105, 3089890, 35416707840, 33413429472, 0⟩, ⟨1, 365, 3, 3089891, 3885780, 0, 0, 0⟩, ⟨4, 292, 2, 3885781, 5917726, 209028920360, 207975366950, 0⟩, ⟨3, 228, 0, 5917727, 8400000, 0, 0, 0⟩]
private theorem pr18_13_6ok : Graded 18 13 6 :=
  ⟨5, pr18_13_6, pr18_13_6i, by decide +kernel⟩

private def pr19_13_6 : Nat → Ticket 19 13 6
  | 0 => entry 543 c431_112_54 c412_99_48
  | 1 => entry 4994 c431_112_54 c412_99_48
  | 2 => entry 7076 c330_112_54 c311_99_48
  | 3 => entry 11788 c311_112_54 c292_99_48
  | _ => entry 7276 c330_112_54 c311_99_48
private def pr19_13_6i : List AQInterval := [⟨0, 364, 3, 2455176, 3243035, 11465507840, 9470372880, 0⟩, ⟨1, 367, 3, 3243036, 3949102, 0, 0, 0⟩, ⟨4, 281, 2, 3949103, 5932426, 156271504926, 155303457300, 0⟩, ⟨3, 228, 0, 5932427, 8400000, 0, 0, 0⟩]
private theorem pr19_13_6ok : Graded 19 13 6 :=
  ⟨5, pr19_13_6, pr19_13_6i, by decide +kernel⟩

private def pr20_13_6 : Nat → Ticket 20 13 6
  | 0 => entry 535 c412_123_60 c392_110_54
  | 1 => entry 5851 c391_123_60 c371_110_54
  | 2 => entry 6763 c450_144_69 c430_131_63
  | 3 => entry 10144 c450_144_69 c430_131_63
  | _ => entry 2035 c412_123_60 c392_110_54
private def pr20_13_6i : List AQInterval := [⟨4, 351, 3, 2586247, 3188350, 245985714322, 243596421476, 0⟩, ⟨1, 336, 3, 3188351, 4089290, 3057199572, 0, 0⟩, ⟨3, 397, 3, 4089291, 5718691, 374623484920, 371208162616, 0⟩, ⟨3, 332, 0, 5718692, 8400000, 2443922450000, 2443091516367, 0⟩]
private theorem pr20_13_6ok : Graded 20 13 6 :=
  ⟨5, pr20_13_6, pr20_13_6i, by decide +kernel⟩

private def pr21_13_6 : Nat → Ticket 21 13 6
  | 0 => entry 560 c437_123_60 c416_110_54
  | 1 => entry 5153 c437_123_60 c416_110_54
  | 2 => entry 6956 c450_123_60 c429_110_54
  | _ => entry 9820 c342_123_60 c321_110_54
private def pr21_13_6i : List AQInterval := [⟨1, 371, 3, 2717318, 3352270, 248116964174, 245567028383, 0⟩, ⟨1, 373, 3, 3352271, 4289327, 4241236417, 1951789807, 0⟩, ⟨2, 400, 3, 4289328, 5501766, 0, 0, 0⟩, ⟨3, 247, 0, 5501767, 8400000, 1193452200000, 1193046426252, 0⟩]
private theorem pr21_13_6ok : Graded 21 13 6 :=
  ⟨4, pr21_13_6, pr21_13_6i, by decide +kernel⟩

private def pr22_13_6 : Nat → Ticket 22 13 6
  | 0 => entry 543 c431_112_54 c409_99_48
  | 1 => entry 4994 c431_112_54 c409_99_48
  | 2 => entry 6766 c311_112_54 c289_99_48
  | _ => entry 8931 c311_112_54 c289_99_48
private def pr22_13_6i : List AQInterval := [⟨0, 370, 3, 2848389, 3508358, 0, 0, 0⟩, ⟨1, 371, 3, 3508359, 4020414, 0, 0, 0⟩, ⟨2, 266, 2, 4020415, 5444064, 140467839984, 139573127774, 0⟩, ⟨3, 258, 1, 5444065, 8400000, 464117393355, 463514833897, 0⟩]
private theorem pr22_13_6ok : Graded 22 13 6 :=
  ⟨4, pr22_13_6, pr22_13_6i, by decide +kernel⟩

private def pr23_13_6 : Nat → Ticket 23 13 6
  | 0 => entry 560 c437_123_60 c414_110_54
  | 1 => entry 5153 c437_123_60 c414_110_54
  | 2 => entry 7440 c342_123_60 c319_110_54
  | _ => entry 9820 c342_123_60 c319_110_54
private def pr23_13_6i : List AQInterval := [⟨0, 376, 3, 2979460, 3645315, 151501460820, 149021644470, 0⟩, ⟨1, 378, 3, 3645316, 4526940, 0, 0, 0⟩, ⟨3, 296, 2, 4526941, 6610781, 275350415632, 274110735971, 0⟩, ⟨3, 251, 0, 6610782, 8400000, 0, 0, 0⟩]
private theorem pr23_13_6ok : Graded 23 13 6 :=
  ⟨4, pr23_13_6, pr23_13_6i, by decide +kernel⟩

private def pr24_13_6 : Nat → Ticket 24 13 6
  | 0 => entry 560 c437_123_60 c413_110_54
  | 1 => entry 5153 c437_123_60 c413_110_54
  | 2 => entry 7440 c342_123_60 c318_110_54
  | _ => entry 9820 c342_123_60 c318_110_54
private def pr24_13_6i : List AQInterval := [⟨0, 379, 3, 3110531, 3820892, 122032460820, 119562663930, 0⟩, ⟨1, 381, 3, 3820893, 4662945, 0, 0, 0⟩, ⟨3, 298, 2, 4662946, 6852411, 253248665632, 252016500566, 0⟩, ⟨3, 251, 0, 6852412, 8400000, 0, 0, 0⟩]
private theorem pr24_13_6ok : Graded 24 13 6 :=
  ⟨4, pr24_13_6, pr24_13_6i, by decide +kernel⟩

private def pr25_13_6 : Nat → Ticket 25 13 6
  | 0 => entry 544 c416_128_63 c391_115_57
  | 1 => entry 5163 c434_128_63 c409_115_57
  | 2 => entry 7010 c450_128_63 c425_115_57
  | _ => entry 10231 c356_128_63 c331_115_57
private def pr25_13_6i : List AQInterval := [⟨1, 369, 3, 3241602, 3862657, 211167832120, 208564897860, 0⟩, ⟨1, 379, 3, 3862658, 4732966, 0, 0, 0⟩, ⟨2, 407, 3, 4732967, 5890385, 0, 0, 0⟩, ⟨3, 291, 1, 5890386, 8400000, 786320928135, 785396908605, 0⟩]
private theorem pr25_13_6ok : Graded 25 13 6 :=
  ⟨4, pr25_13_6, pr25_13_6i, by decide +kernel⟩

private def pr26_13_6 : Nat → Ticket 26 13 6
  | 0 => entry 562 c434_128_63 c408_115_57
  | 1 => entry 5163 c434_128_63 c408_115_57
  | 2 => entry 7010 c450_128_63 c424_115_57
  | _ => entry 10231 c356_128_63 c330_115_57
private def pr26_13_6i : List AQInterval := [⟨0, 381, 3, 3372673, 4018716, 161979906529, 159333298130, 0⟩, ⟨1, 382, 3, 4018717, 4880263, 0, 0, 0⟩, ⟨2, 410, 3, 4880264, 5989849, 0, 0, 0⟩, ⟨3, 291, 1, 5989850, 8400000, 763786782194, 762873667416, 0⟩]
private theorem pr26_13_6ok : Graded 26 13 6 :=
  ⟨4, pr26_13_6, pr26_13_6i, by decide +kernel⟩

private def pr27_13_6 : Nat → Ticket 27 13 6
  | 0 => entry 573 c450_123_60 c423_110_54
  | 1 => entry 5153 c437_123_60 c410_110_54
  | 2 => entry 7619 c353_123_60 c326_110_54
  | _ => entry 9820 c342_123_60 c315_110_54
private def pr27_13_6i : List AQInterval := [⟨0, 396, 3, 3503744, 4176547, 84382981939, 81823009909, 0⟩, ⟨1, 387, 3, 4176548, 4874584, 0, 0, 0⟩, ⟨3, 300, 2, 4874585, 7020741, 230749765632, 229525250192, 0⟩, ⟨3, 251, 0, 7020742, 8400000, 0, 0, 0⟩]
private theorem pr27_13_6ok : Graded 27 13 6 :=
  ⟨4, pr27_13_6, pr27_13_6i, by decide +kernel⟩

private def pr28_13_6 : Nat → Ticket 28 13 6
  | 0 => entry 562 c434_128_63 c406_115_57
  | 1 => entry 5311 c450_128_63 c422_115_57
  | 2 => entry 7751 c356_128_63 c328_115_57
  | _ => entry 10231 c356_128_63 c328_115_57
private def pr28_13_6i : List AQInterval := [⟨0, 385, 3, 3634815, 4286834, 92544481676, 89941574582, 0⟩, ⟨1, 398, 3, 4286835, 5119128, 0, 0, 0⟩, ⟨3, 314, 2, 5119129, 7444279, 301409368457, 300003285860, 0⟩, ⟨3, 262, 0, 7444280, 8400000, 0, 0, 0⟩]
private theorem pr28_13_6ok : Graded 28 13 6 :=
  ⟨4, pr28_13_6, pr28_13_6i, by decide +kernel⟩

private def pr29_13_6 : Nat → Ticket 29 13 6
  | 0 => entry 562 c427_135_66 c398_122_60
  | 1 => entry 4081 c450_135_66 c421_122_60
  | 2 => entry 7109 c450_135_66 c421_122_60
  | 3 => entry 6197 c375_135_66 c346_122_60
  | _ => entry 566 c436_130_68 c407_117_62
private def pr29_13_6i : List AQInterval := [⟨4, 386, 3, 3765886, 4255071, 120241481183, 117548863168, 0⟩, ⟨1, 398, 3, 4255072, 5000263, 47074011415, 44230675633, 0⟩, ⟨2, 410, 3, 5000264, 6147309, 0, 0, 0⟩, ⟨3, 345, 2, 6147310, 8400000, 269740463303, 268101329185, 0⟩]
private theorem pr29_13_6ok : Graded 29 13 6 :=
  ⟨5, pr29_13_6, pr29_13_6i, by decide +kernel⟩

private def pr30_13_6 : Nat → Ticket 30 13 6
  | 0 => entry 578 c450_128_63 c420_115_57
  | 1 => entry 5311 c450_128_63 c420_115_57
  | 2 => entry 5872 c356_128_63 c326_115_57
  | _ => entry 10231 c356_128_63 c326_115_57
private def pr30_13_6i : List AQInterval := [⟨0, 403, 3, 3896957, 4574988, 96008191519, 93252170457, 0⟩, ⟨1, 403, 3, 4574989, 5311096, 0, 0, 0⟩, ⟨3, 317, 2, 5311097, 7247780, 281547160329, 280141336608, 0⟩, ⟨3, 263, 0, 7247781, 8400000, 1330619350000, 1330166939421, 0⟩]
private theorem pr30_13_6ok : Graded 30 13 6 :=
  ⟨4, pr30_13_6, pr30_13_6i, by decide +kernel⟩

private def pr31_13_6 : Nat → Ticket 31 13 6
  | 0 => entry 574 c439_135_66 c408_122_60
  | 1 => entry 4081 c450_135_66 c419_122_60
  | 2 => entry 7109 c450_135_66 c419_122_60
  | _ => entry 6197 c375_135_66 c344_122_60
private def pr31_13_6i : List AQInterval := [⟨0, 397, 3, 4028028, 4671073, 181968601136, 178991287436, 0⟩, ⟨1, 406, 3, 4671074, 5438151, 0, 0, 0⟩, ⟨2, 418, 3, 5438152, 6451091, 0, 0, 0⟩, ⟨3, 349, 2, 6451092, 8400000, 253753395430, 252105417181, 0⟩]
private theorem pr31_13_6ok : Graded 31 13 6 :=
  ⟨4, pr31_13_6, pr31_13_6i, by decide +kernel⟩

private def pr32_13_6 : Nat → Ticket 32 13 6
  | 0 => entry 578 c450_128_63 c418_115_57
  | 1 => entry 4024 c450_128_63 c418_115_57
  | 2 => entry 5872 c356_128_63 c324_115_57
  | _ => entry 10231 c356_128_63 c324_115_57
private def pr32_13_6i : List AQInterval := [⟨0, 406, 3, 4159099, 4788093, 24201629368, 21500264700, 0⟩, ⟨1, 408, 3, 4788094, 5313555, 0, 0, 0⟩, ⟨3, 316, 2, 5313556, 6973377, 276076368457, 274678899080, 0⟩, ⟨3, 299, 1, 6973378, 8400000, 702590420050, 701688408975, 0⟩]
private theorem pr32_13_6ok : Graded 32 13 6 :=
  ⟨4, pr32_13_6, pr32_13_6i, by decide +kernel⟩

private def pr33_13_6 : Nat → Ticket 33 13 6
  | 0 => entry 574 c439_135_66 c406_122_60
  | 1 => entry 5386 c450_135_66 c417_122_60
  | 2 => entry 6197 c375_135_66 c342_122_60
  | _ => entry 10797 c375_135_66 c342_122_60
private def pr33_13_6i : List AQInterval := [⟨0, 401, 3, 4290170, 4948835, 103318828746, 100390317167, 0⟩, ⟨1, 409, 3, 4948836, 5728392, 0, 0, 0⟩, ⟨3, 335, 2, 5728393, 7819001, 326220399325, 324590844418, 0⟩, ⟨3, 277, 0, 7819002, 8400000, 1561936900000, 1561405841454, 0⟩]
private theorem pr33_13_6ok : Graded 33 13 6 :=
  ⟨4, pr33_13_6, pr33_13_6i, by decide +kernel⟩

private def pr34_13_6 : Nat → Ticket 34 13 6
  | 0 => entry 574 c439_135_66 c405_122_60
  | 1 => entry 5386 c450_135_66 c416_122_60
  | 2 => entry 6197 c375_135_66 c341_122_60
  | _ => entry 10797 c375_135_66 c341_122_60
private def pr34_13_6i : List AQInterval := [⟨0, 404, 3, 4421241, 5119744, 67194628746, 64278399395, 0⟩, ⟨1, 412, 3, 5119745, 5847271, 0, 0, 0⟩, ⟨3, 337, 2, 5847272, 8008234, 336492231269, 334844757189, 0⟩, ⟨3, 277, 0, 8008235, 8400000, 1552905850000, 1552377862011, 0⟩]
private theorem pr34_13_6ok : Graded 34 13 6 :=
  ⟨4, pr34_13_6, pr34_13_6i, by decide +kernel⟩

private def pr35_13_6 : Nat → Ticket 35 13 6
  | 0 => entry 585 c450_135_66 c415_122_60
  | 1 => entry 4081 c450_135_66 c415_122_60
  | 2 => entry 6197 c375_135_66 c340_122_60
  | _ => entry 10797 c375_135_66 c340_122_60
private def pr35_13_6i : List AQInterval := [⟨0, 413, 3, 4552312, 5227155, 48737643371, 45759474741, 0⟩, ⟨1, 416, 3, 5227156, 5835338, 0, 0, 0⟩, ⟨3, 336, 2, 5835339, 7870231, 330589040286, 328950777877, 0⟩, ⟨3, 274, 0, 7870232, 8400000, 1534926000000, 1534404125160, 0⟩]
private theorem pr35_13_6ok : Graded 35 13 6 :=
  ⟨4, pr35_13_6, pr35_13_6i, by decide +kernel⟩

private def pr36_13_6 : Nat → Ticket 36 13 6
  | 0 => entry 583 c439_144_69 c403_131_63
  | 1 => entry 4509 c450_144_69 c414_131_63
  | _ => entry 8776 c391_123_60 c355_110_54
private def pr36_13_6i : List AQInterval := [⟨0, 408, 3, 4683383, 5349251, 147345651617, 144060893903, 0⟩, ⟨1, 418, 3, 5349252, 6191619, 0, 0, 0⟩, ⟨2, 352, 2, 6191620, 8400000, 185481432576, 184046145730, 0⟩]
private theorem pr36_13_6ok : Graded 36 13 6 :=
  ⟨3, pr36_13_6, pr36_13_6i, by decide +kernel⟩

private def pr37_13_6 : Nat → Ticket 37 13 6
  | 0 => entry 594 c450_144_69 c413_131_63
  | 1 => entry 4139 c450_144_69 c413_131_63
  | 2 => entry 6607 c400_144_69 c363_131_63
  | _ => entry 7107 c400_144_69 c363_131_63
private def pr37_13_6i : List AQInterval := [⟨0, 417, 3, 4814454, 5489738, 129652403676, 126295407573, 0⟩, ⟨1, 420, 3, 5489739, 6217315, 0, 0, 0⟩, ⟨3, 358, 2, 6217316, 8400000, 379626131506, 377684530344, 0⟩]
private theorem pr37_13_6ok : Graded 37 13 6 :=
  ⟨4, pr37_13_6, pr37_13_6i, by decide +kernel⟩

private def pr38_13_6 : Nat → Ticket 38 13 6
  | 0 => entry 594 c450_144_69 c412_131_63
  | 1 => entry 4139 c450_144_69 c412_131_63
  | 2 => entry 6284 c395_123_60 c357_110_54
  | _ => entry 6484 c395_123_60 c357_110_54
private def pr38_13_6i : List AQInterval := [⟨0, 419, 3, 4945525, 5628842, 84071819285, 80742792177, 0⟩, ⟨1, 422, 3, 5628843, 6291564, 0, 0, 0⟩, ⟨3, 357, 2, 6291565, 8400000, 114856890141, 113451660876, 0⟩]
private theorem pr38_13_6ok : Graded 38 13 6 :=
  ⟨4, pr38_13_6, pr38_13_6i, by decide +kernel⟩

private def pr39_13_6 : Nat → Ticket 39 13 6
  | 0 => entry 594 c450_144_69 c411_131_63
  | 1 => entry 4139 c450_144_69 c411_131_63
  | _ => entry 6284 c395_123_60 c356_110_54
private def pr39_13_6i : List AQInterval := [⟨0, 422, 3, 5076596, 5802253, 42561419285, 39246505713, 0⟩, ⟨1, 425, 3, 5802254, 6407736, 0, 0, 0⟩, ⟨2, 359, 2, 6407737, 8400000, 122534324599, 121114066144, 0⟩]
private theorem pr39_13_6ok : Graded 39 13 6 :=
  ⟨3, pr39_13_6, pr39_13_6i, by decide +kernel⟩

private def pr40_13_6 : Nat → Ticket 40 13 6
  | 0 => entry 594 c450_144_69 c410_131_63
  | 1 => entry 5463 c450_144_69 c410_131_63
  | _ => entry 6284 c395_123_60 c355_110_54
private def pr40_13_6i : List AQInterval := [⟨0, 424, 3, 5207667, 5899907, 0, 0, 0⟩, ⟨1, 425, 3, 5899908, 6535737, 0, 0, 0⟩, ⟨2, 361, 2, 6535738, 8400000, 130282259087, 128846972241, 0⟩]
private theorem pr40_13_6ok : Graded 40 13 6 :=
  ⟨3, pr40_13_6, pr40_13_6i, by decide +kernel⟩

private def pr41_13_6 : Nat → Ticket 41 13 6
  | 0 => entry 594 c450_144_69 c409_131_63
  | 1 => entry 4139 c450_144_69 c409_131_63
  | _ => entry 6607 c400_144_69 c359_131_63
private def pr41_13_6i : List AQInterval := [⟨0, 426, 3, 5338738, 5991230, 0, 0, 0⟩, ⟨1, 428, 3, 5991231, 6479001, 0, 0, 0⟩, ⟨2, 362, 2, 6479002, 8400000, 402855840354, 400873461429, 0⟩]
private theorem pr41_13_6ok : Graded 41 13 6 :=
  ⟨3, pr41_13_6, pr41_13_6i, by decide +kernel⟩

private def pr42_13_6 : Nat → Ticket 42 13 6
  | 0 => entry 594 c450_144_69 c408_131_63
  | 1 => entry 4139 c450_144_69 c408_131_63
  | _ => entry 6284 c395_123_60 c353_110_54
private def pr42_13_6i : List AQInterval := [⟨0, 428, 3, 5469809, 6073870, 0, 0, 0⟩, ⟨1, 429, 3, 6073871, 6484105, 0, 0, 0⟩, ⟨2, 360, 2, 6484106, 8400000, 126390666839, 124962896985, 0⟩]
private theorem pr42_13_6ok : Graded 42 13 6 :=
  ⟨3, pr42_13_6, pr42_13_6i, by decide +kernel⟩

private def pr43_13_6 : Nat → Ticket 43 13 6
  | 0 => entry 433 c321_112_54 c278_99_48
  | 1 => entry 5772 c364_112_54 c321_99_48
  | _ => entry 8931 c311_112_54 c268_99_48
private def pr43_13_6i : List AQInterval := [⟨2, 295, 2, 5600880, 6391092, 26203709069, 25283195551, 0⟩, ⟨1, 334, 2, 6391093, 7699269, 0, 0, 0⟩, ⟨2, 267, 1, 7699270, 8400000, 289458355812, 288925133574, 0⟩]
private theorem pr43_13_6ok : Graded 43 13 6 :=
  ⟨3, pr43_13_6, pr43_13_6i, by decide +kernel⟩

private def pr44_13_6 : Nat → Ticket 44 13 6
  | 0 => entry 442 c330_112_54 c286_99_48
  | 1 => entry 4521 c380_112_54 c336_99_48
  | 2 => entry 8931 c311_112_54 c267_99_48
  | _ => entry 942 c330_112_54 c286_99_48
private def pr44_13_6i : List AQInterval := [⟨3, 311, 2, 5731951, 6549038, 25484528939, 24500236045, 0⟩, ⟨1, 350, 2, 6549039, 7810101, 15076188454, 13943236816, 0⟩, ⟨2, 268, 1, 7810102, 8400000, 293798802684, 293261605421, 0⟩]
private theorem pr44_13_6ok : Graded 44 13 6 :=
  ⟨4, pr44_13_6, pr44_13_6i, by decide +kernel⟩

private def pr45_13_6 : Nat → Ticket 45 13 6
  | 0 => entry 465 c342_123_60 c297_110_54
  | 1 => entry 4623 c380_123_60 c335_110_54
  | 2 => entry 5637 c342_123_60 c297_110_54
  | 3 => entry 571 c427_144_69 c382_131_63
  | _ => entry 4607 c342_123_60 c297_110_54
private def pr45_13_6i : List AQInterval := [⟨3, 416, 3, 5863022, 6010223, 0, 0, 0⟩, ⟨4, 309, 2, 6010224, 6358636, 81604688380, 80449057926, 0⟩, ⟨1, 348, 2, 6358637, 7673683, 140685779908, 139303541868, 0⟩, ⟨2, 336, 2, 7673684, 8400000, 0, 0, 0⟩]
private theorem pr45_13_6ok : Graded 45 13 6 :=
  ⟨5, pr45_13_6, pr45_13_6i, by decide +kernel⟩

private def pr46_13_6 : Nat → Ticket 46 13 6
  | 0 => entry 465 c342_123_60 c296_110_54
  | 1 => entry 4708 c389_123_60 c343_110_54
  | _ => entry 965 c342_123_60 c296_110_54
private def pr46_13_6i : List AQInterval := [⟨2, 322, 2, 5994093, 6836244, 97995855827, 96768691702, 0⟩, ⟨1, 358, 2, 6836245, 8400000, 0, 0, 0⟩]
private theorem pr46_13_6ok : Graded 46 13 6 :=
  ⟨3, pr46_13_6, pr46_13_6i, by decide +kernel⟩

private def pr47_13_6 : Nat → Ticket 47 13 6
  | 0 => entry 457 c345_112_54 c298_99_48
  | _ => entry 4761 c395_123_60 c348_110_54
private def pr47_13_6i : List AQInterval := [⟨0, 328, 2, 6125164, 6905073, 24417544101, 23365828391, 0⟩, ⟨1, 364, 2, 6905074, 8400000, 52372732367, 50982535488, 0⟩]
private theorem pr47_13_6ok : Graded 47 13 6 :=
  ⟨2, pr47_13_6, pr47_13_6i, by decide +kernel⟩

private def pr48_13_6 : Nat → Ticket 48 13 6
  | 0 => entry 457 c345_112_54 c297_99_48
  | _ => entry 4761 c395_123_60 c347_110_54
private def pr48_13_6i : List AQInterval := [⟨0, 328, 2, 6256235, 6962055, 0, 0, 0⟩, ⟨1, 364, 2, 6962056, 8400000, 22633497923, 21265841633, 0⟩]
private theorem pr48_13_6ok : Graded 48 13 6 :=
  ⟨2, pr48_13_6, pr48_13_6i, by decide +kernel⟩

private def pr49_13_6 : Nat → Ticket 49 13 6
  | 0 => entry 2520 c375_123_60 c326_110_54
  | 1 => entry 3901 c391_123_60 c342_110_54
  | _ => entry 11848 c375_123_60 c326_110_54
private def pr49_13_6i : List AQInterval := [⟨0, 344, 2, 6387306, 6994972, 152877595964, 151504042255, 0⟩, ⟨2, 331, 2, 6994973, 7063199, 0, 0, 0⟩, ⟨1, 365, 2, 7063200, 8400000, 56414724843, 55017142008, 0⟩]
private theorem pr49_13_6ok : Graded 49 13 6 :=
  ⟨3, pr49_13_6, pr49_13_6i, by decide +kernel⟩

private def pr50_13_6 : Nat → Ticket 50 13 6
  | 0 => entry 2695 c375_135_66 c325_122_60
  | 1 => entry 2042 c375_135_66 c325_122_60
  | 2 => entry 1906 c375_132_66 c325_119_60
  | _ => entry 12236 c375_135_66 c325_122_60
private def pr50_13_6i : List AQInterval := [⟨2, 344, 2, 6518377, 7089298, 155227425281, 153716696855, 0⟩, ⟨3, 331, 2, 7089299, 7142395, 40319564970, 38919566758, 0⟩, ⟨1, 355, 2, 7142396, 8400000, 0, 0, 0⟩]
private theorem pr50_13_6ok : Graded 50 13 6 :=
  ⟨4, pr50_13_6, pr50_13_6i, by decide +kernel⟩

private def pr51_13_6 : Nat → Ticket 51 13 6
  | 0 => entry 457 c345_112_54 c294_99_48
  | _ => entry 3607 c395_123_60 c344_110_54
private def pr51_13_6i : List AQInterval := [⟨0, 334, 2, 6649448, 7172471, 0, 0, 0⟩, ⟨1, 369, 2, 7172472, 8400000, 41595609087, 40190475702, 0⟩]
private theorem pr51_13_6ok : Graded 51 13 6 :=
  ⟨2, pr51_13_6, pr51_13_6i, by decide +kernel⟩

private def pr52_13_6 : Nat → Ticket 52 13 6
  | 0 => entry 510 c375_135_66 c323_122_60
  | _ => entry 3557 c375_135_66 c323_122_60
private def pr52_13_6i : List AQInterval := [⟨1, 356, 2, 6780519, 7936115, 227515601199, 225841203216, 0⟩, ⟨1, 364, 2, 7936116, 8400000, 0, 0, 0⟩]
private theorem pr52_13_6ok : Graded 52 13 6 :=
  ⟨2, pr52_13_6, pr52_13_6i, by decide +kernel⟩

private def pr53_13_6 : Nat → Ticket 53 13 6
  | 0 => entry 2733 c395_123_60 c342_110_54
  | 1 => entry 3607 c395_123_60 c342_110_54
  | _ => entry 4384 c390_144_69 c337_131_63
private def pr53_13_6i : List AQInterval := [⟨2, 354, 2, 6911590, 7400561, 256779967286, 254948672869, 0⟩, ⟨1, 369, 2, 7400562, 8400000, 0, 0, 0⟩]
private theorem pr53_13_6ok : Graded 53 13 6 :=
  ⟨3, pr53_13_6, pr53_13_6i, by decide +kernel⟩

private def pr54_13_6 : Nat → Ticket 54 13 6
  | _ => entry 2874 c400_144_69 c346_131_63
private def pr54_13_6i : List AQInterval := [⟨0, 369, 2, 7042661, 7948453, 303594180122, 301637374790, 0⟩, ⟨0, 382, 2, 7948454, 8400000, 0, 0, 0⟩]
private theorem pr54_13_6ok : Graded 54 13 6 :=
  ⟨1, pr54_13_6, pr54_13_6i, by decide +kernel⟩

private def pr55_13_6 : Nat → Ticket 55 13 6
  | _ => entry 510 c375_135_66 c320_122_60
private def pr55_13_6i : List AQInterval := [⟨0, 360, 2, 7173732, 8400000, 34521922274, 32969931091, 0⟩]
private theorem pr55_13_6ok : Graded 55 13 6 :=
  ⟨1, pr55_13_6, pr55_13_6i, by decide +kernel⟩

private def pr56_13_6 : Nat → Ticket 56 13 6
  | _ => entry 544 c400_144_69 c344_131_63
private def pr56_13_6i : List AQInterval := [⟨0, 378, 2, 7304803, 8400000, 228405899571, 226450247995, 0⟩]
private theorem pr56_13_6ok : Graded 56 13 6 :=
  ⟨1, pr56_13_6, pr56_13_6i, by decide +kernel⟩

private def pr57_13_6 : Nat → Ticket 57 13 6
  | _ => entry 498 c375_123_60 c318_110_54
private def pr57_13_6i : List AQInterval := [⟨0, 365, 2, 7435874, 8400000, 0, 0, 0⟩]
private theorem pr57_13_6ok : Graded 57 13 6 :=
  ⟨1, pr57_13_6, pr57_13_6i, by decide +kernel⟩

private def pr58_13_6 : Nat → Ticket 58 13 6
  | 0 => entry 518 c395_123_60 c337_110_54
  | _ => entry 1018 c395_123_60 c337_110_54
private def pr58_13_6i : List AQInterval := [⟨1, 379, 2, 7566945, 8400000, 46991147452, 45534933198, 0⟩]
private theorem pr58_13_6ok : Graded 58 13 6 :=
  ⟨2, pr58_13_6, pr58_13_6i, by decide +kernel⟩

private def pr59_13_6 : Nat → Ticket 59 13 6
  | _ => entry 544 c400_144_69 c341_131_63
private def pr59_13_6i : List AQInterval := [⟨0, 381, 2, 7698016, 8400000, 198809989438, 196856304201, 0⟩]
private theorem pr59_13_6ok : Graded 59 13 6 :=
  ⟨1, pr59_13_6, pr59_13_6i, by decide +kernel⟩

private def pr60_13_6 : Nat → Ticket 60 13 6
  | _ => entry 518 c395_123_60 c335_110_54
private def pr60_13_6i : List AQInterval := [⟨0, 379, 2, 7829087, 8400000, 0, 0, 0⟩]
private theorem pr60_13_6ok : Graded 60 13 6 :=
  ⟨1, pr60_13_6, pr60_13_6i, by decide +kernel⟩

theorem group_13_6 (d : Nat) (h1 : 7 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 6) : Graded d 13 6 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact pr7_13_6ok
  | 8 => exact pr8_13_6ok
  | 9 => exact pr9_13_6ok
  | 10 => exact pr10_13_6ok
  | 11 => exact pr11_13_6ok
  | 12 => exact pr12_13_6ok
  | 13 => exact pr13_13_6ok
  | 14 => exact pr14_13_6ok
  | 15 => exact pr15_13_6ok
  | 16 => exact pr16_13_6ok
  | 17 => exact pr17_13_6ok
  | 18 => exact pr18_13_6ok
  | 19 => exact pr19_13_6ok
  | 20 => exact pr20_13_6ok
  | 21 => exact pr21_13_6ok
  | 22 => exact pr22_13_6ok
  | 23 => exact pr23_13_6ok
  | 24 => exact pr24_13_6ok
  | 25 => exact pr25_13_6ok
  | 26 => exact pr26_13_6ok
  | 27 => exact pr27_13_6ok
  | 28 => exact pr28_13_6ok
  | 29 => exact pr29_13_6ok
  | 30 => exact pr30_13_6ok
  | 31 => exact pr31_13_6ok
  | 32 => exact pr32_13_6ok
  | 33 => exact pr33_13_6ok
  | 34 => exact pr34_13_6ok
  | 35 => exact pr35_13_6ok
  | 36 => exact pr36_13_6ok
  | 37 => exact pr37_13_6ok
  | 38 => exact pr38_13_6ok
  | 39 => exact pr39_13_6ok
  | 40 => exact pr40_13_6ok
  | 41 => exact pr41_13_6ok
  | 42 => exact pr42_13_6ok
  | 43 => exact pr43_13_6ok
  | 44 => exact pr44_13_6ok
  | 45 => exact pr45_13_6ok
  | 46 => exact pr46_13_6ok
  | 47 => exact pr47_13_6ok
  | 48 => exact pr48_13_6ok
  | 49 => exact pr49_13_6ok
  | 50 => exact pr50_13_6ok
  | 51 => exact pr51_13_6ok
  | 52 => exact pr52_13_6ok
  | 53 => exact pr53_13_6ok
  | 54 => exact pr54_13_6ok
  | 55 => exact pr55_13_6ok
  | 56 => exact pr56_13_6ok
  | 57 => exact pr57_13_6ok
  | 58 => exact pr58_13_6ok
  | 59 => exact pr59_13_6ok
  | 60 => exact pr60_13_6ok
  | _ + 61 => omega

end
end Koala7049
