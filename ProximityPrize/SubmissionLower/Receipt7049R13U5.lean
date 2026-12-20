import ProximityPrize.SubmissionLower.Bundle7049R11
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R33
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_13_5 : Nat → Ticket 8 13 5
  | 0 => entry 573 c450_123_60 c442_110_55
  | 1 => entry 5153 c437_123_60 c429_110_55
  | 2 => entry 6801 c437_123_60 c429_110_55
  | _ => entry 7440 c342_123_60 c334_110_55
private def pr8_13_5i : List AQInterval := [⟨0, 358, 4, 1013465, 1702935, 0, 0, 0⟩, ⟨1, 354, 4, 1702936, 2215430, 0, 0, 0⟩, ⟨2, 353, 3, 2215431, 3617337, 170378574961, 166039666609, 0⟩, ⟨3, 251, 0, 3617338, 8400000, 754146842049, 753865425421, 0⟩]
private theorem pr8_13_5ok : Graded 8 13 5 :=
  ⟨4, pr8_13_5, pr8_13_5i, by decide +kernel⟩

private def pr9_13_5 : Nat → Ticket 9 13 5
  | 0 => entry 573 c450_123_60 c441_110_55
  | 1 => entry 5153 c437_123_60 c428_110_55
  | 2 => entry 6801 c437_123_60 c428_110_55
  | _ => entry 9820 c342_123_60 c333_110_55
private def pr9_13_5i : List AQInterval := [⟨0, 361, 4, 1144536, 1804215, 0, 0, 0⟩, ⟨1, 356, 4, 1804216, 2252612, 0, 0, 0⟩, ⟨2, 353, 3, 2252613, 3591430, 165355547784, 160758470404, 0⟩, ⟨3, 247, 0, 3591431, 8400000, 1220782993419, 1220402206329, 0⟩]
private theorem pr9_13_5ok : Graded 9 13 5 :=
  ⟨4, pr9_13_5, pr9_13_5i, by decide +kernel⟩

private def pr10_13_5 : Nat → Ticket 10 13 5
  | 0 => entry 578 c450_128_63 c440_115_58
  | 1 => entry 4024 c450_128_63 c440_115_58
  | 2 => entry 7010 c450_128_63 c440_115_58
  | _ => entry 7751 c356_128_63 c346_115_58
private def pr10_13_5i : List AQInterval := [⟨0, 364, 4, 1275607, 1950272, 0, 0, 0⟩, ⟨1, 371, 4, 1950273, 2481846, 0, 0, 0⟩, ⟨2, 367, 3, 2481847, 3869842, 265571188392, 259457216551, 0⟩, ⟨3, 261, 0, 3869843, 8400000, 1379472681380, 1378977375194, 0⟩]
private theorem pr10_13_5ok : Graded 10 13 5 :=
  ⟨4, pr10_13_5, pr10_13_5i, by decide +kernel⟩

private def pr11_13_5 : Nat → Ticket 11 13 5
  | 0 => entry 578 c450_128_63 c439_115_58
  | 1 => entry 4024 c450_128_63 c439_115_58
  | 2 => entry 6815 c434_128_63 c423_115_58
  | _ => entry 7751 c356_128_63 c345_115_58
private def pr11_13_5i : List AQInterval := [⟨0, 367, 4, 1406678, 2059350, 0, 0, 0⟩, ⟨1, 373, 4, 2059351, 2528094, 0, 0, 0⟩, ⟨2, 356, 3, 2528095, 3847618, 229362339724, 223308147372, 0⟩, ⟨3, 281, 1, 3847619, 8400000, 955455378196, 952932350085, 0⟩]
private theorem pr11_13_5ok : Graded 11 13 5 :=
  ⟨4, pr11_13_5, pr11_13_5i, by decide +kernel⟩

private def pr12_13_5 : Nat → Ticket 12 13 5
  | 0 => entry 543 c431_112_54 c419_99_49
  | 1 => entry 4994 c431_112_54 c419_99_49
  | 2 => entry 9340 c330_112_54 c318_99_49
  | _ => entry 11788 c311_112_54 c299_99_49
private def pr12_13_5i : List AQInterval := [⟨0, 347, 3, 1537749, 2335665, 142317178570, 138112353993, 0⟩, ⟨1, 351, 3, 2335666, 3349065, 0, 0, 0⟩, ⟨2, 274, 2, 3349066, 6072742, 191215215156, 189429837759, 0⟩, ⟨3, 228, 0, 6072743, 8400000, 0, 0, 0⟩]
private theorem pr12_13_5ok : Graded 12 13 5 :=
  ⟨4, pr12_13_5, pr12_13_5i, by decide +kernel⟩

private def pr13_13_5 : Nat → Ticket 13 13 5
  | 0 => entry 543 c431_112_54 c418_99_49
  | 1 => entry 4994 c431_112_54 c418_99_49
  | 2 => entry 9340 c330_112_54 c317_99_49
  | _ => entry 11788 c311_112_54 c298_99_49
private def pr13_13_5i : List AQInterval := [⟨0, 349, 3, 1668820, 2463770, 114835289867, 110973255314, 0⟩, ⟨1, 353, 3, 2463771, 3442969, 0, 0, 0⟩, ⟨2, 275, 2, 3442970, 6120658, 186069356303, 184338766802, 0⟩, ⟨3, 228, 0, 6120659, 8400000, 0, 0, 0⟩]
private theorem pr13_13_5ok : Graded 13 13 5 :=
  ⟨4, pr13_13_5, pr13_13_5i, by decide +kernel⟩

private def pr14_13_5 : Nat → Ticket 14 13 5
  | 0 => entry 543 c431_112_54 c417_99_49
  | 1 => entry 4994 c431_112_54 c417_99_49
  | 2 => entry 9340 c330_112_54 c316_99_49
  | _ => entry 15560 c311_112_54 c297_99_49
private def pr14_13_5i : List AQInterval := [⟨0, 352, 3, 1799891, 2640310, 93821810260, 90027897895, 0⟩, ⟨1, 357, 3, 2640311, 3643808, 0, 0, 0⟩, ⟨2, 277, 2, 3643809, 6435685, 130741258307, 129189752243, 0⟩, ⟨3, 228, 0, 6435686, 8400000, 0, 0, 0⟩]
private theorem pr14_13_5ok : Graded 14 13 5 :=
  ⟨4, pr14_13_5, pr14_13_5i, by decide +kernel⟩

private def pr15_13_5 : Nat → Ticket 15 13 5
  | 0 => entry 543 c431_112_54 c416_99_49
  | 1 => entry 4994 c431_112_54 c416_99_49
  | 2 => entry 9340 c330_112_54 c315_99_49
  | _ => entry 11788 c311_112_54 c296_99_49
private def pr15_13_5i : List AQInterval := [⟨0, 354, 3, 1930962, 2757577, 70015625721, 66497556231, 0⟩, ⟨1, 359, 3, 2757578, 3725622, 0, 0, 0⟩, ⟨2, 278, 2, 3725623, 6477310, 129008363396, 127336620277, 0⟩, ⟨3, 228, 0, 6477311, 8400000, 0, 0, 0⟩]
private theorem pr15_13_5ok : Graded 15 13 5 :=
  ⟨4, pr15_13_5, pr15_13_5i, by decide +kernel⟩

private def pr16_13_5 : Nat → Ticket 16 13 5
  | 0 => entry 543 c431_112_54 c415_99_49
  | 1 => entry 4994 c431_112_54 c415_99_49
  | 2 => entry 9340 c330_112_54 c314_99_49
  | _ => entry 11788 c311_112_54 c295_99_49
private def pr16_13_5i : List AQInterval := [⟨0, 356, 3, 2062033, 2870731, 47590822310, 44317778968, 0⟩, ⟨1, 360, 3, 2870732, 3752144, 0, 0, 0⟩, ⟨2, 278, 2, 3752145, 6385836, 141389903083, 139607675225, 0⟩, ⟨3, 228, 0, 6385837, 8400000, 0, 0, 0⟩]
private theorem pr16_13_5ok : Graded 16 13 5 :=
  ⟨4, pr16_13_5, pr16_13_5i, by decide +kernel⟩

private def pr17_13_5 : Nat → Ticket 17 13 5
  | 0 => entry 543 c431_112_54 c414_99_49
  | 1 => entry 4994 c431_112_54 c414_99_49
  | 2 => entry 8931 c311_112_54 c294_99_49
  | _ => entry 11788 c311_112_54 c294_99_49
private def pr17_13_5i : List AQInterval := [⟨0, 358, 3, 2193104, 2982688, 36760955644, 32115633362, 0⟩, ⟨1, 362, 3, 2982689, 3827432, 0, 0, 0⟩, ⟨2, 265, 2, 3827433, 6290107, 96072035902, 94425177109, 0⟩, ⟨3, 228, 0, 6290108, 8400000, 0, 0, 0⟩]
private theorem pr17_13_5ok : Graded 17 13 5 :=
  ⟨4, pr17_13_5, pr17_13_5i, by decide +kernel⟩

private def pr18_13_5 : Nat → Ticket 18 13 5
  | 0 => entry 543 c431_112_54 c413_99_49
  | 1 => entry 4994 c431_112_54 c413_99_49
  | 2 => entry 7337 c346_112_54 c328_99_49
  | _ => entry 11788 c311_112_54 c293_99_49
private def pr18_13_5i : List AQInterval := [⟨0, 360, 3, 2324175, 3089601, 11698839375, 9253558962, 0⟩, ⟨1, 364, 3, 3089602, 3897745, 0, 0, 0⟩, ⟨2, 292, 2, 3897746, 5948475, 197432284613, 194523599900, 0⟩, ⟨3, 228, 0, 5948476, 8400000, 0, 0, 0⟩]
private theorem pr18_13_5ok : Graded 18 13 5 :=
  ⟨4, pr18_13_5, pr18_13_5i, by decide +kernel⟩

private def pr19_13_5 : Nat → Ticket 19 13 5
  | 0 => entry 543 c431_112_54 c412_99_49
  | 1 => entry 4994 c431_112_54 c412_99_49
  | 2 => entry 7076 c330_112_54 c311_99_49
  | _ => entry 11788 c311_112_54 c292_99_49
private def pr19_13_5i : List AQInterval := [⟨0, 363, 3, 2455246, 3244296, 0, 0, 0⟩, ⟨1, 366, 3, 3244297, 3962872, 0, 0, 0⟩, ⟨2, 281, 2, 3962873, 5960603, 142536246690, 140281928827, 0⟩, ⟨3, 228, 0, 5960604, 8400000, 0, 0, 0⟩]
private theorem pr19_13_5ok : Graded 19 13 5 :=
  ⟨4, pr19_13_5, pr19_13_5i, by decide +kernel⟩

private def pr20_13_5 : Nat → Ticket 20 13 5
  | 0 => entry 543 c431_112_54 c411_99_49
  | 1 => entry 4994 c431_112_54 c411_99_49
  | 2 => entry 7182 c337_112_54 c317_99_49
  | _ => entry 8931 c311_112_54 c291_99_49
private def pr20_13_5i : List AQInterval := [⟨0, 365, 3, 2586317, 3341212, 0, 0, 0⟩, ⟨1, 368, 3, 3341213, 4021983, 0, 0, 0⟩, ⟨2, 287, 2, 4021984, 5985083, 170116710417, 167491193777, 0⟩, ⟨3, 228, 0, 5985084, 8400000, 0, 0, 0⟩]
private theorem pr20_13_5ok : Graded 20 13 5 :=
  ⟨4, pr20_13_5, pr20_13_5i, by decide +kernel⟩

private def pr21_13_5 : Nat → Ticket 21 13 5
  | 0 => entry 560 c437_123_60 c416_110_55
  | 1 => entry 4961 c417_123_60 c396_110_55
  | 2 => entry 6956 c450_123_60 c429_110_55
  | _ => entry 7440 c342_123_60 c321_110_55
private def pr21_13_5i : List AQInterval := [⟨0, 371, 3, 2717388, 3344186, 204149512131, 196965800816, 0⟩, ⟨1, 357, 3, 3344187, 4196667, 0, 0, 0⟩, ⟨2, 397, 3, 4196668, 5417192, 0, 0, 0⟩, ⟨3, 281, 1, 5417193, 8400000, 657050377871, 655864087153, 0⟩]
private theorem pr21_13_5ok : Graded 21 13 5 :=
  ⟨4, pr21_13_5, pr21_13_5i, by decide +kernel⟩

private def pr22_13_5 : Nat → Ticket 22 13 5
  | 0 => entry 560 c437_123_60 c415_110_55
  | 1 => entry 5270 c450_123_60 c428_110_55
  | 2 => entry 7440 c342_123_60 c320_110_55
  | _ => entry 9820 c342_123_60 c320_110_55
private def pr22_13_5i : List AQInterval := [⟨0, 373, 3, 2848459, 3501357, 159634423269, 153440544555, 0⟩, ⟨1, 384, 3, 3501358, 4447687, 0, 0, 0⟩, ⟨2, 295, 2, 4447688, 6517261, 228882536728, 225342610346, 0⟩, ⟨3, 251, 0, 6517262, 8400000, 0, 0, 0⟩]
private theorem pr22_13_5ok : Graded 22 13 5 :=
  ⟨4, pr22_13_5, pr22_13_5i, by decide +kernel⟩

private def pr23_13_5 : Nat → Ticket 23 13 5
  | 0 => entry 560 c437_123_60 c414_110_55
  | 1 => entry 5153 c437_123_60 c414_110_55
  | 2 => entry 7440 c342_123_60 c319_110_55
  | _ => entry 9820 c342_123_60 c319_110_55
private def pr23_13_5i : List AQInterval := [⟨0, 375, 3, 2979530, 3641156, 121568877551, 116144548000, 0⟩, ⟨1, 377, 3, 3641157, 4530112, 0, 0, 0⟩, ⟨2, 296, 2, 4530113, 6616736, 212638161359, 209653660287, 0⟩, ⟨3, 251, 0, 6616737, 8400000, 0, 0, 0⟩]
private theorem pr23_13_5ok : Graded 23 13 5 :=
  ⟨4, pr23_13_5, pr23_13_5i, by decide +kernel⟩

private def pr24_13_5 : Nat → Ticket 24 13 5
  | 0 => entry 560 c437_123_60 c413_110_55
  | 1 => entry 5153 c437_123_60 c413_110_55
  | 2 => entry 7440 c342_123_60 c318_110_55
  | _ => entry 9820 c342_123_60 c318_110_55
private def pr24_13_5i : List AQInterval := [⟨0, 378, 3, 3110601, 3818304, 94876854251, 90061062626, 0⟩, ⟨1, 380, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨2, 298, 2, 4667050, 6861350, 175915947990, 173201614957, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_5ok : Graded 24 13 5 :=
  ⟨4, pr24_13_5, pr24_13_5i, by decide +kernel⟩

private def pr25_13_5 : Nat → Ticket 25 13 5
  | 0 => entry 573 c450_123_60 c425_110_55
  | 1 => entry 5153 c437_123_60 c412_110_55
  | 2 => entry 7440 c342_123_60 c317_110_55
  | _ => entry 9820 c342_123_60 c317_110_55
private def pr25_13_5i : List AQInterval := [⟨0, 390, 3, 3241672, 3942134, 100435535916, 95610476142, 0⟩, ⟨1, 382, 3, 3942135, 4743395, 0, 0, 0⟩, ⟨2, 299, 2, 4743396, 6936963, 166778418408, 164376133641, 0⟩, ⟨3, 251, 0, 6936964, 8400000, 0, 0, 0⟩]
private theorem pr25_13_5ok : Graded 25 13 5 :=
  ⟨4, pr25_13_5, pr25_13_5i, by decide +kernel⟩

private def pr26_13_5 : Nat → Ticket 26 13 5
  | 0 => entry 562 c434_128_63 c408_115_58
  | 1 => entry 5163 c434_128_63 c408_115_58
  | 2 => entry 7010 c450_128_63 c424_115_58
  | _ => entry 10231 c356_128_63 c330_115_58
private def pr26_13_5i : List AQInterval := [⟨0, 380, 3, 3372743, 4018716, 142335567698, 136567595375, 0⟩, ⟨1, 381, 3, 4018717, 4880263, 0, 0, 0⟩, ⟨2, 409, 3, 4880264, 5989849, 0, 0, 0⟩, ⟨3, 291, 1, 5989850, 8400000, 710308801137, 708782420060, 0⟩]
private theorem pr26_13_5ok : Graded 26 13 5 :=
  ⟨4, pr26_13_5, pr26_13_5i, by decide +kernel⟩

private def pr27_13_5 : Nat → Ticket 27 13 5
  | 0 => entry 562 c434_128_63 c407_115_58
  | 1 => entry 5163 c434_128_63 c407_115_58
  | 2 => entry 7010 c450_128_63 c423_115_58
  | _ => entry 7751 c356_128_63 c329_115_58
private def pr27_13_5i : List AQInterval := [⟨0, 382, 3, 3503814, 4158626, 101326560632, 96023034658, 0⟩, ⟨1, 383, 3, 4158627, 4960980, 0, 0, 0⟩, ⟨2, 410, 3, 4960981, 5998972, 0, 0, 0⟩, ⟨3, 329, 2, 5998973, 8400000, 0, 0, 0⟩]
private theorem pr27_13_5ok : Graded 27 13 5 :=
  ⟨4, pr27_13_5, pr27_13_5i, by decide +kernel⟩

private def pr28_13_5 : Nat → Ticket 28 13 5
  | 0 => entry 573 c450_123_60 c422_110_55
  | 1 => entry 5270 c450_123_60 c422_110_55
  | 2 => entry 7619 c353_123_60 c325_110_55
  | _ => entry 9820 c342_123_60 c314_110_55
private def pr28_13_5i : List AQInterval := [⟨0, 396, 3, 3634885, 4284996, 16684594658, 12885976023, 0⟩, ⟨1, 397, 3, 4284997, 4963902, 0, 0, 0⟩, ⟨2, 309, 2, 4963903, 7129351, 171376825543, 168796218455, 0⟩, ⟨3, 251, 0, 7129352, 8400000, 0, 0, 0⟩]
private theorem pr28_13_5ok : Graded 28 13 5 :=
  ⟨4, pr28_13_5, pr28_13_5i, by decide +kernel⟩

private def pr29_13_5 : Nat → Ticket 29 13 5
  | 0 => entry 562 c427_135_66 c398_122_61
  | 1 => entry 4081 c450_135_66 c421_122_61
  | 2 => entry 7109 c450_135_66 c421_122_61
  | _ => entry 6197 c375_135_66 c346_122_61
private def pr29_13_5i : List AQInterval := [⟨0, 381, 3, 3765956, 4246542, 224264404966, 214522821796, 0⟩, ⟨1, 397, 3, 4246543, 4998947, 11234821566, 6863956551, 0⟩, ⟨2, 409, 3, 4998948, 6152312, 0, 0, 0⟩, ⟨3, 344, 2, 6152313, 8400000, 63273042341, 60929014727, 0⟩]
private theorem pr29_13_5ok : Graded 29 13 5 :=
  ⟨4, pr29_13_5, pr29_13_5i, by decide +kernel⟩

private def pr30_13_5 : Nat → Ticket 30 13 5
  | 0 => entry 578 c450_128_63 c420_115_58
  | 1 => entry 5311 c450_128_63 c420_115_58
  | 2 => entry 5872 c356_128_63 c326_115_58
  | _ => entry 10231 c356_128_63 c326_115_58
private def pr30_13_5i : List AQInterval := [⟨0, 401, 3, 3897027, 4574988, 51699500023, 47288480347, 0⟩, ⟨1, 402, 3, 4574989, 5311096, 0, 0, 0⟩, ⟨2, 317, 2, 5311097, 7247780, 179754449400, 176960921957, 0⟩, ⟨3, 262, 0, 7247781, 8400000, 1057883974232, 1057506488084, 0⟩]
private theorem pr30_13_5ok : Graded 30 13 5 :=
  ⟨4, pr30_13_5, pr30_13_5i, by decide +kernel⟩

private def pr31_13_5 : Nat → Ticket 31 13 5
  | 0 => entry 574 c439_135_66 c408_122_61
  | 1 => entry 4081 c450_135_66 c419_122_61
  | 2 => entry 7109 c450_135_66 c419_122_61
  | _ => entry 6197 c375_135_66 c344_122_61
private def pr31_13_5i : List AQInterval := [⟨0, 395, 3, 4028098, 4666780, 141478058358, 134399546129, 0⟩, ⟨1, 405, 3, 4666781, 5441065, 0, 0, 0⟩, ⟨2, 417, 3, 5441066, 6457209, 0, 0, 0⟩, ⟨3, 348, 2, 6457210, 8400000, 0, 0, 0⟩]
private theorem pr31_13_5ok : Graded 31 13 5 :=
  ⟨4, pr31_13_5, pr31_13_5i, by decide +kernel⟩

private def pr32_13_5 : Nat → Ticket 32 13 5
  | 0 => entry 574 c439_135_66 c407_122_61
  | 1 => entry 5277 c439_135_66 c407_122_61
  | 2 => entry 8363 c387_135_66 c355_122_61
  | _ => entry 10797 c375_135_66 c343_122_61
private def pr32_13_5i : List AQInterval := [⟨0, 397, 3, 4159169, 4817460, 90637684052, 85596602841, 0⟩, ⟨1, 398, 3, 4817461, 5608332, 0, 0, 0⟩, ⟨2, 341, 2, 5608333, 7998275, 331547484556, 325374447083, 0⟩, ⟨3, 276, 0, 7998276, 8400000, 0, 0, 0⟩]
private theorem pr32_13_5ok : Graded 32 13 5 :=
  ⟨4, pr32_13_5, pr32_13_5i, by decide +kernel⟩

private def pr33_13_5 : Nat → Ticket 33 13 5
  | 0 => entry 574 c439_135_66 c406_122_61
  | 1 => entry 5386 c450_135_66 c417_122_61
  | 2 => entry 6197 c375_135_66 c342_122_61
  | _ => entry 10797 c375_135_66 c342_122_61
private def pr33_13_5i : List AQInterval := [⟨0, 399, 3, 4290240, 4948277, 48807973956, 44082011347, 0⟩, ⟨1, 408, 3, 4948278, 5732864, 0, 0, 0⟩, ⟨2, 335, 2, 5732865, 7828868, 221068519120, 217454323075, 0⟩, ⟨3, 276, 0, 7828869, 8400000, 997765857459, 997392558665, 0⟩]
private theorem pr33_13_5ok : Graded 33 13 5 :=
  ⟨4, pr33_13_5, pr33_13_5i, by decide +kernel⟩

private def pr34_13_5 : Nat → Ticket 34 13 5
  | 0 => entry 574 c439_135_66 c405_122_61
  | 1 => entry 5386 c450_135_66 c416_122_61
  | 2 => entry 6197 c375_135_66 c341_122_61
  | _ => entry 10797 c375_135_66 c341_122_61
private def pr34_13_5i : List AQInterval := [⟨0, 402, 3, 4421311, 5119614, 17868358374, 13463243585, 0⟩, ⟨1, 411, 3, 5119615, 5852804, 0, 0, 0⟩, ⟨2, 337, 2, 5852805, 8020097, 197801406518, 194515510017, 0⟩, ⟨3, 276, 0, 8020098, 8400000, 886510670349, 886174207945, 0⟩]
private theorem pr34_13_5ok : Graded 34 13 5 :=
  ⟨4, pr34_13_5, pr34_13_5i, by decide +kernel⟩

private def pr35_13_5 : Nat → Ticket 35 13 5
  | 0 => entry 585 c450_135_66 c415_122_61
  | 1 => entry 4081 c450_135_66 c415_122_61
  | 2 => entry 6197 c375_135_66 c340_122_61
  | _ => entry 10797 c375_135_66 c340_122_61
private def pr35_13_5i : List AQInterval := [⟨0, 412, 3, 4552382, 5226483, 19039299627, 14218173552, 0⟩, ⟨1, 415, 3, 5226484, 5840338, 0, 0, 0⟩, ⟨2, 336, 2, 5840339, 7879401, 208195864844, 204952036256, 0⟩, ⟨3, 275, 0, 7879402, 8400000, 1531550263284, 1530966184885, 0⟩]
private theorem pr35_13_5ok : Graded 35 13 5 :=
  ⟨4, pr35_13_5, pr35_13_5i, by decide +kernel⟩

private def pr36_13_5 : Nat → Ticket 36 13 5
  | 0 => entry 594 c450_144_69 c414_131_64
  | 1 => entry 4139 c450_144_69 c414_131_64
  | 2 => entry 7211 c450_144_69 c414_131_64
  | _ => entry 6607 c400_144_69 c364_131_64
private def pr36_13_5i : List AQInterval := [⟨0, 414, 3, 4683453, 5321145, 172088122643, 164480821767, 0⟩, ⟨1, 416, 3, 5321146, 6097959, 0, 0, 0⟩, ⟨2, 428, 3, 6097960, 7098231, 0, 0, 0⟩, ⟨3, 373, 2, 7098232, 8400000, 11477596402, 8784734843, 0⟩]
private theorem pr36_13_5ok : Graded 36 13 5 :=
  ⟨4, pr36_13_5, pr36_13_5i, by decide +kernel⟩

private def pr37_13_5 : Nat → Ticket 37 13 5
  | 0 => entry 594 c450_144_69 c413_131_64
  | 1 => entry 4139 c450_144_69 c413_131_64
  | _ => entry 6284 c395_123_60 c358_110_55
private def pr37_13_5i : List AQInterval := [⟨0, 416, 3, 4814524, 5482212, 108203603882, 101681780213, 0⟩, ⟨1, 419, 3, 5482213, 6232182, 0, 0, 0⟩, ⟨2, 357, 2, 6232183, 8400000, 113203447683, 110647070857, 0⟩]
private theorem pr37_13_5ok : Graded 37 13 5 :=
  ⟨3, pr37_13_5, pr37_13_5i, by decide +kernel⟩

private def pr38_13_5 : Nat → Ticket 38 13 5
  | 0 => entry 594 c450_144_69 c412_131_64
  | 1 => entry 4139 c450_144_69 c412_131_64
  | _ => entry 6284 c395_123_60 c357_110_55
private def pr38_13_5i : List AQInterval := [⟨0, 418, 3, 4945595, 5625402, 53055085134, 47380128297, 0⟩, ⟨1, 421, 3, 5625403, 6308235, 0, 0, 0⟩, ⟨2, 357, 2, 6308236, 8400000, 82446528472, 80107092803, 0⟩]
private theorem pr38_13_5ok : Graded 38 13 5 :=
  ⟨3, pr38_13_5, pr38_13_5i, by decide +kernel⟩

private def pr39_13_5 : Nat → Ticket 39 13 5
  | 0 => entry 594 c450_144_69 c411_131_64
  | 1 => entry 4139 c450_144_69 c411_131_64
  | _ => entry 6284 c395_123_60 c356_110_55
private def pr39_13_5i : List AQInterval := [⟨0, 421, 3, 5076666, 5804610, 13689168413, 8685142527, 0⟩, ⟨1, 424, 3, 5804611, 6426538, 0, 0, 0⟩, ⟨2, 358, 2, 6426539, 8400000, 52190161488, 49899544792, 0⟩]
private theorem pr39_13_5ok : Graded 39 13 5 :=
  ⟨3, pr39_13_5, pr39_13_5i, by decide +kernel⟩

private def pr40_13_5 : Nat → Ticket 40 13 5
  | 0 => entry 594 c450_144_69 c410_131_64
  | 1 => entry 4509 c450_144_69 c410_131_64
  | _ => entry 5851 c391_123_60 c351_110_55
private def pr40_13_5i : List AQInterval := [⟨0, 423, 3, 5207737, 5910919, 0, 0, 0⟩, ⟨1, 426, 3, 5910920, 6531979, 0, 0, 0⟩, ⟨2, 358, 2, 6531980, 8400000, 49623430771, 47293541678, 0⟩]
private theorem pr40_13_5ok : Graded 40 13 5 :=
  ⟨3, pr40_13_5, pr40_13_5i, by decide +kernel⟩

private def pr41_13_5 : Nat → Ticket 41 13 5
  | 0 => entry 594 c450_144_69 c409_131_64
  | 1 => entry 4135 c345_112_54 c304_99_49
  | _ => entry 5961 c275_90_42 c234_77_37
private def pr41_13_5i : List AQInterval := [⟨0, 425, 3, 5338808, 6001410, 0, 0, 0⟩, ⟨1, 315, 2, 6001411, 6980748, 0, 0, 0⟩, ⟨2, 237, 1, 6980749, 8400000, 103345767581, 102311830037, 0⟩]
private theorem pr41_13_5ok : Graded 41 13 5 :=
  ⟨3, pr41_13_5, pr41_13_5i, by decide +kernel⟩

private def pr42_13_5 : Nat → Ticket 42 13 5
  | 0 => entry 594 c450_144_69 c408_131_64
  | 1 => entry 4139 c450_144_69 c408_131_64
  | _ => entry 6284 c395_123_60 c353_110_55
private def pr42_13_5i : List AQInterval := [⟨0, 427, 3, 5469879, 6084997, 0, 0, 0⟩, ⟨1, 428, 3, 6084998, 6507355, 0, 0, 0⟩, ⟨2, 358, 2, 6507356, 8400000, 57483040171, 55172563911, 0⟩]
private theorem pr42_13_5ok : Graded 42 13 5 :=
  ⟨3, pr42_13_5, pr42_13_5i, by decide +kernel⟩

private def pr43_13_5 : Nat → Ticket 43 13 5
  | 0 => entry 594 c450_144_69 c407_131_64
  | 1 => entry 4509 c450_144_69 c407_131_64
  | _ => entry 5851 c391_123_60 c348_110_55
private def pr43_13_5i : List AQInterval := [⟨0, 429, 3, 5600950, 6162174, 0, 0, 0⟩, ⟨1, 430, 3, 6162175, 6582131, 0, 0, 0⟩, ⟨2, 357, 2, 6582132, 8400000, 46812471155, 44619433931, 0⟩]
private theorem pr43_13_5ok : Graded 43 13 5 :=
  ⟨3, pr43_13_5, pr43_13_5i, by decide +kernel⟩

private def pr44_13_5 : Nat → Ticket 44 13 5
  | 0 => entry 457 c345_112_54 c301_99_49
  | 1 => entry 4129 c395_123_60 c351_110_55
  | _ => entry 4868 c275_90_42 c231_77_37
private def pr44_13_5i : List AQInterval := [⟨0, 321, 2, 5732021, 6386588, 66907828038, 63819912545, 0⟩, ⟨1, 356, 2, 6386589, 7500555, 136471515886, 133270213223, 0⟩, ⟨2, 243, 1, 7500556, 8400000, 88017518403, 87095547641, 0⟩]
private theorem pr44_13_5ok : Graded 44 13 5 :=
  ⟨3, pr44_13_5, pr44_13_5i, by decide +kernel⟩

private def pr45_13_5 : Nat → Ticket 45 13 5
  | 0 => entry 465 c342_123_60 c297_110_55
  | 1 => entry 4623 c380_123_60 c335_110_55
  | _ => entry 5637 c342_123_60 c297_110_55
private def pr45_13_5i : List AQInterval := [⟨0, 317, 2, 5863092, 6298301, 127513614095, 116589499382, 0⟩, ⟨1, 344, 2, 6298302, 7527612, 95813457587, 93194095277, 0⟩, ⟨2, 335, 2, 7527613, 8400000, 0, 0, 0⟩]
private theorem pr45_13_5ok : Graded 45 13 5 :=
  ⟨3, pr45_13_5, pr45_13_5i, by decide +kernel⟩

private def pr46_13_5 : Nat → Ticket 46 13 5
  | 0 => entry 465 c342_123_60 c296_110_55
  | _ => entry 4623 c380_123_60 c334_110_55
private def pr46_13_5i : List AQInterval := [⟨0, 322, 2, 5994163, 6832763, 89468122534, 86575983151, 0⟩, ⟨1, 352, 2, 6832764, 8400000, 0, 0, 0⟩]
private theorem pr46_13_5ok : Graded 46 13 5 :=
  ⟨2, pr46_13_5, pr46_13_5i, by decide +kernel⟩

private def pr47_13_5 : Nat → Ticket 47 13 5
  | 0 => entry 457 c345_112_54 c298_99_49
  | _ => entry 4761 c395_123_60 c348_110_55
private def pr47_13_5i : List AQInterval := [⟨0, 326, 2, 6125234, 6917035, 0, 0, 0⟩, ⟨1, 363, 2, 6917036, 8400000, 10161995544, 8111445027, 0⟩]
private theorem pr47_13_5ok : Graded 47 13 5 :=
  ⟨2, pr47_13_5, pr47_13_5i, by decide +kernel⟩

private def pr48_13_5 : Nat → Ticket 48 13 5
  | 0 => entry 457 c345_112_54 c297_99_49
  | _ => entry 4761 c395_123_60 c347_110_55
private def pr48_13_5i : List AQInterval := [⟨0, 327, 2, 6256305, 6975290, 0, 0, 0⟩, ⟨1, 364, 2, 6975291, 8400000, 11835725198, 9774361524, 0⟩]
private theorem pr48_13_5ok : Graded 48 13 5 :=
  ⟨2, pr48_13_5, pr48_13_5i, by decide +kernel⟩

private def pr49_13_5 : Nat → Ticket 49 13 5
  | 0 => entry 457 c345_112_54 c296_99_49
  | _ => entry 4761 c395_123_60 c346_110_55
private def pr49_13_5i : List AQInterval := [⟨0, 329, 2, 6387376, 7076358, 0, 0, 0⟩, ⟨1, 365, 2, 7076359, 8400000, 0, 0, 0⟩]
private theorem pr49_13_5ok : Graded 49 13 5 :=
  ⟨2, pr49_13_5, pr49_13_5i, by decide +kernel⟩

private def pr50_13_5 : Nat → Ticket 50 13 5
  | 0 => entry 498 c375_123_60 c325_110_55
  | _ => entry 2601 c391_123_60 c341_110_55
private def pr50_13_5i : List AQInterval := [⟨0, 351, 2, 6518447, 7261596, 125489072434, 119129361120, 0⟩, ⟨1, 368, 2, 7261597, 8400000, 0, 0, 0⟩]
private theorem pr50_13_5ok : Graded 50 13 5 :=
  ⟨2, pr50_13_5, pr50_13_5i, by decide +kernel⟩

private def pr51_13_5 : Nat → Ticket 51 13 5
  | 0 => entry 457 c345_112_54 c294_99_49
  | _ => entry 3607 c395_123_60 c344_110_55
private def pr51_13_5i : List AQInterval := [⟨0, 332, 2, 6649518, 7191911, 0, 0, 0⟩, ⟨1, 367, 2, 7191912, 8400000, 0, 0, 0⟩]
private theorem pr51_13_5ok : Graded 51 13 5 :=
  ⟨2, pr51_13_5, pr51_13_5i, by decide +kernel⟩

private def pr52_13_5 : Nat → Ticket 52 13 5
  | 0 => entry 457 c345_112_54 c293_99_49
  | _ => entry 4761 c395_123_60 c343_110_55
private def pr52_13_5i : List AQInterval := [⟨0, 333, 2, 6780589, 7211069, 0, 0, 0⟩, ⟨1, 365, 2, 7211070, 8400000, 0, 0, 0⟩]
private theorem pr52_13_5ok : Graded 52 13 5 :=
  ⟨2, pr52_13_5, pr52_13_5i, by decide +kernel⟩

private def pr53_13_5 : Nat → Ticket 53 13 5
  | _ => entry 2733 c395_123_60 c342_110_55
private def pr53_13_5i : List AQInterval := [⟨0, 362, 2, 6911660, 7377853, 123020086880, 113897329711, 0⟩, ⟨0, 370, 2, 7377854, 8400000, 0, 0, 0⟩]
private theorem pr53_13_5ok : Graded 53 13 5 :=
  ⟨1, pr53_13_5, pr53_13_5i, by decide +kernel⟩

private def pr54_13_5 : Nat → Ticket 54 13 5
  | _ => entry 2733 c395_123_60 c341_110_55
private def pr54_13_5i : List AQInterval := [⟨0, 364, 2, 7042731, 7695049, 69273087349, 66358143218, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_5ok : Graded 54 13 5 :=
  ⟨1, pr54_13_5, pr54_13_5i, by decide +kernel⟩

private def pr55_13_5 : Nat → Ticket 55 13 5
  | _ => entry 510 c375_135_66 c320_122_61
private def pr55_13_5i : List AQInterval := [⟨0, 359, 2, 7173802, 8400000, 37185628, 0, 0⟩]
private theorem pr55_13_5ok : Graded 55 13 5 :=
  ⟨1, pr55_13_5, pr55_13_5i, by decide +kernel⟩

private def pr56_13_5 : Nat → Ticket 56 13 5
  | _ => entry 544 c400_144_69 c344_131_64
private def pr56_13_5i : List AQInterval := [⟨0, 377, 2, 7304873, 8400000, 181468804679, 177555255302, 0⟩]
private theorem pr56_13_5ok : Graded 56 13 5 :=
  ⟨1, pr56_13_5, pr56_13_5i, by decide +kernel⟩

private def pr57_13_5 : Nat → Ticket 57 13 5
  | _ => entry 498 c375_123_60 c318_110_55
private def pr57_13_5i : List AQInterval := [⟨0, 364, 2, 7435944, 8400000, 0, 0, 0⟩]
private theorem pr57_13_5ok : Graded 57 13 5 :=
  ⟨1, pr57_13_5, pr57_13_5i, by decide +kernel⟩

private def pr58_13_5 : Nat → Ticket 58 13 5
  | _ => entry 514 c391_123_60 c333_110_55
private def pr58_13_5i : List AQInterval := [⟨0, 375, 2, 7567015, 8400000, 0, 0, 0⟩]
private theorem pr58_13_5ok : Graded 58 13 5 :=
  ⟨1, pr58_13_5, pr58_13_5i, by decide +kernel⟩

private def pr59_13_5 : Nat → Ticket 59 13 5
  | _ => entry 518 c395_123_60 c336_110_55
private def pr59_13_5i : List AQInterval := [⟨0, 378, 2, 7698086, 8400000, 0, 0, 0⟩]
private theorem pr59_13_5ok : Graded 59 13 5 :=
  ⟨1, pr59_13_5, pr59_13_5i, by decide +kernel⟩

private def pr60_13_5 : Nat → Ticket 60 13 5
  | _ => entry 518 c395_123_60 c335_110_55
private def pr60_13_5i : List AQInterval := [⟨0, 378, 2, 7829157, 8400000, 0, 0, 0⟩]
private theorem pr60_13_5ok : Graded 60 13 5 :=
  ⟨1, pr60_13_5, pr60_13_5i, by decide +kernel⟩

theorem group_13_5 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 5) : Graded d 13 5 := by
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
  | 8 => exact pr8_13_5ok
  | 9 => exact pr9_13_5ok
  | 10 => exact pr10_13_5ok
  | 11 => exact pr11_13_5ok
  | 12 => exact pr12_13_5ok
  | 13 => exact pr13_13_5ok
  | 14 => exact pr14_13_5ok
  | 15 => exact pr15_13_5ok
  | 16 => exact pr16_13_5ok
  | 17 => exact pr17_13_5ok
  | 18 => exact pr18_13_5ok
  | 19 => exact pr19_13_5ok
  | 20 => exact pr20_13_5ok
  | 21 => exact pr21_13_5ok
  | 22 => exact pr22_13_5ok
  | 23 => exact pr23_13_5ok
  | 24 => exact pr24_13_5ok
  | 25 => exact pr25_13_5ok
  | 26 => exact pr26_13_5ok
  | 27 => exact pr27_13_5ok
  | 28 => exact pr28_13_5ok
  | 29 => exact pr29_13_5ok
  | 30 => exact pr30_13_5ok
  | 31 => exact pr31_13_5ok
  | 32 => exact pr32_13_5ok
  | 33 => exact pr33_13_5ok
  | 34 => exact pr34_13_5ok
  | 35 => exact pr35_13_5ok
  | 36 => exact pr36_13_5ok
  | 37 => exact pr37_13_5ok
  | 38 => exact pr38_13_5ok
  | 39 => exact pr39_13_5ok
  | 40 => exact pr40_13_5ok
  | 41 => exact pr41_13_5ok
  | 42 => exact pr42_13_5ok
  | 43 => exact pr43_13_5ok
  | 44 => exact pr44_13_5ok
  | 45 => exact pr45_13_5ok
  | 46 => exact pr46_13_5ok
  | 47 => exact pr47_13_5ok
  | 48 => exact pr48_13_5ok
  | 49 => exact pr49_13_5ok
  | 50 => exact pr50_13_5ok
  | 51 => exact pr51_13_5ok
  | 52 => exact pr52_13_5ok
  | 53 => exact pr53_13_5ok
  | 54 => exact pr54_13_5ok
  | 55 => exact pr55_13_5ok
  | 56 => exact pr56_13_5ok
  | 57 => exact pr57_13_5ok
  | 58 => exact pr58_13_5ok
  | 59 => exact pr59_13_5ok
  | 60 => exact pr60_13_5ok
  | _ + 61 => omega

end
end Koala7049
