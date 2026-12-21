import ProximityPrize.SubmissionLower.Bundle7049R24
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R4
import ProximityPrize.SubmissionLower.Bundle7049R6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr14_16_2 : Nat → Ticket 14 16 2
  | 0 => entry 573 c450_123_60 c436_107_58
  | 1 => entry 5270 c450_123_60 c436_107_58
  | 2 => entry 6956 c450_123_60 c436_107_58
  | 3 => entry 9181 c450_123_60 c436_107_58
  | 4 => entry 12962 c342_123_60 c328_107_58
  | _ => entry 9381 c450_123_60 c436_107_58
private def pr14_16_2i : List AQInterval := [⟨0, 366, 3, 1789270, 2666006, 0, 0, 0⟩, ⟨1, 372, 3, 2666007, 3332249, 0, 0, 0⟩, ⟨3, 383, 3, 3332250, 3752127, 0, 0, 0⟩, ⟨5, 368, 2, 3752128, 6636767, 322655335537, 320936075302, 0⟩, ⟨4, 251, 0, 6636768, 8400000, 0, 0, 0⟩]
private theorem pr14_16_2ok : Graded 14 16 2 :=
  ⟨6, pr14_16_2, pr14_16_2i, by decide +kernel⟩

private def pr15_16_2 : Nat → Ticket 15 16 2
  | 0 => entry 573 c450_123_60 c435_107_58
  | 1 => entry 5270 c450_123_60 c435_107_58
  | 2 => entry 6956 c450_123_60 c435_107_58
  | 3 => entry 8643 c417_123_60 c402_107_58
  | 4 => entry 12962 c342_123_60 c327_107_58
  | 5 => entry 7456 c450_123_60 c435_107_58
  | _ => entry 9143 c417_123_60 c402_107_58
private def pr15_16_2i : List AQInterval := [⟨0, 369, 3, 1920341, 2785126, 0, 0, 0⟩, ⟨1, 374, 3, 2785127, 3369941, 0, 0, 0⟩, ⟨5, 382, 3, 3369942, 3682566, 0, 0, 0⟩, ⟨6, 342, 2, 3682567, 6250273, 281443572930, 279888051765, 0⟩, ⟨4, 251, 0, 6250274, 8400000, 0, 0, 0⟩]
private theorem pr15_16_2ok : Graded 15 16 2 :=
  ⟨7, pr15_16_2, pr15_16_2i, by decide +kernel⟩

private def pr16_16_2 : Nat → Ticket 16 16 2
  | 0 => entry 573 c450_123_60 c434_107_58
  | 1 => entry 5270 c450_123_60 c434_107_58
  | 2 => entry 6956 c450_123_60 c434_107_58
  | 3 => entry 8054 c380_123_60 c364_107_58
  | 4 => entry 9820 c342_123_60 c326_107_58
  | 5 => entry 7892 c450_123_60 c434_107_58
  | _ => entry 9554 c380_123_60 c364_107_58
private def pr16_16_2i : List AQInterval := [⟨0, 371, 3, 2051412, 2858618, 0, 0, 0⟩, ⟨1, 375, 3, 2858619, 3369335, 0, 0, 0⟩, ⟨5, 382, 3, 3369336, 3594678, 0, 0, 0⟩, ⟨6, 314, 2, 3594679, 5681719, 288672345295, 287252086840, 0⟩, ⟨4, 251, 0, 5681720, 8400000, 0, 0, 0⟩]
private theorem pr16_16_2ok : Graded 16 16 2 :=
  ⟨7, pr16_16_2, pr16_16_2i, by decide +kernel⟩

private def pr17_16_2 : Nat → Ticket 17 16 2
  | 0 => entry 573 c450_123_60 c433_107_58
  | 1 => entry 5153 c437_123_60 c420_107_58
  | 2 => entry 5270 c450_123_60 c433_107_58
  | 3 => entry 11061 c400_123_60 c383_107_58
  | 4 => entry 9820 c342_123_60 c325_107_58
  | 5 => entry 5770 c450_123_60 c433_107_58
  | _ => entry 12561 c400_123_60 c383_107_58
private def pr17_16_2i : List AQInterval := [⟨0, 373, 3, 2182483, 2927453, 0, 0, 0⟩, ⟨1, 366, 3, 2927454, 3298752, 0, 0, 0⟩, ⟨5, 381, 3, 3298753, 3443999, 0, 0, 0⟩, ⟨6, 319, 2, 3444000, 5525120, 326370990057, 324893778882, 0⟩, ⟨4, 252, 0, 5525121, 8400000, 1176031650000, 1175631799239, 0⟩]
private theorem pr17_16_2ok : Graded 17 16 2 :=
  ⟨7, pr17_16_2, pr17_16_2i, by decide +kernel⟩

private def pr18_16_2 : Nat → Ticket 18 16 2
  | 0 => entry 573 c450_123_60 c432_107_58
  | 1 => entry 3993 c450_123_60 c432_107_58
  | 2 => entry 5270 c450_123_60 c432_107_58
  | 3 => entry 9181 c450_123_60 c432_107_58
  | 4 => entry 11061 c400_123_60 c382_107_58
  | 5 => entry 12962 c342_123_60 c324_107_58
  | _ => entry 13307 c400_123_60 c382_107_58
private def pr18_16_2i : List AQInterval := [⟨0, 375, 3, 2313554, 2990633, 0, 0, 0⟩, ⟨1, 378, 3, 2990634, 3293264, 0, 0, 0⟩, ⟨3, 379, 3, 3293265, 3372764, 0, 0, 0⟩, ⟨3, 375, 3, 3372765, 3482137, 0, 0, 0⟩, ⟨6, 310, 2, 3482138, 3504857, 303042610320, 301629470955, 0⟩, ⟨6, 318, 2, 3504858, 5448435, 323769547860, 322299455775, 0⟩, ⟨5, 247, 0, 5448436, 8400000, 1141148250000, 1140760259595, 0⟩]
private theorem pr18_16_2ok : Graded 18 16 2 :=
  ⟨7, pr18_16_2, pr18_16_2i, by decide +kernel⟩

private def pr19_16_2 : Nat → Ticket 19 16 2
  | 0 => entry 594 c450_144_69 c431_128_67
  | 1 => entry 7211 c450_144_69 c431_128_67
  | _ => entry 11511 c400_144_69 c381_128_67
private def pr19_16_2i : List AQInterval := [⟨0, 378, 3, 2444625, 3048991, 330065057016, 326602638455, 0⟩, ⟨0, 389, 3, 3048992, 3799679, 169997172541, 166601581542, 0⟩, ⟨1, 390, 3, 3799680, 4977932, 0, 0, 0⟩, ⟨2, 345, 2, 4977933, 8400000, 312098912585, 310205102810, 0⟩]
private theorem pr19_16_2ok : Graded 19 16 2 :=
  ⟨3, pr19_16_2, pr19_16_2i, by decide +kernel⟩

private def pr20_16_2 : Nat → Ticket 20 16 2
  | 0 => entry 594 c450_144_69 c430_128_67
  | 1 => entry 5463 c450_144_69 c430_128_67
  | 2 => entry 7211 c450_144_69 c430_128_67
  | _ => entry 8721 c400_144_69 c380_128_67
private def pr20_16_2i : List AQInterval := [⟨0, 380, 3, 2575696, 3277099, 240132969286, 236750881387, 0⟩, ⟨1, 381, 3, 3277100, 4182527, 0, 0, 0⟩, ⟨2, 398, 3, 4182528, 5336774, 0, 0, 0⟩, ⟨3, 354, 2, 5336775, 8400000, 320993590355, 319039044595, 0⟩]
private theorem pr20_16_2ok : Graded 20 16 2 :=
  ⟨4, pr20_16_2, pr20_16_2i, by decide +kernel⟩

private def pr21_16_2 : Nat → Ticket 21 16 2
  | 0 => entry 594 c450_144_69 c429_128_67
  | 1 => entry 5415 c445_144_69 c424_128_67
  | 2 => entry 7211 c450_144_69 c429_128_67
  | _ => entry 8721 c400_144_69 c379_128_67
private def pr21_16_2i : List AQInterval := [⟨0, 382, 3, 2706767, 3427500, 197710784920, 194355612934, 0⟩, ⟨1, 380, 3, 3427501, 4283526, 0, 0, 0⟩, ⟨2, 400, 3, 4283527, 5395639, 0, 0, 0⟩, ⟨3, 355, 2, 5395640, 8400000, 326619480123, 324654846189, 0⟩]
private theorem pr21_16_2ok : Graded 21 16 2 :=
  ⟨4, pr21_16_2, pr21_16_2i, by decide +kernel⟩

private def pr22_16_2 : Nat → Ticket 22 16 2
  | 0 => entry 594 c450_144_69 c428_128_67
  | 1 => entry 5463 c450_144_69 c428_128_67
  | 2 => entry 7211 c450_144_69 c428_128_67
  | _ => entry 8721 c400_144_69 c378_128_67
private def pr22_16_2i : List AQInterval := [⟨0, 384, 3, 2837838, 3565350, 155307400580, 151979158090, 0⟩, ⟨1, 386, 3, 3565351, 4425186, 0, 0, 0⟩, ⟨2, 402, 3, 4425187, 5448898, 0, 0, 0⟩, ⟨3, 355, 2, 5448899, 8400000, 326534880123, 324570274953, 0⟩]
private theorem pr22_16_2ok : Graded 22 16 2 :=
  ⟨4, pr22_16_2, pr22_16_2i, by decide +kernel⟩

private def pr23_16_2 : Nat → Ticket 23 16 2
  | 0 => entry 594 c450_144_69 c427_128_67
  | 1 => entry 5463 c450_144_69 c427_128_67
  | 2 => entry 7211 c450_144_69 c427_128_67
  | _ => entry 8721 c400_144_69 c377_128_67
private def pr23_16_2i : List AQInterval := [⟨0, 386, 3, 2968909, 3694228, 112925166264, 109623865255, 0⟩, ⟨1, 388, 3, 3694229, 4508786, 0, 0, 0⟩, ⟨2, 403, 3, 4508787, 5456348, 0, 0, 0⟩, ⟨3, 355, 2, 5456349, 8400000, 326429130122, 324464560907, 0⟩]
private theorem pr23_16_2ok : Graded 23 16 2 :=
  ⟨4, pr23_16_2, pr23_16_2i, by decide +kernel⟩

private def pr24_16_2 : Nat → Ticket 24 16 2
  | 0 => entry 594 c450_144_69 c426_128_67
  | 1 => entry 5463 c450_144_69 c426_128_67
  | 2 => entry 7211 c450_144_69 c426_128_67
  | _ => entry 8721 c400_144_69 c376_128_67
private def pr24_16_2i : List AQInterval := [⟨0, 388, 3, 3099980, 3817012, 70564081971, 67289733629, 0⟩, ⟨1, 390, 3, 3817013, 4588153, 0, 0, 0⟩, ⟨2, 404, 3, 4588154, 5460585, 0, 0, 0⟩, ⟨3, 354, 2, 5460586, 8400000, 279835710887, 277911563881, 0⟩]
private theorem pr24_16_2ok : Graded 24 16 2 :=
  ⟨4, pr24_16_2, pr24_16_2i, by decide +kernel⟩

private def pr25_16_2 : Nat → Ticket 25 16 2
  | 0 => entry 594 c450_144_69 c425_128_67
  | 1 => entry 5463 c450_144_69 c425_128_67
  | 2 => entry 7211 c450_144_69 c425_128_67
  | _ => entry 8721 c400_144_69 c375_128_67
private def pr25_16_2i : List AQInterval := [⟨0, 391, 3, 3231051, 3993413, 30849081971, 27588236729, 0⟩, ⟨1, 393, 3, 3993414, 4714663, 0, 0, 0⟩, ⟨2, 406, 3, 4714664, 5498405, 0, 0, 0⟩, ⟨3, 354, 2, 5498406, 8400000, 239016231506, 237122437711, 0⟩]
private theorem pr25_16_2ok : Graded 25 16 2 :=
  ⟨4, pr25_16_2, pr25_16_2i, by decide +kernel⟩

private def pr26_16_2 : Nat → Ticket 26 16 2
  | 0 => entry 594 c450_144_69 c424_128_67
  | 1 => entry 5463 c450_144_69 c424_128_67
  | 2 => entry 7211 c450_144_69 c424_128_67
  | _ => entry 8721 c400_144_69 c374_128_67
private def pr26_16_2i : List AQInterval := [⟨0, 393, 3, 3362122, 4103056, 0, 0, 0⟩, ⟨1, 395, 3, 4103057, 4782770, 0, 0, 0⟩, ⟨2, 407, 3, 4782771, 5491682, 0, 0, 0⟩, ⟨3, 353, 2, 5491683, 8400000, 233528991845, 231645325375, 0⟩]
private theorem pr26_16_2ok : Graded 26 16 2 :=
  ⟨4, pr26_16_2, pr26_16_2i, by decide +kernel⟩

private def pr27_16_2 : Nat → Ticket 27 16 2
  | 0 => entry 594 c450_144_69 c423_128_67
  | 1 => entry 5415 c445_144_69 c418_128_67
  | 2 => entry 7147 c445_144_69 c418_128_67
  | 3 => entry 9122 c425_144_69 c398_128_67
  | 4 => entry 15194 c400_144_69 c373_128_67
  | _ => entry 9622 c425_144_69 c398_128_67
private def pr27_16_2i : List AQInterval := [⟨0, 395, 3, 3493193, 4206622, 0, 0, 0⟩, ⟨1, 393, 3, 4206623, 4787505, 0, 0, 0⟩, ⟨2, 403, 3, 4787506, 5382688, 0, 0, 0⟩, ⟨5, 367, 2, 5382689, 8134432, 375504048741, 373417819791, 0⟩, ⟨4, 294, 0, 8134433, 8400000, 0, 0, 0⟩]
private theorem pr27_16_2ok : Graded 27 16 2 :=
  ⟨6, pr27_16_2, pr27_16_2i, by decide +kernel⟩

private def pr28_16_2 : Nat → Ticket 28 16 2
  | 0 => entry 476 c364_112_54 c336_96_52
  | 1 => entry 4695 c398_112_54 c370_96_52
  | 2 => entry 8701 c431_112_54 c403_96_52
  | 3 => entry 11788 c311_112_54 c283_96_52
  | _ => entry 1976 c364_112_54 c336_96_52
private def pr28_16_2i : List AQInterval := [⟨4, 312, 2, 3624264, 4357691, 151056602357, 149888525880, 0⟩, ⟨1, 338, 2, 4357692, 5760163, 30830536505, 29650721120, 0⟩, ⟨2, 379, 2, 5760164, 7981756, 0, 0, 0⟩, ⟨3, 228, 0, 7981757, 8400000, 0, 0, 0⟩]
private theorem pr28_16_2ok : Graded 28 16 2 :=
  ⟨5, pr28_16_2, pr28_16_2i, by decide +kernel⟩

private def pr29_16_2 : Nat → Ticket 29 16 2
  | 0 => entry 492 c380_112_54 c351_96_52
  | 1 => entry 4695 c398_112_54 c369_96_52
  | 2 => entry 8701 c431_112_54 c402_96_52
  | 3 => entry 11788 c311_112_54 c282_96_52
  | _ => entry 992 c380_112_54 c351_96_52
private def pr29_16_2i : List AQInterval := [⟨4, 325, 2, 3755335, 4571733, 131328293266, 130119709886, 0⟩, ⟨1, 341, 2, 4571734, 5995761, 15579030015, 14399214630, 0⟩, ⟨2, 382, 2, 5995762, 8120499, 0, 0, 0⟩, ⟨3, 228, 0, 8120500, 8400000, 0, 0, 0⟩]
private theorem pr29_16_2ok : Graded 29 16 2 :=
  ⟨5, pr29_16_2, pr29_16_2i, by decide +kernel⟩

private def pr30_16_2 : Nat → Ticket 30 16 2
  | 0 => entry 492 c380_112_54 c350_96_52
  | 1 => entry 6197 c398_112_54 c368_96_52
  | 2 => entry 8701 c431_112_54 c401_96_52
  | _ => entry 11788 c311_112_54 c281_96_52
private def pr30_16_2i : List AQInterval := [⟨1, 331, 2, 3886406, 4777593, 161058091079, 159797702936, 0⟩, ⟨1, 341, 2, 4777594, 6286989, 0, 0, 0⟩, ⟨2, 386, 2, 6286990, 8296522, 0, 0, 0⟩, ⟨3, 228, 0, 8296523, 8400000, 0, 0, 0⟩]
private theorem pr30_16_2ok : Graded 30 16 2 :=
  ⟨4, pr30_16_2, pr30_16_2i, by decide +kernel⟩

private def pr31_16_2 : Nat → Ticket 31 16 2
  | 0 => entry 492 c380_112_54 c349_96_52
  | 1 => entry 4994 c431_112_54 c400_96_52
  | 2 => entry 10797 c398_112_54 c367_96_52
  | _ => entry 11788 c311_112_54 c280_96_52
private def pr31_16_2i : List AQInterval := [⟨0, 330, 2, 4017477, 4915903, 99278986841, 98076166648, 0⟩, ⟨1, 371, 2, 4915904, 6340012, 65845335316, 64492864021, 0⟩, ⟨2, 359, 2, 6340013, 8283320, 0, 0, 0⟩, ⟨3, 228, 0, 8283321, 8400000, 0, 0, 0⟩]
private theorem pr31_16_2ok : Graded 31 16 2 :=
  ⟨4, pr31_16_2, pr31_16_2i, by decide +kernel⟩

private def pr32_16_2 : Nat → Ticket 32 16 2
  | 0 => entry 492 c380_112_54 c348_96_52
  | 1 => entry 6197 c398_112_54 c366_96_52
  | _ => entry 8931 c311_112_54 c279_96_52
private def pr32_16_2i : List AQInterval := [⟨0, 332, 2, 4148548, 5092058, 82351936841, 81154871845, 0⟩, ⟨1, 345, 2, 5092059, 6516076, 0, 0, 0⟩, ⟨2, 259, 1, 6516077, 8400000, 291439408949, 290908019617, 0⟩]
private theorem pr32_16_2ok : Graded 32 16 2 :=
  ⟨3, pr32_16_2, pr32_16_2i, by decide +kernel⟩

private def pr33_16_2 : Nat → Ticket 33 16 2
  | 0 => entry 492 c380_112_54 c347_96_52
  | 1 => entry 6197 c398_112_54 c365_96_52
  | 2 => entry 10797 c398_112_54 c365_96_52
  | _ => entry 11788 c311_112_54 c278_96_52
private def pr33_16_2i : List AQInterval := [⟨0, 333, 2, 4279619, 5202266, 63620093266, 62434530674, 0⟩, ⟨1, 346, 2, 5202267, 6547749, 0, 0, 0⟩, ⟨2, 361, 2, 6547750, 8274282, 0, 0, 0⟩, ⟨3, 229, 0, 8274283, 8400000, 761717250000, 761458266135, 0⟩]
private theorem pr33_16_2ok : Graded 33 16 2 :=
  ⟨4, pr33_16_2, pr33_16_2i, by decide +kernel⟩

private def pr34_16_2 : Nat → Ticket 34 16 2
  | 0 => entry 492 c380_112_54 c346_96_52
  | 1 => entry 6197 c398_112_54 c364_96_52
  | 2 => entry 10797 c398_112_54 c364_96_52
  | _ => entry 11788 c311_112_54 c277_96_52
private def pr34_16_2i : List AQInterval := [⟨0, 334, 2, 4410690, 5361446, 44899999699, 43725942707, 0⟩, ⟨1, 348, 2, 5361447, 6645630, 0, 0, 0⟩, ⟨2, 362, 2, 6645631, 8261343, 0, 0, 0⟩, ⟨3, 229, 0, 8261344, 8400000, 761714900000, 761455916934, 0⟩]
private theorem pr34_16_2ok : Graded 34 16 2 :=
  ⟨4, pr34_16_2, pr34_16_2i, by decide +kernel⟩

private def pr35_16_2 : Nat → Ticket 35 16 2
  | 0 => entry 492 c380_112_54 c345_96_52
  | 1 => entry 4994 c431_112_54 c396_96_52
  | 2 => entry 8701 c431_112_54 c396_96_52
  | _ => entry 11788 c311_112_54 c276_96_52
private def pr35_16_2i : List AQInterval := [⟨0, 335, 2, 4541761, 5455415, 26191656141, 25029107146, 0⟩, ⟨1, 375, 2, 5455416, 6670037, 0, 0, 0⟩, ⟨2, 389, 2, 6670038, 8205418, 0, 0, 0⟩, ⟨3, 228, 0, 8205419, 8400000, 761710200000, 761451218532, 0⟩]
private theorem pr35_16_2ok : Graded 35 16 2 :=
  ⟨4, pr35_16_2, pr35_16_2i, by decide +kernel⟩

private def pr36_16_2 : Nat → Ticket 36 16 2
  | 0 => entry 492 c380_112_54 c344_96_52
  | 1 => entry 4994 c431_112_54 c395_96_52
  | 2 => entry 8701 c431_112_54 c395_96_52
  | _ => entry 11788 c311_112_54 c275_96_52
private def pr36_16_2i : List AQInterval := [⟨0, 337, 2, 4672832, 5596403, 9264606142, 8107812344, 0⟩, ⟨1, 376, 2, 5596404, 6698380, 0, 0, 0⟩, ⟨2, 389, 2, 6698381, 8149074, 0, 0, 0⟩, ⟨3, 224, 0, 8149075, 8400000, 739147850000, 738896539731, 0⟩]
private theorem pr36_16_2ok : Graded 36 16 2 :=
  ⟨4, pr36_16_2, pr36_16_2i, by decide +kernel⟩

private def pr37_16_2 : Nat → Ticket 37 16 2
  | 0 => entry 510 c398_112_54 c361_96_52
  | 1 => entry 4994 c431_112_54 c394_96_52
  | 2 => entry 8701 c431_112_54 c394_96_52
  | _ => entry 8931 c311_112_54 c274_96_52
private def pr37_16_2i : List AQInterval := [⟨0, 352, 2, 4803903, 5659188, 34165108692, 32921986140, 0⟩, ⟨1, 377, 2, 5659189, 6722910, 0, 0, 0⟩, ⟨2, 388, 2, 6722911, 8045080, 0, 0, 0⟩, ⟨3, 273, 1, 8045081, 8400000, 224877990265, 224354303293, 0⟩]
private theorem pr37_16_2ok : Graded 37 16 2 :=
  ⟨4, pr37_16_2, pr37_16_2i, by decide +kernel⟩

private def pr38_16_2 : Nat → Ticket 38 16 2
  | 0 => entry 510 c398_112_54 c360_96_52
  | 1 => entry 4994 c431_112_54 c393_96_52
  | 2 => entry 8701 c431_112_54 c393_96_52
  | _ => entry 8931 c311_112_54 c273_96_52
private def pr38_16_2i : List AQInterval := [⟨0, 353, 2, 4934974, 5794013, 15513165161, 14281553003, 0⟩, ⟨1, 378, 2, 5794014, 6742667, 0, 0, 0⟩, ⟨2, 388, 2, 6742668, 7980195, 0, 0, 0⟩, ⟨3, 273, 1, 7980196, 8400000, 224828640265, 224304970072, 0⟩]
private theorem pr38_16_2ok : Graded 38 16 2 :=
  ⟨4, pr38_16_2, pr38_16_2i, by decide +kernel⟩

private def pr39_16_2 : Nat → Ticket 39 16 2
  | 0 => entry 514 c391_123_60 c352_107_58
  | 1 => entry 5851 c391_123_60 c352_107_58
  | 2 => entry 6763 c450_144_69 c411_128_67
  | _ => entry 2014 c391_123_60 c352_107_58
private def pr39_16_2i : List AQInterval := [⟨3, 345, 2, 5066045, 5703812, 159605528683, 158135979918, 0⟩, ⟨1, 346, 2, 5703813, 7035711, 0, 0, 0⟩, ⟨2, 410, 2, 7035712, 8400000, 307179840981, 304870942716, 0⟩]
private theorem pr39_16_2ok : Graded 39 16 2 :=
  ⟨4, pr39_16_2, pr39_16_2i, by decide +kernel⟩

private def pr40_16_2 : Nat → Ticket 40 16 2
  | 0 => entry 512 c389_123_60 c349_107_58
  | 1 => entry 5153 c437_123_60 c397_107_58
  | 2 => entry 10057 c353_123_60 c313_107_58
  | _ => entry 2012 c389_123_60 c349_107_58
private def pr40_16_2i : List AQInterval := [⟨3, 349, 2, 5197116, 6029677, 144050863804, 142574715299, 0⟩, ⟨1, 386, 2, 6029678, 7490834, 55855182385, 54264065770, 0⟩, ⟨2, 338, 2, 7490835, 8400000, 0, 0, 0⟩]
private theorem pr40_16_2ok : Graded 40 16 2 :=
  ⟨4, pr40_16_2, pr40_16_2i, by decide +kernel⟩

private def pr41_16_2 : Nat → Ticket 41 16 2
  | 0 => entry 512 c389_123_60 c348_107_58
  | 1 => entry 5153 c437_123_60 c396_107_58
  | 2 => entry 10057 c353_123_60 c312_107_58
  | _ => entry 1012 c389_123_60 c348_107_58
private def pr41_16_2i : List AQInterval := [⟨3, 350, 2, 5328187, 6202006, 94578686653, 93137614248, 0⟩, ⟨1, 387, 2, 6202007, 7639478, 6209105809, 4653584644, 0⟩, ⟨2, 340, 2, 7639479, 8400000, 0, 0, 0⟩]
private theorem pr41_16_2ok : Graded 41 16 2 :=
  ⟨4, pr41_16_2, pr41_16_2i, by decide +kernel⟩

private def pr42_16_2 : Nat → Ticket 42 16 2
  | 0 => entry 512 c389_123_60 c347_107_58
  | 1 => entry 5270 c450_123_60 c408_107_58
  | 2 => entry 9820 c342_123_60 c300_107_58
  | 3 => entry 1012 c389_123_60 c347_107_58
  | _ => entry 5770 c450_123_60 c408_107_58
private def pr42_16_2i : List AQInterval := [⟨3, 352, 2, 5459258, 6390527, 73640186653, 72206233338, 0⟩, ⟨4, 398, 2, 6390528, 7838068, 34695719921, 33061888766, 0⟩, ⟨2, 289, 1, 7838069, 8400000, 389772630927, 389065568661, 0⟩]
private theorem pr42_16_2ok : Graded 42 16 2 :=
  ⟨5, pr42_16_2, pr42_16_2i, by decide +kernel⟩

private def pr43_16_2 : Nat → Ticket 43 16 2
  | 0 => entry 512 c389_123_60 c346_107_58
  | 1 => entry 5270 c450_123_60 c407_107_58
  | _ => entry 10280 c363_123_60 c320_107_58
private def pr43_16_2i : List AQInterval := [⟨0, 355, 2, 5590329, 6520326, 55385379021, 53951534370, 0⟩, ⟨1, 400, 2, 6520327, 7894472, 13757219921, 12130507856, 0⟩, ⟨2, 349, 2, 7894473, 8400000, 0, 0, 0⟩]
private theorem pr43_16_2ok : Graded 43 16 2 :=
  ⟨3, pr43_16_2, pr43_16_2i, by decide +kernel⟩

private def pr44_16_2 : Nat → Ticket 44 16 2
  | 0 => entry 514 c391_123_60 c347_107_58
  | 1 => entry 6763 c450_144_69 c406_128_67
  | _ => entry 7263 c450_144_69 c406_128_67
private def pr44_16_2i : List AQInterval := [⟨0, 357, 2, 5721400, 6606012, 34256528684, 32829598579, 0⟩, ⟨2, 399, 2, 6606013, 8400000, 330357964219, 328099702579, 0⟩]
private theorem pr44_16_2ok : Graded 44 16 2 :=
  ⟨3, pr44_16_2, pr44_16_2i, by decide +kernel⟩

private def pr45_16_2 : Nat → Ticket 45 16 2
  | 0 => entry 523 c400_123_60 c355_107_58
  | 1 => entry 5270 c450_123_60 c405_107_58
  | _ => entry 8054 c380_123_60 c335_107_58
private def pr45_16_2i : List AQInterval := [⟨0, 367, 2, 5852471, 6781685, 59930200765, 58432284304, 0⟩, ⟨1, 403, 2, 6781686, 8040391, 0, 0, 0⟩, ⟨2, 364, 2, 8040392, 8400000, 0, 0, 0⟩]
private theorem pr45_16_2ok : Graded 45 16 2 :=
  ⟨3, pr45_16_2, pr45_16_2i, by decide +kernel⟩

private def pr46_16_2 : Nat → Ticket 46 16 2
  | 0 => entry 523 c400_123_60 c354_107_58
  | 1 => entry 5270 c450_123_60 c404_107_58
  | _ => entry 8202 c389_123_60 c343_107_58
private def pr46_16_2i : List AQInterval := [⟨0, 367, 2, 5983542, 6872073, 33690116072, 32213352337, 0⟩, ⟨1, 404, 2, 6872074, 8070879, 0, 0, 0⟩, ⟨2, 372, 2, 8070880, 8400000, 0, 0, 0⟩]
private theorem pr46_16_2ok : Graded 46 16 2 :=
  ⟨3, pr46_16_2, pr46_16_2i, by decide +kernel⟩

private def pr47_16_2 : Nat → Ticket 47 16 2
  | 0 => entry 535 c412_123_60 c365_107_58
  | 1 => entry 4509 c450_144_69 c403_128_67
  | _ => entry 1035 c412_123_60 c365_107_58
private def pr47_16_2i : List AQInterval := [⟨2, 376, 2, 6114613, 6997693, 30534010875, 29014216995, 0⟩, ⟨1, 407, 2, 6997694, 8400000, 290436122276, 288157921591, 0⟩]
private theorem pr47_16_2ok : Graded 47 16 2 :=
  ⟨3, pr47_16_2, pr47_16_2i, by decide +kernel⟩

private def pr48_16_2 : Nat → Ticket 48 16 2
  | 0 => entry 518 c395_123_60 c347_107_58
  | _ => entry 4074 c427_144_69 c379_128_67
private def pr48_16_2i : List AQInterval := [⟨0, 365, 2, 6245684, 7000744, 0, 0, 0⟩, ⟨1, 388, 2, 7000745, 8400000, 41839308940, 39874675006, 0⟩]
private theorem pr48_16_2ok : Graded 48 16 2 :=
  ⟨2, pr48_16_2, pr48_16_2i, by decide +kernel⟩

private def pr49_16_2 : Nat → Ticket 49 16 2
  | 0 => entry 535 c412_123_60 c363_107_58
  | _ => entry 3006 c450_144_69 c401_128_67
private def pr49_16_2i : List AQInterval := [⟨0, 381, 2, 6376755, 7194602, 17362237740, 15828437390, 0⟩, ⟨1, 411, 2, 7194603, 8400000, 230863622277, 228605676242, 0⟩]
private theorem pr49_16_2ok : Graded 49 16 2 :=
  ⟨2, pr49_16_2, pr49_16_2i, by decide +kernel⟩

private def pr50_16_2 : Nat → Ticket 50 16 2
  | 0 => entry 518 c395_123_60 c345_107_58
  | _ => entry 3515 c427_144_69 c377_128_67
private def pr50_16_2i : List AQInterval := [⟨0, 368, 2, 6507826, 7134640, 0, 0, 0⟩, ⟨1, 390, 2, 7134641, 8400000, 51587087939, 49602360753, 0⟩]
private theorem pr50_16_2ok : Graded 50 16 2 :=
  ⟨2, pr50_16_2, pr50_16_2i, by decide +kernel⟩

private def pr51_16_2 : Nat → Ticket 51 16 2
  | 0 => entry 518 c395_123_60 c344_107_58
  | 1 => entry 3209 c427_144_69 c376_128_67
  | _ => entry 1018 c395_123_60 c344_107_58
private def pr51_16_2i : List AQInterval := [⟨2, 369, 2, 6638897, 7198086, 0, 0, 0⟩, ⟨1, 391, 2, 7198087, 8400000, 56350527460, 54355807980, 0⟩]
private theorem pr51_16_2ok : Graded 51 16 2 :=
  ⟨3, pr51_16_2, pr51_16_2i, by decide +kernel⟩

private def pr52_16_2 : Nat → Ticket 52 16 2
  | 0 => entry 518 c395_123_60 c343_107_58
  | 1 => entry 4139 c450_144_69 c398_128_67
  | _ => entry 1869 c395_123_60 c343_107_58
private def pr52_16_2i : List AQInterval := [⟨2, 369, 2, 6769968, 7215346, 0, 0, 0⟩, ⟨1, 407, 2, 7215347, 8400000, 171197185272, 169009858852, 0⟩]
private theorem pr52_16_2ok : Graded 52 16 2 :=
  ⟨3, pr52_16_2, pr52_16_2i, by decide +kernel⟩

private def pr53_16_2 : Nat → Ticket 53 16 2
  | 0 => entry 544 c400_144_69 c347_128_67
  | _ => entry 3793 c400_144_69 c347_128_67
private def pr53_16_2i : List AQInterval := [⟨0, 378, 2, 6901039, 8024935, 107143509200, 105196829595, 0⟩, ⟨1, 383, 2, 8024936, 8400000, 0, 0, 0⟩]
private theorem pr53_16_2ok : Graded 53 16 2 :=
  ⟨2, pr53_16_2, pr53_16_2i, by decide +kernel⟩

private def pr54_16_2 : Nat → Ticket 54 16 2
  | 0 => entry 544 c400_144_69 c346_128_67
  | _ => entry 2874 c400_144_69 c346_128_67
private def pr54_16_2i : List AQInterval := [⟨0, 378, 2, 7032110, 8165879, 31137499572, 29248919252, 0⟩, ⟨1, 385, 2, 8165880, 8400000, 0, 0, 0⟩]
private theorem pr54_16_2ok : Graded 54 16 2 :=
  ⟨2, pr54_16_2, pr54_16_2i, by decide +kernel⟩

private def pr55_16_2 : Nat → Ticket 55 16 2
  | 0 => entry 557 c413_144_69 c358_128_67
  | _ => entry 3793 c400_144_69 c345_128_67
private def pr55_16_2i : List AQInterval := [⟨0, 390, 2, 7163181, 8339912, 87394021410, 85383913190, 0⟩, ⟨1, 387, 2, 8339913, 8400000, 0, 0, 0⟩]
private theorem pr55_16_2ok : Graded 55 16 2 :=
  ⟨2, pr55_16_2, pr55_16_2i, by decide +kernel⟩

private def pr56_16_2 : Nat → Ticket 56 16 2
  | _ => entry 571 c427_144_69 c371_128_67
private def pr56_16_2i : List AQInterval := [⟨0, 400, 2, 7294252, 8400000, 97054783906, 94971474502, 0⟩]
private theorem pr56_16_2ok : Graded 56 16 2 :=
  ⟨1, pr56_16_2, pr56_16_2i, by decide +kernel⟩

private def pr57_16_2 : Nat → Ticket 57 16 2
  | _ => entry 571 c427_144_69 c370_128_67
private def pr57_16_2i : List AQInterval := [⟨0, 399, 2, 7425323, 8400000, 53283714925, 51240072675, 0⟩]
private theorem pr57_16_2ok : Graded 57 16 2 :=
  ⟨1, pr57_16_2, pr57_16_2i, by decide +kernel⟩

private def pr58_16_2 : Nat → Ticket 58 16 2
  | _ => entry 594 c450_144_69 c392_128_67
private def pr58_16_2i : List AQInterval := [⟨0, 417, 2, 7556394, 8400000, 139201872277, 136975091237, 0⟩]
private theorem pr58_16_2ok : Graded 58 16 2 :=
  ⟨1, pr58_16_2, pr58_16_2i, by decide +kernel⟩

private def pr59_16_2 : Nat → Ticket 59 16 2
  | _ => entry 594 c450_144_69 c391_128_67
private def pr59_16_2i : List AQInterval := [⟨0, 417, 2, 7687465, 8400000, 99999193220, 97802474555, 0⟩]
private theorem pr59_16_2ok : Graded 59 16 2 :=
  ⟨1, pr59_16_2, pr59_16_2i, by decide +kernel⟩

private def pr60_16_2 : Nat → Ticket 60 16 2
  | _ => entry 594 c450_144_69 c390_128_67
private def pr60_16_2i : List AQInterval := [⟨0, 419, 2, 7818536, 8400000, 147215351396, 144969162646, 0⟩]
private theorem pr60_16_2ok : Graded 60 16 2 :=
  ⟨1, pr60_16_2, pr60_16_2i, by decide +kernel⟩

theorem group_16_2 (d : Nat) (h1 : 14 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 16 2) : Graded d 16 2 := by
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
  | 13 => omega
  | 14 => exact pr14_16_2ok
  | 15 => exact pr15_16_2ok
  | 16 => exact pr16_16_2ok
  | 17 => exact pr17_16_2ok
  | 18 => exact pr18_16_2ok
  | 19 => exact pr19_16_2ok
  | 20 => exact pr20_16_2ok
  | 21 => exact pr21_16_2ok
  | 22 => exact pr22_16_2ok
  | 23 => exact pr23_16_2ok
  | 24 => exact pr24_16_2ok
  | 25 => exact pr25_16_2ok
  | 26 => exact pr26_16_2ok
  | 27 => exact pr27_16_2ok
  | 28 => exact pr28_16_2ok
  | 29 => exact pr29_16_2ok
  | 30 => exact pr30_16_2ok
  | 31 => exact pr31_16_2ok
  | 32 => exact pr32_16_2ok
  | 33 => exact pr33_16_2ok
  | 34 => exact pr34_16_2ok
  | 35 => exact pr35_16_2ok
  | 36 => exact pr36_16_2ok
  | 37 => exact pr37_16_2ok
  | 38 => exact pr38_16_2ok
  | 39 => exact pr39_16_2ok
  | 40 => exact pr40_16_2ok
  | 41 => exact pr41_16_2ok
  | 42 => exact pr42_16_2ok
  | 43 => exact pr43_16_2ok
  | 44 => exact pr44_16_2ok
  | 45 => exact pr45_16_2ok
  | 46 => exact pr46_16_2ok
  | 47 => exact pr47_16_2ok
  | 48 => exact pr48_16_2ok
  | 49 => exact pr49_16_2ok
  | 50 => exact pr50_16_2ok
  | 51 => exact pr51_16_2ok
  | 52 => exact pr52_16_2ok
  | 53 => exact pr53_16_2ok
  | 54 => exact pr54_16_2ok
  | 55 => exact pr55_16_2ok
  | 56 => exact pr56_16_2ok
  | 57 => exact pr57_16_2ok
  | 58 => exact pr58_16_2ok
  | 59 => exact pr59_16_2ok
  | 60 => exact pr60_16_2ok
  | _ + 61 => omega

end
end Koala7049
