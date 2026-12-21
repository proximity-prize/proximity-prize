import ProximityPrize.SubmissionLower.Bundle7049R0
import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R36
import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R19
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R32
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr8_16_8 : Nat → Ticket 8 16 8
  | 0 => entry 585 c450_135_66 c442_119_58
  | 1 => entry 5386 c450_135_66 c442_119_58
  | 2 => entry 7109 c450_135_66 c442_119_58
  | _ => entry 8180 c375_135_66 c367_119_58
private def pr8_16_8i : List AQInterval := [⟨0, 353, 3, 1002844, 1713539, 367108593372, 364022178619, 0⟩, ⟨1, 355, 3, 1713540, 2754568, 99403909886, 96621459502, 0⟩, ⟨2, 375, 3, 2754569, 4265248, 0, 0, 0⟩, ⟨3, 276, 0, 4265249, 8400000, 0, 0, 0⟩]
private theorem pr8_16_8ok : Graded 8 16 8 :=
  ⟨4, pr8_16_8, pr8_16_8i, by decide +kernel⟩

private def pr9_16_8 : Nat → Ticket 9 16 8
  | 0 => entry 582 c450_132_66 c441_116_58
  | 1 => entry 5352 c450_132_66 c441_116_58
  | 2 => entry 9324 c450_132_66 c441_116_58
  | 3 => entry 13918 c367_132_66 c358_116_58
  | _ => entry 9824 c450_132_66 c441_116_58
private def pr9_16_8i : List AQInterval := [⟨0, 356, 3, 1133915, 2080750, 196543462131, 193689828837, 0⟩, ⟨1, 362, 3, 2080751, 3217319, 0, 0, 0⟩, ⟨4, 361, 2, 3217320, 6295445, 569423865104, 567404627510, 0⟩, ⟨3, 270, 0, 6295446, 8400000, 0, 0, 0⟩]
private theorem pr9_16_8ok : Graded 9 16 8 :=
  ⟨5, pr9_16_8, pr9_16_8i, by decide +kernel⟩

private def pr10_16_8 : Nat → Ticket 10 16 8
  | 0 => entry 573 c450_123_60 c440_107_52
  | 1 => entry 5270 c450_123_60 c440_107_52
  | 2 => entry 9181 c450_123_60 c440_107_52
  | 3 => entry 12962 c342_123_60 c332_107_52
  | _ => entry 9681 c450_123_60 c440_107_52
private def pr10_16_8i : List AQInterval := [⟨0, 358, 3, 1264986, 2299708, 0, 0, 0⟩, ⟨1, 366, 3, 2299709, 3183916, 0, 0, 0⟩, ⟨4, 361, 2, 3183917, 6085066, 405523377729, 403769703765, 0⟩, ⟨3, 251, 0, 6085067, 8400000, 0, 0, 0⟩]
private theorem pr10_16_8ok : Graded 10 16 8 :=
  ⟨5, pr10_16_8, pr10_16_8i, by decide +kernel⟩

private def pr11_16_8 : Nat → Ticket 11 16 8
  | 0 => entry 578 c450_128_63 c439_112_55
  | 1 => entry 5311 c450_128_63 c439_112_55
  | 2 => entry 9253 c450_128_63 c439_112_55
  | 3 => entry 13504 c356_128_63 c345_112_55
  | _ => entry 9753 c450_128_63 c439_112_55
private def pr11_16_8i : List AQInterval := [⟨0, 360, 3, 1396057, 2392927, 24587155968, 21986813664, 0⟩, ⟨1, 368, 3, 2392928, 3429408, 0, 0, 0⟩, ⟨4, 364, 2, 3429409, 6413111, 475111424641, 473211773376, 0⟩, ⟨3, 262, 0, 6413112, 8400000, 0, 0, 0⟩]
private theorem pr11_16_8ok : Graded 11 16 8 :=
  ⟨5, pr11_16_8, pr11_16_8i, by decide +kernel⟩

private def pr12_16_8 : Nat → Ticket 12 16 8
  | 0 => entry 582 c450_132_66 c438_116_58
  | 1 => entry 5352 c450_132_66 c438_116_58
  | 2 => entry 9324 c450_132_66 c438_116_58
  | _ => entry 10544 c367_132_66 c355_116_58
private def pr12_16_8i : List AQInterval := [⟨0, 362, 3, 1527128, 2454685, 95007052468, 92220170830, 0⟩, ⟨1, 368, 3, 2454686, 3494577, 0, 0, 0⟩, ⟨2, 385, 3, 3494578, 4815671, 0, 0, 0⟩, ⟨3, 271, 0, 4815672, 8400000, 1529683150000, 1529163057729, 0⟩]
private theorem pr12_16_8ok : Graded 12 16 8 :=
  ⟨4, pr12_16_8, pr12_16_8i, by decide +kernel⟩

private def pr13_16_8 : Nat → Ticket 13 16 8
  | 0 => entry 585 c450_135_66 c437_119_58
  | 1 => entry 5386 c450_135_66 c437_119_58
  | 2 => entry 9383 c450_135_66 c437_119_58
  | _ => entry 8180 c375_135_66 c362_119_58
private def pr13_16_8i : List AQInterval := [⟨0, 364, 3, 1658199, 2515961, 150025091210, 147090658242, 0⟩, ⟨1, 369, 3, 2515962, 3566387, 0, 0, 0⟩, ⟨2, 386, 3, 3566388, 4961420, 0, 0, 0⟩, ⟨3, 277, 0, 4961421, 8400000, 1637531700000, 1636974939222, 0⟩]
private theorem pr13_16_8ok : Graded 13 16 8 :=
  ⟨4, pr13_16_8, pr13_16_8i, by decide +kernel⟩

private def pr14_16_8 : Nat → Ticket 14 16 8
  | 0 => entry 582 c450_132_66 c436_116_58
  | 1 => entry 5352 c450_132_66 c436_116_58
  | 2 => entry 9279 c447_132_66 c433_116_58
  | _ => entry 10544 c367_132_66 c353_116_58
private def pr14_16_8i : List AQInterval := [⟨0, 366, 3, 1789270, 2691214, 27378779386, 24636398852, 0⟩, ⟨1, 372, 3, 2691215, 3660909, 0, 0, 0⟩, ⟨2, 385, 3, 3660910, 4815192, 0, 0, 0⟩, ⟨3, 264, 0, 4815193, 8400000, 1472463000000, 1471962362580, 0⟩]
private theorem pr14_16_8ok : Graded 14 16 8 :=
  ⟨4, pr14_16_8, pr14_16_8i, by decide +kernel⟩

private def pr15_16_8 : Nat → Ticket 15 16 8
  | 0 => entry 585 c450_135_66 c435_119_58
  | 1 => entry 5386 c450_135_66 c435_119_58
  | 2 => entry 9193 c439_135_66 c424_119_58
  | _ => entry 10797 c375_135_66 c360_119_58
private def pr15_16_8i : List AQInterval := [⟨0, 369, 3, 1920341, 2826316, 79828255235, 76928895171, 0⟩, ⟨1, 374, 3, 2826317, 3799104, 0, 0, 0⟩, ⟨2, 382, 3, 3799105, 4990439, 0, 0, 0⟩, ⟨3, 271, 0, 4990440, 8400000, 1586010300000, 1585471056498, 0⟩]
private theorem pr15_16_8ok : Graded 15 16 8 :=
  ⟨4, pr15_16_8, pr15_16_8i, by decide +kernel⟩

private def pr16_16_8 : Nat → Ticket 16 16 8
  | 0 => entry 585 c450_135_66 c434_119_58
  | 1 => entry 5386 c450_135_66 c434_119_58
  | 2 => entry 7109 c450_135_66 c434_119_58
  | _ => entry 10797 c375_135_66 c359_119_58
private def pr16_16_8i : List AQInterval := [⟨0, 371, 3, 2051412, 2945843, 44037769269, 41161791141, 0⟩, ⟨1, 376, 3, 2945844, 3880365, 0, 0, 0⟩, ⟨2, 394, 3, 3880366, 4891282, 0, 0, 0⟩, ⟨3, 298, 1, 4891283, 8400000, 924806297400, 923730735535, 0⟩]
private theorem pr16_16_8ok : Graded 16 16 8 :=
  ⟨4, pr16_16_8, pr16_16_8i, by decide +kernel⟩

private def pr17_16_8 : Nat → Ticket 17 16 8
  | 0 => entry 582 c450_132_66 c433_116_58
  | 1 => entry 5352 c450_132_66 c433_116_58
  | 2 => entry 9279 c447_132_66 c430_116_58
  | _ => entry 10798 c379_132_66 c362_116_58
private def pr17_16_8i : List AQInterval := [⟨0, 373, 3, 2182483, 3082911, 0, 0, 0⟩, ⟨1, 379, 3, 3082912, 3926007, 0, 0, 0⟩, ⟨2, 389, 3, 3926008, 4833755, 0, 0, 0⟩, ⟨3, 329, 2, 4833756, 8400000, 0, 0, 0⟩]
private theorem pr17_16_8ok : Graded 17 16 8 :=
  ⟨4, pr17_16_8, pr17_16_8i, by decide +kernel⟩

private def pr18_16_8 : Nat → Ticket 18 16 8
  | 0 => entry 594 c450_144_69 c432_128_61
  | 1 => entry 4103 c445_144_69 c427_128_61
  | 2 => entry 7211 c450_144_69 c432_128_61
  | _ => entry 11511 c400_144_69 c382_128_61
private def pr18_16_8i : List AQInterval := [⟨0, 376, 3, 2313554, 2913016, 350646341520, 347164544813, 0⟩, ⟨1, 373, 3, 2913017, 3676632, 61791722281, 58672413497, 0⟩, ⟨2, 388, 3, 3676633, 4870178, 0, 0, 0⟩, ⟨3, 344, 2, 4870179, 8400000, 294943922982, 293064253110, 0⟩]
private theorem pr18_16_8ok : Graded 18 16 8 :=
  ⟨4, pr18_16_8, pr18_16_8i, by decide +kernel⟩

private def pr19_16_8 : Nat → Ticket 19 16 8
  | 0 => entry 585 c450_135_66 c431_119_58
  | 1 => entry 5386 c450_135_66 c431_119_58
  | 2 => entry 7109 c450_135_66 c431_119_58
  | _ => entry 11039 c387_135_66 c368_119_58
private def pr19_16_8i : List AQInterval := [⟨0, 377, 3, 2444625, 3284990, 0, 0, 0⟩, ⟨1, 382, 3, 3284991, 4100161, 0, 0, 0⟩, ⟨2, 397, 3, 4100162, 4885990, 0, 0, 0⟩, ⟨3, 335, 2, 4885991, 8400000, 96695915211, 95157091548, 0⟩]
private theorem pr19_16_8ok : Graded 19 16 8 :=
  ⟨4, pr19_16_8, pr19_16_8i, by decide +kernel⟩

private def pr20_16_8 : Nat → Ticket 20 16 8
  | 0 => entry 594 c450_144_69 c430_128_61
  | 1 => entry 5415 c445_144_69 c425_128_61
  | 2 => entry 7211 c450_144_69 c430_128_61
  | _ => entry 8721 c400_144_69 c380_128_61
private def pr20_16_8i : List AQInterval := [⟨0, 380, 3, 2575696, 3305552, 218940669285, 215565786768, 0⟩, ⟨1, 378, 3, 3305553, 4167740, 0, 0, 0⟩, ⟨2, 398, 3, 4167741, 5288797, 0, 0, 0⟩, ⟨3, 354, 2, 5288798, 8400000, 308747740355, 306797358184, 0⟩]
private theorem pr20_16_8ok : Graded 20 16 8 :=
  ⟨4, pr20_16_8, pr20_16_8i, by decide +kernel⟩

private def pr21_16_8 : Nat → Ticket 21 16 8
  | 0 => entry 594 c450_144_69 c429_128_61
  | 1 => entry 5463 c450_144_69 c429_128_61
  | 2 => entry 7211 c450_144_69 c429_128_61
  | _ => entry 8721 c400_144_69 c379_128_61
private def pr21_16_8i : List AQInterval := [⟨0, 382, 3, 2706767, 3442631, 176687684920, 173339660788, 0⟩, ⟨1, 384, 3, 3442632, 4313172, 0, 0, 0⟩, ⟨2, 400, 3, 4313173, 5344041, 0, 0, 0⟩, ⟨3, 354, 2, 5344042, 8400000, 308698390354, 306748024962, 0⟩]
private theorem pr21_16_8ok : Graded 21 16 8 :=
  ⟨4, pr21_16_8, pr21_16_8i, by decide +kernel⟩

private def pr22_16_8 : Nat → Ticket 22 16 8
  | 0 => entry 594 c450_144_69 c428_128_61
  | 1 => entry 5463 c450_144_69 c428_128_61
  | 2 => entry 7211 c450_144_69 c428_128_61
  | _ => entry 8721 c400_144_69 c378_128_61
private def pr22_16_8i : List AQInterval := [⟨0, 384, 3, 2837838, 3572989, 134453500580, 131132348416, 0⟩, ⟨1, 386, 3, 3572990, 4398787, 0, 0, 0⟩, ⟨2, 401, 3, 4398788, 5352907, 0, 0, 0⟩, ⟨3, 353, 2, 5352908, 8400000, 262368171186, 260458192048, 0⟩]
private theorem pr22_16_8ok : Graded 22 16 8 :=
  ⟨4, pr22_16_8, pr22_16_8i, by decide +kernel⟩

private def pr23_16_8 : Nat → Ticket 23 16 8
  | 0 => entry 594 c450_144_69 c427_128_61
  | 1 => entry 4139 c450_144_69 c427_128_61
  | 2 => entry 7211 c450_144_69 c427_128_61
  | _ => entry 8929 c413_144_69 c390_128_61
private def pr23_16_8i : List AQInterval := [⟨0, 386, 3, 2968909, 3699130, 92240466264, 88946198053, 0⟩, ⟨1, 390, 3, 3699131, 4416772, 0, 0, 0⟩, ⟨2, 401, 3, 4416773, 5317527, 0, 0, 0⟩, ⟨3, 360, 2, 5317528, 8400000, 251494665957, 249544255821, 0⟩]
private theorem pr23_16_8ok : Graded 23 16 8 :=
  ⟨4, pr23_16_8, pr23_16_8i, by decide +kernel⟩

private def pr24_16_8 : Nat → Ticket 24 16 8
  | 0 => entry 594 c450_144_69 c426_128_61
  | 1 => entry 4139 c450_144_69 c426_128_61
  | 2 => entry 7211 c450_144_69 c426_128_61
  | 3 => entry 9434 c445_144_69 c421_128_61
  | _ => entry 9934 c445_144_69 c421_128_61
private def pr24_16_8i : List AQInterval := [⟨0, 388, 3, 3099980, 3819498, 50048581971, 46781208899, 0⟩, ⟨1, 392, 3, 3819499, 4495415, 0, 0, 0⟩, ⟨2, 402, 3, 4495416, 5320587, 0, 0, 0⟩, ⟨4, 382, 2, 5320588, 8400000, 431643038471, 429409667279, 0⟩]
private theorem pr24_16_8ok : Graded 24 16 8 :=
  ⟨5, pr24_16_8, pr24_16_8i, by decide +kernel⟩

private def pr25_16_8 : Nat → Ticket 25 16 8
  | 0 => entry 594 c450_144_69 c425_128_61
  | 1 => entry 4509 c450_144_69 c425_128_61
  | 2 => entry 8776 c391_123_60 c366_107_52
  | _ => entry 10144 c450_144_69 c425_128_61
private def pr25_16_8i : List AQInterval := [⟨0, 391, 3, 3231051, 3989583, 0, 0, 0⟩, ⟨1, 395, 3, 3989584, 4660670, 0, 0, 0⟩, ⟨2, 335, 2, 4660671, 7228974, 51766502530, 50432572030, 0⟩, ⟨3, 331, 0, 7228975, 8400000, 0, 0, 0⟩]
private theorem pr25_16_8ok : Graded 25 16 8 :=
  ⟨4, pr25_16_8, pr25_16_8i, by decide +kernel⟩

private def pr26_16_8 : Nat → Ticket 26 16 8
  | 0 => entry 594 c450_144_69 c424_128_61
  | 1 => entry 4509 c450_144_69 c424_128_61
  | 2 => entry 8776 c391_123_60 c365_107_52
  | _ => entry 10144 c450_144_69 c424_128_61
private def pr26_16_8i : List AQInterval := [⟨0, 393, 3, 3362122, 4092611, 0, 0, 0⟩, ⟨1, 397, 3, 4092612, 4724459, 0, 0, 0⟩, ⟨2, 336, 2, 4724460, 7221683, 54370294734, 53029249938, 0⟩, ⟨3, 332, 0, 7221684, 8400000, 2258932800000, 2258164762848, 0⟩]
private theorem pr26_16_8ok : Graded 26 16 8 :=
  ⟨4, pr26_16_8, pr26_16_8i, by decide +kernel⟩

private def pr27_16_8 : Nat → Ticket 27 16 8
  | 0 => entry 594 c450_144_69 c423_128_61
  | 1 => entry 4509 c450_144_69 c423_128_61
  | 2 => entry 8776 c391_123_60 c364_107_52
  | _ => entry 10144 c450_144_69 c423_128_61
private def pr27_16_8i : List AQInterval := [⟨0, 395, 3, 3493193, 4189572, 0, 0, 0⟩, ⟨1, 398, 3, 4189573, 4738644, 0, 0, 0⟩, ⟨2, 335, 2, 4738645, 7158496, 51766502530, 50432572030, 0⟩, ⟨3, 330, 0, 7158497, 8400000, 2239117600000, 2238356300016, 0⟩]
private theorem pr27_16_8ok : Graded 27 16 8 :=
  ⟨4, pr27_16_8, pr27_16_8i, by decide +kernel⟩

private def pr28_16_8 : Nat → Ticket 28 16 8
  | 0 => entry 594 c450_144_69 c422_128_61
  | 1 => entry 4509 c450_144_69 c422_128_61
  | 2 => entry 6088 c412_123_60 c384_107_52
  | 3 => entry 10144 c450_144_69 c422_128_61
  | _ => entry 6588 c412_123_60 c384_107_52
private def pr28_16_8i : List AQInterval := [⟨0, 397, 3, 3624264, 4280892, 0, 0, 0⟩, ⟨1, 400, 3, 4280893, 4790390, 0, 0, 0⟩, ⟨4, 353, 2, 4790391, 6713363, 150306530765, 148801857161, 0⟩, ⟨3, 407, 2, 6713364, 8400000, 357834080584, 355499652671, 0⟩]
private theorem pr28_16_8ok : Graded 28 16 8 :=
  ⟨5, pr28_16_8, pr28_16_8i, by decide +kernel⟩

private def pr29_16_8 : Nat → Ticket 29 16 8
  | 0 => entry 594 c450_144_69 c421_128_61
  | 1 => entry 4509 c450_144_69 c421_128_61
  | 2 => entry 6088 c412_123_60 c383_107_52
  | 3 => entry 10144 c450_144_69 c421_128_61
  | _ => entry 6588 c412_123_60 c383_107_52
private def pr29_16_8i : List AQInterval := [⟨0, 399, 3, 3755335, 4366491, 0, 0, 0⟩, ⟨1, 401, 3, 4366492, 4793813, 0, 0, 0⟩, ⟨4, 352, 2, 4793814, 6599864, 147702738561, 146205179253, 0⟩, ⟨3, 405, 2, 6599865, 8400000, 387535730584, 385191204110, 0⟩]
private theorem pr29_16_8ok : Graded 29 16 8 :=
  ⟨5, pr29_16_8, pr29_16_8i, by decide +kernel⟩

private def pr30_16_8 : Nat → Ticket 30 16 8
  | 0 => entry 594 c450_144_69 c420_128_61
  | 1 => entry 4509 c450_144_69 c420_128_61
  | 2 => entry 6088 c412_123_60 c382_107_52
  | 3 => entry 6763 c450_144_69 c420_128_61
  | _ => entry 6588 c412_123_60 c382_107_52
private def pr30_16_8i : List AQInterval := [⟨0, 402, 3, 3886406, 4484616, 0, 0, 0⟩, ⟨1, 403, 3, 4484617, 4823285, 0, 0, 0⟩, ⟨4, 352, 2, 4823286, 6557832, 147702738562, 146205179253, 0⟩, ⟨3, 405, 2, 6557833, 8400000, 387512230584, 385167712100, 0⟩]
private theorem pr30_16_8ok : Graded 30 16 8 :=
  ⟨5, pr30_16_8, pr30_16_8i, by decide +kernel⟩

private def pr31_16_8 : Nat → Ticket 31 16 8
  | 0 => entry 492 c380_112_54 c349_96_46
  | 1 => entry 6197 c398_112_54 c367_96_46
  | _ => entry 8931 c311_112_54 c280_96_46
private def pr31_16_8i : List AQInterval := [⟨0, 330, 2, 4017477, 4929455, 93385186841, 92184370539, 0⟩, ⟨1, 343, 2, 4929456, 6376053, 0, 0, 0⟩, ⟨2, 258, 1, 6376054, 8400000, 300101508949, 299567174503, 0⟩]
private theorem pr31_16_8ok : Graded 31 16 8 :=
  ⟨3, pr31_16_8, pr31_16_8i, by decide +kernel⟩

private def pr32_16_8 : Nat → Ticket 32 16 8
  | 0 => entry 594 c450_144_69 c418_128_61
  | 1 => entry 2004 c450_144_69 c418_128_61
  | 2 => entry 5851 c391_123_60 c359_107_52
  | 3 => entry 6763 c450_144_69 c418_128_61
  | 4 => entry 7297 c391_123_60 c359_107_52
  | _ => entry 6963 c450_144_69 c418_128_61
private def pr32_16_8i : List AQInterval := [⟨0, 406, 3, 4148548, 4614686, 0, 0, 0⟩, ⟨1, 408, 3, 4614687, 4718965, 0, 0, 0⟩, ⟨4, 327, 2, 4718966, 4732168, 161605486941, 160221756369, 0⟩, ⟨2, 336, 2, 4732169, 6033317, 159382332576, 157955919424, 0⟩, ⟨5, 395, 2, 6033318, 8400000, 336345785271, 334102308327, 0⟩]
private theorem pr32_16_8ok : Graded 32 16 8 :=
  ⟨6, pr32_16_8, pr32_16_8i, by decide +kernel⟩

private def pr33_16_8 : Nat → Ticket 33 16 8
  | 0 => entry 492 c380_112_54 c347_96_46
  | 1 => entry 6197 c398_112_54 c365_96_46
  | 2 => entry 8701 c431_112_54 c398_96_46
  | _ => entry 11788 c311_112_54 c278_96_46
private def pr33_16_8i : List AQInterval := [⟨0, 333, 2, 4279619, 5205547, 57810893266, 56627305802, 0⟩, ⟨1, 346, 2, 5205548, 6514644, 0, 0, 0⟩, ⟨2, 388, 2, 6514645, 8205380, 0, 0, 0⟩, ⟨3, 229, 0, 8205381, 8400000, 766078850000, 765818383191, 0⟩]
private theorem pr33_16_8ok : Graded 33 16 8 :=
  ⟨4, pr33_16_8, pr33_16_8i, by decide +kernel⟩

private def pr34_16_8 : Nat → Ticket 34 16 8
  | 0 => entry 492 c380_112_54 c346_96_46
  | 1 => entry 6197 c398_112_54 c364_96_46
  | 2 => entry 8701 c431_112_54 c397_96_46
  | _ => entry 11788 c311_112_54 c277_96_46
private def pr34_16_8i : List AQInterval := [⟨0, 335, 2, 4410690, 5366590, 40912043266, 39734201411, 0⟩, ⟨1, 348, 2, 5366591, 6611493, 0, 0, 0⟩, ⟨2, 389, 2, 6611494, 8198175, 0, 0, 0⟩, ⟨3, 229, 0, 8198176, 8400000, 766074150000, 765813684789, 0⟩]
private theorem pr34_16_8ok : Graded 34 16 8 :=
  ⟨4, pr34_16_8, pr34_16_8i, by decide +kernel⟩

private def pr35_16_8 : Nat → Ticket 35 16 8
  | 0 => entry 492 c380_112_54 c345_96_46
  | 1 => entry 4994 c431_112_54 c396_96_46
  | 2 => entry 8701 c431_112_54 c396_96_46
  | _ => entry 11788 c311_112_54 c276_96_46
private def pr35_16_8i : List AQInterval := [⟨0, 335, 2, 4541761, 5453898, 20495256141, 19334643922, 0⟩, ⟨1, 375, 2, 5453899, 6639674, 0, 0, 0⟩, ⟨2, 388, 2, 6639675, 8099793, 0, 0, 0⟩, ⟨3, 226, 0, 8099794, 8400000, 749182350000, 748927628001, 0⟩]
private theorem pr35_16_8ok : Graded 35 16 8 :=
  ⟨4, pr35_16_8, pr35_16_8i, by decide +kernel⟩

private def pr36_16_8 : Nat → Ticket 36 16 8
  | 0 => entry 492 c380_112_54 c344_96_46
  | 1 => entry 4994 c431_112_54 c395_96_46
  | 2 => entry 8701 c431_112_54 c395_96_46
  | _ => entry 11788 c311_112_54 c275_96_46
private def pr36_16_8i : List AQInterval := [⟨0, 337, 2, 4672832, 5584248, 3596406142, 2441539532, 0⟩, ⟨1, 376, 2, 5584249, 6665564, 0, 0, 0⟩, ⟨2, 388, 2, 6665565, 8041919, 0, 0, 0⟩, ⟨3, 272, 1, 8041920, 8400000, 0, 0, 0⟩]
private theorem pr36_16_8ok : Graded 36 16 8 :=
  ⟨4, pr36_16_8, pr36_16_8i, by decide +kernel⟩

private def pr37_16_8 : Nat → Ticket 37 16 8
  | 0 => entry 510 c398_112_54 c361_96_46
  | 1 => entry 4994 c431_112_54 c394_96_46
  | 2 => entry 8701 c431_112_54 c394_96_46
  | _ => entry 8931 c311_112_54 c274_96_46
private def pr37_16_8i : List AQInterval := [⟨0, 352, 2, 4803903, 5661150, 28073908692, 26832857148, 0⟩, ⟨1, 377, 2, 5661151, 6686948, 0, 0, 0⟩, ⟨2, 388, 2, 6686949, 7978960, 0, 0, 0⟩, ⟨3, 273, 1, 7978961, 8400000, 222311790265, 221788975801, 0⟩]
private theorem pr37_16_8ok : Graded 37 16 8 :=
  ⟨4, pr37_16_8, pr37_16_8i, by decide +kernel⟩

private def pr38_16_8 : Nat → Ticket 38 16 8
  | 0 => entry 498 c375_123_60 c337_107_52
  | 1 => entry 4059 c412_123_60 c374_107_52
  | 2 => entry 6763 c450_144_69 c412_128_61
  | 3 => entry 530 c410_120_60 c372_104_52
  | _ => entry 4605 c375_123_60 c337_107_52
private def pr38_16_8i : List AQInterval := [⟨3, 356, 2, 4934974, 5212114, 173214352971, 171719633309, 0⟩, ⟨4, 325, 2, 5212115, 5403962, 78887899770, 77582493570, 0⟩, ⟨1, 360, 2, 5403963, 6545030, 90146522973, 88656077961, 0⟩, ⟨2, 403, 2, 6545031, 8400000, 376504851396, 374180704216, 0⟩]
private theorem pr38_16_8ok : Graded 38 16 8 :=
  ⟨5, pr38_16_8, pr38_16_8i, by decide +kernel⟩

private def pr39_16_8 : Nat → Ticket 39 16 8
  | 0 => entry 514 c391_123_60 c352_107_52
  | 1 => entry 5851 c391_123_60 c352_107_52
  | 2 => entry 6763 c450_144_69 c411_128_61
  | _ => entry 2014 c391_123_60 c352_107_52
private def pr39_16_8i : List AQInterval := [⟨3, 346, 2, 5066045, 5752346, 159328221036, 157852656600, 0⟩, ⟨1, 347, 2, 5752347, 7108315, 0, 0, 0⟩, ⟨2, 411, 2, 7108316, 8400000, 297873830584, 295559789156, 0⟩]
private theorem pr39_16_8ok : Graded 39 16 8 :=
  ⟨4, pr39_16_8, pr39_16_8i, by decide +kernel⟩

private def pr40_16_8 : Nat → Ticket 40 16 8
  | 0 => entry 512 c389_123_60 c349_107_52
  | 1 => entry 5153 c437_123_60 c397_107_52
  | 2 => entry 10057 c353_123_60 c313_107_52
  | _ => entry 2012 c389_123_60 c349_107_52
private def pr40_16_8i : List AQInterval := [⟨3, 349, 2, 5197116, 6042903, 141125113804, 139649960054, 0⟩, ⟨1, 385, 2, 6042904, 7499918, 24052655809, 22491067837, 0⟩, ⟨2, 339, 2, 7499919, 8400000, 0, 0, 0⟩]
private theorem pr40_16_8ok : Graded 40 16 8 :=
  ⟨4, pr40_16_8, pr40_16_8i, by decide +kernel⟩

private def pr41_16_8 : Nat → Ticket 41 16 8
  | 0 => entry 512 c389_123_60 c348_107_52
  | 1 => entry 5153 c437_123_60 c396_107_52
  | 2 => entry 10057 c353_123_60 c312_107_52
  | _ => entry 1012 c389_123_60 c348_107_52
private def pr41_16_8i : List AQInterval := [⟨3, 350, 2, 5328187, 6210498, 91723436653, 90283335033, 0⟩, ⟨1, 387, 2, 6210499, 7629487, 3128255809, 1573782133, 0⟩, ⟨2, 341, 2, 7629488, 8400000, 0, 0, 0⟩]
private theorem pr41_16_8ok : Graded 41 16 8 :=
  ⟨4, pr41_16_8, pr41_16_8i, by decide +kernel⟩

private def pr42_16_8 : Nat → Ticket 42 16 8
  | 0 => entry 512 c389_123_60 c347_107_52
  | 1 => entry 5270 c450_123_60 c408_107_52
  | 2 => entry 9820 c342_123_60 c300_107_52
  | 3 => entry 1012 c389_123_60 c347_107_52
  | _ => entry 5770 c450_123_60 c408_107_52
private def pr42_16_8i : List AQInterval := [⟨3, 352, 2, 5459258, 6395314, 70799036652, 69366049328, 0⟩, ⟨4, 398, 2, 6395315, 7842154, 31459769920, 29827038988, 0⟩, ⟨2, 289, 1, 7842155, 8400000, 388372030927, 387665444865, 0⟩]
private theorem pr42_16_8ok : Graded 42 16 8 :=
  ⟨5, pr42_16_8, pr42_16_8i, by decide +kernel⟩

private def pr43_16_8 : Nat → Ticket 43 16 8
  | 0 => entry 512 c389_123_60 c346_107_52
  | 1 => entry 5270 c450_123_60 c407_107_52
  | _ => entry 10425 c370_123_60 c327_107_52
private def pr43_16_8i : List AQInterval := [⟨0, 355, 2, 5590329, 6522464, 52544229021, 51111350361, 0⟩, ⟨1, 400, 2, 6522465, 7883462, 10535369921, 8909753285, 0⟩, ⟨2, 355, 2, 7883463, 8400000, 0, 0, 0⟩]
private theorem pr43_16_8ok : Graded 43 16 8 :=
  ⟨3, pr43_16_8, pr43_16_8i, by decide +kernel⟩

private def pr44_16_8 : Nat → Ticket 44 16 8
  | 0 => entry 514 c391_123_60 c347_107_52
  | _ => entry 6763 c450_144_69 c406_128_61
private def pr44_16_8i : List AQInterval := [⟨0, 357, 2, 5721400, 6606647, 31429478684, 30003509776, 0⟩, ⟨1, 398, 2, 6606648, 8400000, 232410016936, 230227177700, 0⟩]
private theorem pr44_16_8ok : Graded 44 16 8 :=
  ⟨2, pr44_16_8, pr44_16_8i, by decide +kernel⟩

private def pr45_16_8 : Nat → Ticket 45 16 8
  | 0 => entry 521 c389_132_66 c344_116_58
  | 1 => entry 5326 c447_132_66 c402_116_58
  | 2 => entry 6052 c367_132_66 c322_116_58
  | _ => entry 2021 c389_132_66 c344_116_58
private def pr45_16_8i : List AQInterval := [⟨3, 353, 2, 5852471, 6633494, 133844623497, 132219888957, 0⟩, ⟨1, 398, 2, 6633495, 8140499, 68274642037, 66447315454, 0⟩, ⟨2, 360, 2, 8140500, 8400000, 0, 0, 0⟩]
private theorem pr45_16_8ok : Graded 45 16 8 :=
  ⟨4, pr45_16_8, pr45_16_8i, by decide +kernel⟩

private def pr46_16_8 : Nat → Ticket 46 16 8
  | 0 => entry 535 c412_123_60 c366_107_52
  | 1 => entry 4509 c450_144_69 c404_128_61
  | 2 => entry 1035 c412_123_60 c366_107_52
  | _ => entry 5009 c450_144_69 c404_128_61
private def pr46_16_8i : List AQInterval := [⟨2, 374, 2, 5983542, 6853052, 48448060874, 46922176217, 0⟩, ⟨3, 405, 2, 6853053, 8400000, 266574243220, 264320889038, 0⟩]
private theorem pr46_16_8ok : Graded 46 16 8 :=
  ⟨4, pr46_16_8, pr46_16_8i, by decide +kernel⟩

private def pr47_16_8 : Nat → Ticket 47 16 8
  | 0 => entry 535 c412_123_60 c365_107_52
  | 1 => entry 4509 c450_144_69 c403_128_61
  | _ => entry 1035 c412_123_60 c365_107_52
private def pr47_16_8i : List AQInterval := [⟨2, 376, 2, 6114613, 6999757, 27523660875, 26004890514, 0⟩, ⟨1, 407, 2, 6999758, 8400000, 236851443220, 234608194790, 0⟩]
private theorem pr47_16_8ok : Graded 47 16 8 :=
  ⟨3, pr47_16_8, pr47_16_8i, by decide +kernel⟩

private def pr48_16_8 : Nat → Ticket 48 16 8
  | 0 => entry 518 c395_123_60 c347_107_52
  | _ => entry 4139 c450_144_69 c402_128_61
private def pr48_16_8i : List AQInterval := [⟨0, 365, 2, 6245684, 6988241, 0, 0, 0⟩, ⟨1, 406, 2, 6988242, 8400000, 192422374740, 190219416684, 0⟩]
private theorem pr48_16_8ok : Graded 48 16 8 :=
  ⟨2, pr48_16_8, pr48_16_8i, by decide +kernel⟩

private def pr49_16_8 : Nat → Ticket 49 16 8
  | 0 => entry 529 c397_132_66 c348_116_58
  | _ => entry 6313 c389_132_66 c340_116_58
private def pr49_16_8i : List AQInterval := [⟨0, 369, 2, 6376755, 7405785, 32550169049, 30916370653, 0⟩, ⟨1, 363, 2, 7405786, 8400000, 0, 0, 0⟩]
private theorem pr49_16_8ok : Graded 49 16 8 :=
  ⟨2, pr49_16_8, pr49_16_8i, by decide +kernel⟩

private def pr50_16_8 : Nat → Ticket 50 16 8
  | 0 => entry 544 c400_144_69 c350_128_61
  | 1 => entry 5125 c413_144_69 c363_128_61
  | _ => entry 562 c431_131_67 c381_115_59
private def pr50_16_8i : List AQInterval := [⟨2, 391, 2, 6507826, 7066377, 127393630748, 125577133012, 0⟩, ⟨1, 376, 2, 7066378, 8400000, 0, 0, 0⟩]
private theorem pr50_16_8ok : Graded 50 16 8 :=
  ⟨3, pr50_16_8, pr50_16_8i, by decide +kernel⟩

private def pr51_16_8 : Nat → Ticket 51 16 8
  | 0 => entry 544 c400_144_69 c349_128_61
  | _ => entry 2874 c400_144_69 c349_128_61
private def pr51_16_8i : List AQInterval := [⟨1, 373, 2, 6638897, 7616110, 186472449175, 184490788551, 0⟩, ⟨1, 379, 2, 7616111, 8400000, 0, 0, 0⟩]
private theorem pr51_16_8ok : Graded 51 16 8 :=
  ⟨2, pr51_16_8, pr51_16_8i, by decide +kernel⟩

private def pr52_16_8 : Nat → Ticket 52 16 8
  | 0 => entry 544 c400_144_69 c348_128_61
  | _ => entry 2874 c400_144_69 c348_128_61
private def pr52_16_8i : List AQInterval := [⟨0, 376, 2, 6769968, 7818178, 124620459200, 122667837432, 0⟩, ⟨1, 381, 2, 7818179, 8400000, 0, 0, 0⟩]
private theorem pr52_16_8ok : Graded 52 16 8 :=
  ⟨2, pr52_16_8, pr52_16_8i, by decide +kernel⟩

private def pr53_16_8 : Nat → Ticket 53 16 8
  | 0 => entry 544 c400_144_69 c347_128_61
  | _ => entry 3793 c400_144_69 c347_128_61
private def pr53_16_8i : List AQInterval := [⟨0, 378, 2, 6901039, 8029143, 94897659199, 92955143183, 0⟩, ⟨1, 383, 2, 8029144, 8400000, 0, 0, 0⟩]
private theorem pr53_16_8ok : Graded 53 16 8 :=
  ⟨2, pr53_16_8, pr53_16_8i, by decide +kernel⟩

private def pr54_16_8 : Nat → Ticket 54 16 8
  | 0 => entry 544 c400_144_69 c346_128_61
  | _ => entry 2874 c400_144_69 c346_128_61
private def pr54_16_8i : List AQInterval := [⟨0, 378, 2, 7032110, 8154310, 19272349572, 17387803403, 0⟩, ⟨1, 385, 2, 8154311, 8400000, 0, 0, 0⟩]
private theorem pr54_16_8ok : Graded 54 16 8 :=
  ⟨2, pr54_16_8, pr54_16_8i, by decide +kernel⟩

private def pr55_16_8 : Nat → Ticket 55 16 8
  | 0 => entry 561 c429_132_66 c374_116_58
  | 1 => entry 3684 c397_132_66 c342_116_58
  | _ => entry 3734 c397_132_66 c342_116_58
private def pr55_16_8i : List AQInterval := [⟨0, 401, 2, 7163181, 8107912, 16060001963, 14258359235, 0⟩, ⟨2, 381, 2, 8107913, 8400000, 0, 0, 0⟩]
private theorem pr55_16_8ok : Graded 55 16 8 :=
  ⟨3, pr55_16_8, pr55_16_8i, by decide +kernel⟩

private def pr56_16_8 : Nat → Ticket 56 16 8
  | _ => entry 571 c427_144_69 c371_128_61
private def pr56_16_8i : List AQInterval := [⟨0, 400, 2, 7294252, 8400000, 83984083905, 81905218539, 0⟩]
private theorem pr56_16_8ok : Graded 56 16 8 :=
  ⟨1, pr56_16_8, pr56_16_8i, by decide +kernel⟩

private def pr57_16_8 : Nat → Ticket 57 16 8
  | _ => entry 544 c400_144_69 c343_128_61
private def pr57_16_8i : List AQInterval := [⟨0, 381, 2, 7425323, 8400000, 0, 0, 0⟩]
private theorem pr57_16_8ok : Graded 57 16 8 :=
  ⟨1, pr57_16_8, pr57_16_8i, by decide +kernel⟩

private def pr58_16_8 : Nat → Ticket 58 16 8
  | _ => entry 544 c400_144_69 c342_128_61
private def pr58_16_8i : List AQInterval := [⟨0, 381, 2, 7556394, 8400000, 0, 0, 0⟩]
private theorem pr58_16_8ok : Graded 58 16 8 :=
  ⟨1, pr58_16_8, pr58_16_8i, by decide +kernel⟩

private def pr59_16_8 : Nat → Ticket 59 16 8
  | _ => entry 594 c450_144_69 c391_128_61
private def pr59_16_8i : List AQInterval := [⟨0, 417, 2, 7687465, 8400000, 86230543220, 84038505896, 0⟩]
private theorem pr59_16_8ok : Graded 59 16 8 :=
  ⟨1, pr59_16_8, pr59_16_8i, by decide +kernel⟩

private def pr60_16_8 : Nat → Ticket 60 16 8
  | _ => entry 594 c450_144_69 c390_128_61
private def pr60_16_8i : List AQInterval := [⟨0, 419, 2, 7818536, 8400000, 133129451396, 130888051852, 0⟩]
private theorem pr60_16_8ok : Graded 60 16 8 :=
  ⟨1, pr60_16_8, pr60_16_8i, by decide +kernel⟩

theorem group_16_8 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 16 8) : Graded d 16 8 := by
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
  | 8 => exact pr8_16_8ok
  | 9 => exact pr9_16_8ok
  | 10 => exact pr10_16_8ok
  | 11 => exact pr11_16_8ok
  | 12 => exact pr12_16_8ok
  | 13 => exact pr13_16_8ok
  | 14 => exact pr14_16_8ok
  | 15 => exact pr15_16_8ok
  | 16 => exact pr16_16_8ok
  | 17 => exact pr17_16_8ok
  | 18 => exact pr18_16_8ok
  | 19 => exact pr19_16_8ok
  | 20 => exact pr20_16_8ok
  | 21 => exact pr21_16_8ok
  | 22 => exact pr22_16_8ok
  | 23 => exact pr23_16_8ok
  | 24 => exact pr24_16_8ok
  | 25 => exact pr25_16_8ok
  | 26 => exact pr26_16_8ok
  | 27 => exact pr27_16_8ok
  | 28 => exact pr28_16_8ok
  | 29 => exact pr29_16_8ok
  | 30 => exact pr30_16_8ok
  | 31 => exact pr31_16_8ok
  | 32 => exact pr32_16_8ok
  | 33 => exact pr33_16_8ok
  | 34 => exact pr34_16_8ok
  | 35 => exact pr35_16_8ok
  | 36 => exact pr36_16_8ok
  | 37 => exact pr37_16_8ok
  | 38 => exact pr38_16_8ok
  | 39 => exact pr39_16_8ok
  | 40 => exact pr40_16_8ok
  | 41 => exact pr41_16_8ok
  | 42 => exact pr42_16_8ok
  | 43 => exact pr43_16_8ok
  | 44 => exact pr44_16_8ok
  | 45 => exact pr45_16_8ok
  | 46 => exact pr46_16_8ok
  | 47 => exact pr47_16_8ok
  | 48 => exact pr48_16_8ok
  | 49 => exact pr49_16_8ok
  | 50 => exact pr50_16_8ok
  | 51 => exact pr51_16_8ok
  | 52 => exact pr52_16_8ok
  | 53 => exact pr53_16_8ok
  | 54 => exact pr54_16_8ok
  | 55 => exact pr55_16_8ok
  | 56 => exact pr56_16_8ok
  | 57 => exact pr57_16_8ok
  | 58 => exact pr58_16_8ok
  | 59 => exact pr59_16_8ok
  | 60 => exact pr60_16_8ok
  | _ + 61 => omega

end
end Koala7049
