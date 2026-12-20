import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_16_7 : Nat → Ticket 9 16 7
  | 0 => entry 573 c450_123_60 c441_107_53
  | 1 => entry 6801 c437_123_60 c428_107_53
  | 2 => entry 9181 c450_123_60 c441_107_53
  | _ => entry 17109 c342_123_60 c333_107_53
private def pr9_16_7i : List AQInterval := [⟨0, 355, 3, 1134006, 2201547, 0, 0, 0⟩, ⟨1, 352, 3, 2201548, 3211945, 0, 0, 0⟩, ⟨2, 362, 2, 3211946, 6380499, 336402246694, 333643973556, 0⟩, ⟨3, 251, 0, 6380500, 8400000, 0, 0, 0⟩]
private theorem pr9_16_7ok : Graded 9 16 7 :=
  ⟨4, pr9_16_7, pr9_16_7i, by decide +kernel⟩

private def pr10_16_7 : Nat → Ticket 10 16 7
  | 0 => entry 573 c450_123_60 c440_107_53
  | 1 => entry 5270 c450_123_60 c440_107_53
  | 2 => entry 9181 c450_123_60 c440_107_53
  | _ => entry 12962 c342_123_60 c332_107_53
private def pr10_16_7i : List AQInterval := [⟨0, 357, 3, 1265077, 2302843, 0, 0, 0⟩, ⟨1, 366, 3, 2302844, 3237819, 0, 0, 0⟩, ⟨2, 362, 2, 3237820, 6222072, 367115207641, 363885239856, 0⟩, ⟨3, 251, 0, 6222073, 8400000, 0, 0, 0⟩]
private theorem pr10_16_7ok : Graded 10 16 7 :=
  ⟨4, pr10_16_7, pr10_16_7i, by decide +kernel⟩

private def pr11_16_7 : Nat → Ticket 11 16 7
  | 0 => entry 573 c450_123_60 c439_107_53
  | 1 => entry 5270 c450_123_60 c439_107_53
  | 2 => entry 8977 c437_123_60 c426_107_53
  | _ => entry 12962 c342_123_60 c331_107_53
private def pr11_16_7i : List AQInterval := [⟨0, 359, 3, 1396148, 2399937, 0, 0, 0⟩, ⟨1, 367, 3, 2399938, 3256172, 0, 0, 0⟩, ⟨2, 352, 2, 3256173, 5997598, 357795476868, 354464420703, 0⟩, ⟨3, 251, 0, 5997599, 8400000, 0, 0, 0⟩]
private theorem pr11_16_7ok : Graded 11 16 7 :=
  ⟨4, pr11_16_7, pr11_16_7i, by decide +kernel⟩

private def pr12_16_7 : Nat → Ticket 12 16 7
  | 0 => entry 585 c450_135_66 c438_119_59
  | 1 => entry 5386 c450_135_66 c438_119_59
  | 2 => entry 9193 c439_135_66 c427_119_59
  | _ => entry 10797 c375_135_66 c363_119_59
private def pr12_16_7i : List AQInterval := [⟨0, 361, 3, 1527219, 2383642, 163837427517, 158273319988, 0⟩, ⟨1, 366, 3, 2383643, 3475341, 0, 0, 0⟩, ⟨2, 376, 3, 3475342, 4895575, 0, 0, 0⟩, ⟨3, 276, 0, 4895576, 8400000, 0, 0, 0⟩]
private theorem pr12_16_7ok : Graded 12 16 7 :=
  ⟨4, pr12_16_7, pr12_16_7i, by decide +kernel⟩

private def pr13_16_7 : Nat → Ticket 13 16 7
  | 0 => entry 585 c450_135_66 c437_119_59
  | 1 => entry 5386 c450_135_66 c437_119_59
  | 2 => entry 9383 c450_135_66 c437_119_59
  | _ => entry 8180 c375_135_66 c362_119_59
private def pr13_16_7i : List AQInterval := [⟨0, 363, 3, 1658290, 2513338, 123698404835, 118497288311, 0⟩, ⟨1, 368, 3, 2513339, 3570843, 0, 0, 0⟩, ⟨2, 385, 3, 3570844, 4974377, 0, 0, 0⟩, ⟨3, 276, 0, 4974378, 8400000, 943697216119, 943308729969, 0⟩]
private theorem pr13_16_7ok : Graded 13 16 7 :=
  ⟨4, pr13_16_7, pr13_16_7i, by decide +kernel⟩

private def pr14_16_7 : Nat → Ticket 14 16 7
  | 0 => entry 585 c450_135_66 c436_119_59
  | 1 => entry 5386 c450_135_66 c436_119_59
  | 2 => entry 8995 c427_135_66 c413_119_59
  | _ => entry 10797 c375_135_66 c361_119_59
private def pr14_16_7i : List AQInterval := [⟨0, 365, 3, 1789361, 2640766, 117460899432, 98354936712, 0⟩, ⟨1, 370, 3, 2640767, 3662500, 0, 0, 0⟩, ⟨2, 370, 3, 3662501, 4868208, 0, 0, 0⟩, ⟨3, 272, 0, 4868209, 8400000, 1564965661283, 1564437886420, 0⟩]
private theorem pr14_16_7ok : Graded 14 16 7 :=
  ⟨4, pr14_16_7, pr14_16_7i, by decide +kernel⟩

private def pr15_16_7 : Nat → Ticket 15 16 7
  | 0 => entry 585 c450_135_66 c435_119_59
  | 1 => entry 5386 c450_135_66 c435_119_59
  | 2 => entry 9383 c450_135_66 c435_119_59
  | _ => entry 10797 c375_135_66 c360_119_59
private def pr15_16_7i : List AQInterval := [⟨0, 368, 3, 1920432, 2824723, 83063654217, 66376097999, 0⟩, ⟨1, 373, 3, 2824724, 3805221, 0, 0, 0⟩, ⟨2, 389, 3, 3805222, 5076295, 0, 0, 0⟩, ⟨3, 273, 0, 5076296, 8400000, 1531270632809, 1530743033995, 0⟩]
private theorem pr15_16_7ok : Graded 15 16 7 :=
  ⟨4, pr15_16_7, pr15_16_7i, by decide +kernel⟩

private def pr16_16_7 : Nat → Ticket 16 16 7
  | 0 => entry 585 c450_135_66 c434_119_59
  | 1 => entry 5386 c450_135_66 c434_119_59
  | 2 => entry 7109 c450_135_66 c434_119_59
  | _ => entry 10797 c375_135_66 c359_119_59
private def pr16_16_7i : List AQInterval := [⟨0, 370, 3, 2051503, 2944784, 47255391237, 40517656439, 0⟩, ⟨1, 375, 3, 2944785, 3887428, 0, 0, 0⟩, ⟨2, 393, 3, 3887429, 4906478, 0, 0, 0⟩, ⟨3, 299, 1, 4906479, 8400000, 898453223342, 896384457523, 0⟩]
private theorem pr16_16_7ok : Graded 16 16 7 :=
  ⟨4, pr16_16_7, pr16_16_7i, by decide +kernel⟩

private def pr17_16_7 : Nat → Ticket 17 16 7
  | 0 => entry 585 c450_135_66 c433_119_59
  | 1 => entry 5386 c450_135_66 c433_119_59
  | 2 => entry 7109 c450_135_66 c433_119_59
  | _ => entry 10797 c375_135_66 c358_119_59
private def pr17_16_7i : List AQInterval := [⟨0, 372, 3, 2182574, 3060918, 11461948677, 7203842684, 0⟩, ⟨1, 377, 3, 3060919, 3965690, 0, 0, 0⟩, ⟨2, 395, 3, 3965691, 4944028, 0, 0, 0⟩, ⟨3, 328, 2, 4944029, 8400000, 0, 0, 0⟩]
private theorem pr17_16_7ok : Graded 17 16 7 :=
  ⟨4, pr17_16_7, pr17_16_7i, by decide +kernel⟩

private def pr18_16_7 : Nat → Ticket 18 16 7
  | 0 => entry 585 c450_135_66 c432_119_59
  | 1 => entry 5386 c450_135_66 c432_119_59
  | 2 => entry 7109 c450_135_66 c432_119_59
  | _ => entry 10797 c375_135_66 c357_119_59
private def pr18_16_7i : List AQInterval := [⟨0, 374, 3, 2313645, 3176554, 14254198805, 9712008798, 0⟩, ⟨1, 379, 3, 3176555, 4040164, 0, 0, 0⟩, ⟨2, 395, 3, 4040165, 4909423, 0, 0, 0⟩, ⟨3, 326, 2, 4909424, 8400000, 0, 0, 0⟩]
private theorem pr18_16_7ok : Graded 18 16 7 :=
  ⟨4, pr18_16_7, pr18_16_7i, by decide +kernel⟩

private def pr19_16_7 : Nat → Ticket 19 16 7
  | 0 => entry 585 c450_135_66 c431_119_59
  | 1 => entry 5386 c450_135_66 c431_119_59
  | 2 => entry 7109 c450_135_66 c431_119_59
  | _ => entry 11039 c387_135_66 c368_119_59
private def pr19_16_7i : List AQInterval := [⟨0, 376, 3, 2444716, 3286046, 0, 0, 0⟩, ⟨1, 381, 3, 3286047, 4109974, 0, 0, 0⟩, ⟨2, 396, 3, 4109975, 4904503, 0, 0, 0⟩, ⟨3, 334, 2, 4904504, 8400000, 28839356541, 26578747308, 0⟩]
private theorem pr19_16_7ok : Graded 19 16 7 :=
  ⟨4, pr19_16_7, pr19_16_7i, by decide +kernel⟩

private def pr20_16_7 : Nat → Ticket 20 16 7
  | 0 => entry 594 c450_144_69 c430_128_62
  | 1 => entry 4103 c445_144_69 c425_128_62
  | 2 => entry 7211 c450_144_69 c430_128_62
  | _ => entry 8721 c400_144_69 c380_128_62
private def pr20_16_7i : List AQInterval := [⟨0, 379, 3, 2575787, 3289658, 192676401158, 185332463339, 0⟩, ⟨1, 379, 3, 3289659, 4105444, 0, 0, 0⟩, ⟨2, 395, 3, 4105445, 5223804, 0, 0, 0⟩, ⟨3, 352, 2, 5223805, 8400000, 248551289138, 245393561916, 0⟩]
private theorem pr20_16_7ok : Graded 20 16 7 :=
  ⟨4, pr20_16_7, pr20_16_7i, by decide +kernel⟩

private def pr21_16_7 : Nat → Ticket 21 16 7
  | 0 => entry 594 c450_144_69 c429_128_62
  | 1 => entry 5415 c445_144_69 c424_128_62
  | 2 => entry 7211 c450_144_69 c429_128_62
  | _ => entry 8721 c400_144_69 c379_128_62
private def pr21_16_7i : List AQInterval := [⟨0, 381, 3, 2706858, 3437183, 138155220521, 132426928349, 0⟩, ⟨1, 379, 3, 3437184, 4271942, 0, 0, 0⟩, ⟨2, 398, 3, 4271943, 5329187, 0, 0, 0⟩, ⟨3, 353, 2, 5329188, 8400000, 218632480137, 215523520955, 0⟩]
private theorem pr21_16_7ok : Graded 21 16 7 :=
  ⟨4, pr21_16_7, pr21_16_7i, by decide +kernel⟩

private def pr22_16_7 : Nat → Ticket 22 16 7
  | 0 => entry 594 c450_144_69 c428_128_62
  | 1 => entry 5463 c450_144_69 c428_128_62
  | 2 => entry 7211 c450_144_69 c428_128_62
  | _ => entry 8721 c400_144_69 c378_128_62
private def pr22_16_7i : List AQInterval := [⟨0, 383, 3, 2837929, 3569817, 96015697398, 85533678260, 0⟩, ⟨1, 385, 3, 3569818, 4414730, 0, 0, 0⟩, ⟨2, 401, 3, 4414731, 5426056, 0, 0, 0⟩, ⟨3, 354, 2, 5426057, 8400000, 195865623886, 192543155428, 0⟩]
private theorem pr22_16_7ok : Graded 22 16 7 :=
  ⟨4, pr22_16_7, pr22_16_7i, by decide +kernel⟩

private def pr23_16_7 : Nat → Ticket 23 16 7
  | 0 => entry 594 c450_144_69 c427_128_62
  | 1 => entry 5463 c450_144_69 c427_128_62
  | 2 => entry 7211 c450_144_69 c427_128_62
  | _ => entry 8721 c400_144_69 c377_128_62
private def pr23_16_7i : List AQInterval := [⟨0, 385, 3, 2969000, 3696596, 53810652628, 43980483374, 0⟩, ⟨1, 387, 3, 3696597, 4496386, 0, 0, 0⟩, ⟨2, 402, 3, 4496387, 5432328, 0, 0, 0⟩, ⟨3, 353, 2, 5432329, 8400000, 183306484437, 180118703798, 0⟩]
private theorem pr23_16_7ok : Graded 23 16 7 :=
  ⟨4, pr23_16_7, pr23_16_7i, by decide +kernel⟩

private def pr24_16_7 : Nat → Ticket 24 16 7
  | 0 => entry 594 c450_144_69 c426_128_62
  | 1 => entry 4139 c450_144_69 c426_128_62
  | 2 => entry 7211 c450_144_69 c426_128_62
  | _ => entry 9122 c425_144_69 c401_128_62
private def pr24_16_7i : List AQInterval := [⟨0, 387, 3, 3100071, 3818063, 11599513079, 6485863191, 0⟩, ⟨1, 391, 3, 3818064, 4511654, 0, 0, 0⟩, ⟨2, 401, 3, 4511655, 5354823, 0, 0, 0⟩, ⟨3, 369, 2, 5354824, 8400000, 324422507117, 320033136480, 0⟩]
private theorem pr24_16_7ok : Graded 24 16 7 :=
  ⟨4, pr24_16_7, pr24_16_7i, by decide +kernel⟩

private def pr25_16_7 : Nat → Ticket 25 16 7
  | 0 => entry 594 c450_144_69 c425_128_62
  | 1 => entry 4509 c450_144_69 c425_128_62
  | 2 => entry 8776 c391_123_60 c366_107_53
  | _ => entry 10144 c450_144_69 c425_128_62
private def pr25_16_7i : List AQInterval := [⟨0, 390, 3, 3231142, 3991392, 0, 0, 0⟩, ⟨1, 394, 3, 3991393, 4681718, 0, 0, 0⟩, ⟨2, 334, 2, 4681719, 7252487, 29585382585, 27488342678, 0⟩, ⟨3, 331, 0, 7252488, 8400000, 0, 0, 0⟩]
private theorem pr25_16_7ok : Graded 25 16 7 :=
  ⟨4, pr25_16_7, pr25_16_7i, by decide +kernel⟩

private def pr26_16_7 : Nat → Ticket 26 16 7
  | 0 => entry 594 c450_144_69 c424_128_62
  | 1 => entry 4509 c450_144_69 c424_128_62
  | 2 => entry 8776 c391_123_60 c365_107_53
  | _ => entry 10144 c450_144_69 c424_128_62
private def pr26_16_7i : List AQInterval := [⟨0, 392, 3, 3362213, 4098017, 0, 0, 0⟩, ⟨1, 396, 3, 4098018, 4748792, 0, 0, 0⟩, ⟨2, 335, 2, 4748793, 7302428, 27687211058, 25605818822, 0⟩, ⟨3, 331, 0, 7302429, 8400000, 514935600224, 514394059609, 0⟩]
private theorem pr26_16_7ok : Graded 26 16 7 :=
  ⟨4, pr26_16_7, pr26_16_7i, by decide +kernel⟩

private def pr27_16_7 : Nat → Ticket 27 16 7
  | 0 => entry 594 c450_144_69 c423_128_62
  | 1 => entry 4509 c450_144_69 c423_128_62
  | 2 => entry 8776 c391_123_60 c364_107_53
  | _ => entry 10144 c450_144_69 c423_128_62
private def pr27_16_7i : List AQInterval := [⟨0, 394, 3, 3493284, 4198541, 0, 0, 0⟩, ⟨1, 398, 3, 4198542, 4809575, 0, 0, 0⟩, ⟨2, 335, 2, 4809576, 7287743, 17402921245, 15324483183, 0⟩, ⟨3, 331, 0, 7287744, 8400000, 1922721523620, 1921875508306, 0⟩]
private theorem pr27_16_7ok : Graded 27 16 7 :=
  ⟨4, pr27_16_7, pr27_16_7i, by decide +kernel⟩

private def pr28_16_7 : Nat → Ticket 28 16 7
  | 0 => entry 594 c450_144_69 c422_128_62
  | 1 => entry 4509 c450_144_69 c422_128_62
  | 2 => entry 6088 c412_123_60 c384_107_53
  | _ => entry 15216 c450_144_69 c422_128_62
private def pr28_16_7i : List AQInterval := [⟨0, 396, 3, 3624355, 4293248, 0, 0, 0⟩, ⟨1, 399, 3, 4293249, 4821135, 0, 0, 0⟩, ⟨2, 354, 2, 4821136, 6784145, 128210371889, 125337142401, 0⟩, ⟨3, 363, 1, 6784146, 8400000, 1176689566929, 1174132432071, 0⟩]
private theorem pr28_16_7ok : Graded 28 16 7 :=
  ⟨4, pr28_16_7, pr28_16_7i, by decide +kernel⟩

private def pr29_16_7 : Nat → Ticket 29 16 7
  | 0 => entry 594 c450_144_69 c421_128_62
  | 1 => entry 4509 c450_144_69 c421_128_62
  | 2 => entry 6088 c412_123_60 c383_107_53
  | _ => entry 10144 c450_144_69 c421_128_62
private def pr29_16_7i : List AQInterval := [⟨0, 398, 3, 3755426, 4382055, 0, 0, 0⟩, ⟨1, 400, 3, 4382056, 4828148, 0, 0, 0⟩, ⟨2, 353, 2, 4828149, 6682643, 123162060813, 120298002719, 0⟩, ⟨3, 405, 2, 6682644, 8400000, 35158325209, 31962397349, 0⟩]
private theorem pr29_16_7ok : Graded 29 16 7 :=
  ⟨4, pr29_16_7, pr29_16_7i, by decide +kernel⟩

private def pr30_16_7 : Nat → Ticket 30 16 7
  | 0 => entry 594 c450_144_69 c420_128_62
  | 1 => entry 4509 c450_144_69 c420_128_62
  | 2 => entry 6088 c412_123_60 c382_107_53
  | _ => entry 10144 c450_144_69 c420_128_62
private def pr30_16_7i : List AQInterval := [⟨0, 401, 3, 3886497, 4504872, 0, 0, 0⟩, ⟨1, 402, 3, 4504873, 4865753, 0, 0, 0⟩, ⟨2, 353, 2, 4865754, 6653021, 120577477390, 117679624884, 0⟩, ⟨3, 405, 2, 6653022, 8400000, 80919231429, 77404462569, 0⟩]
private theorem pr30_16_7ok : Graded 30 16 7 :=
  ⟨4, pr30_16_7, pr30_16_7i, by decide +kernel⟩

private def pr31_16_7 : Nat → Ticket 31 16 7
  | 0 => entry 594 c450_144_69 c419_128_62
  | 1 => entry 4509 c450_144_69 c419_128_62
  | 2 => entry 6088 c412_123_60 c381_107_53
  | _ => entry 6763 c450_144_69 c419_128_62
private def pr31_16_7i : List AQInterval := [⟨0, 403, 3, 4017568, 4578570, 0, 0, 0⟩, ⟨1, 403, 3, 4578571, 4852753, 0, 0, 0⟩, ⟨2, 352, 2, 4852754, 6500498, 131220548368, 127863379466, 0⟩, ⟨3, 403, 2, 6500499, 8400000, 155650536439, 151689808104, 0⟩]
private theorem pr31_16_7ok : Graded 31 16 7 :=
  ⟨4, pr31_16_7, pr31_16_7i, by decide +kernel⟩

private def pr32_16_7 : Nat → Ticket 32 16 7
  | 0 => entry 492 c380_112_54 c348_96_47
  | 1 => entry 6197 c398_112_54 c366_96_47
  | _ => entry 8931 c311_112_54 c279_96_47
private def pr32_16_7i : List AQInterval := [⟨0, 330, 2, 4148639, 5095775, 56964580219, 54939512512, 0⟩, ⟨1, 344, 2, 5095776, 6508039, 0, 0, 0⟩, ⟨2, 259, 1, 6508040, 8400000, 264403821168, 262578853491, 0⟩]
private theorem pr32_16_7ok : Graded 32 16 7 :=
  ⟨3, pr32_16_7, pr32_16_7i, by decide +kernel⟩

private def pr33_16_7 : Nat → Ticket 33 16 7
  | 0 => entry 492 c380_112_54 c347_96_47
  | 1 => entry 6197 c398_112_54 c365_96_47
  | 2 => entry 8701 c431_112_54 c398_96_47
  | _ => entry 11788 c311_112_54 c278_96_47
private def pr33_16_7i : List AQInterval := [⟨0, 331, 2, 4279710, 5202908, 37018516272, 35180513316, 0⟩, ⟨1, 345, 2, 5202909, 6539924, 0, 0, 0⟩, ⟨2, 387, 2, 6539925, 8247699, 0, 0, 0⟩, ⟨3, 228, 0, 8247700, 8400000, 375906754227, 375786190705, 0⟩]
private theorem pr33_16_7ok : Graded 33 16 7 :=
  ⟨4, pr33_16_7, pr33_16_7i, by decide +kernel⟩

private def pr34_16_7 : Nat → Ticket 34 16 7
  | 0 => entry 492 c380_112_54 c346_96_47
  | 1 => entry 6197 c398_112_54 c364_96_47
  | 2 => entry 8701 c431_112_54 c397_96_47
  | _ => entry 11788 c311_112_54 c277_96_47
private def pr34_16_7i : List AQInterval := [⟨0, 333, 2, 4410781, 5363428, 23257203178, 21265177283, 0⟩, ⟨1, 347, 2, 5363429, 6637225, 0, 0, 0⟩, ⟨2, 388, 2, 6637226, 8243501, 0, 0, 0⟩, ⟨3, 228, 0, 8243502, 8400000, 591845056399, 591649214727, 0⟩]
private theorem pr34_16_7ok : Graded 34 16 7 :=
  ⟨4, pr34_16_7, pr34_16_7i, by decide +kernel⟩

private def pr35_16_7 : Nat → Ticket 35 16 7
  | 0 => entry 492 c380_112_54 c345_96_47
  | 1 => entry 4994 c431_112_54 c396_96_47
  | 2 => entry 8701 c431_112_54 c396_96_47
  | _ => entry 11788 c311_112_54 c276_96_47
private def pr35_16_7i : List AQInterval := [⟨0, 334, 2, 4541852, 5456138, 5774353518, 3926349130, 0⟩, ⟨1, 374, 2, 5456139, 6662390, 0, 0, 0⟩, ⟨2, 388, 2, 6662391, 8190005, 0, 0, 0⟩, ⟨3, 227, 0, 8190006, 8400000, 710164266725, 709929220707, 0⟩]
private theorem pr35_16_7ok : Graded 35 16 7 :=
  ⟨4, pr35_16_7, pr35_16_7i, by decide +kernel⟩

private def pr36_16_7 : Nat → Ticket 36 16 7
  | 0 => entry 492 c380_112_54 c344_96_47
  | 1 => entry 4994 c431_112_54 c395_96_47
  | 2 => entry 8701 c431_112_54 c395_96_47
  | _ => entry 11788 c311_112_54 c275_96_47
private def pr36_16_7i : List AQInterval := [⟨0, 336, 2, 4672923, 5593105, 0, 0, 0⟩, ⟨1, 375, 2, 5593106, 6689915, 0, 0, 0⟩, ⟨2, 388, 2, 6689916, 8132560, 0, 0, 0⟩, ⟨3, 223, 0, 8132561, 8400000, 695652174898, 695433817437, 0⟩]
private theorem pr36_16_7ok : Graded 36 16 7 :=
  ⟨4, pr36_16_7, pr36_16_7i, by decide +kernel⟩

private def pr37_16_7 : Nat → Ticket 37 16 7
  | 0 => entry 510 c398_112_54 c361_96_47
  | 1 => entry 4994 c431_112_54 c394_96_47
  | 2 => entry 8701 c431_112_54 c394_96_47
  | _ => entry 8931 c311_112_54 c274_96_47
private def pr37_16_7i : List AQInterval := [⟨0, 350, 2, 4803994, 5659911, 10255847238, 8303437614, 0⟩, ⟨1, 376, 2, 5659912, 6713541, 0, 0, 0⟩, ⟨2, 387, 2, 6713542, 8028458, 0, 0, 0⟩, ⟨3, 272, 1, 8028459, 8400000, 32817595749, 32174797762, 0⟩]
private theorem pr37_16_7ok : Graded 37 16 7 :=
  ⟨4, pr37_16_7, pr37_16_7i, by decide +kernel⟩

private def pr38_16_7 : Nat → Ticket 38 16 7
  | 0 => entry 510 c398_112_54 c360_96_47
  | 1 => entry 4994 c431_112_54 c393_96_47
  | 2 => entry 8701 c431_112_54 c393_96_47
  | _ => entry 8931 c311_112_54 c273_96_47
private def pr38_16_7i : List AQInterval := [⟨0, 352, 2, 4935065, 5791758, 786955939, 0, 0⟩, ⟨1, 377, 2, 5791759, 6732295, 0, 0, 0⟩, ⟨2, 387, 2, 6732296, 7963010, 0, 0, 0⟩, ⟨3, 272, 1, 7963011, 8400000, 74863554298, 74206620267, 0⟩]
private theorem pr38_16_7ok : Graded 38 16 7 :=
  ⟨4, pr38_16_7, pr38_16_7i, by decide +kernel⟩

private def pr39_16_7 : Nat → Ticket 39 16 7
  | 0 => entry 514 c391_123_60 c352_107_53
  | 1 => entry 5851 c391_123_60 c352_107_53
  | _ => entry 6763 c450_144_69 c411_128_62
private def pr39_16_7i : List AQInterval := [⟨0, 347, 2, 5066136, 5703812, 149608283987, 141659823260, 0⟩, ⟨1, 345, 2, 5703813, 7035711, 0, 0, 0⟩, ⟨2, 409, 2, 7035712, 8400000, 81665609186, 78066995046, 0⟩]
private theorem pr39_16_7ok : Graded 39 16 7 :=
  ⟨3, pr39_16_7, pr39_16_7i, by decide +kernel⟩

private def pr40_16_7 : Nat → Ticket 40 16 7
  | 0 => entry 512 c389_123_60 c349_107_53
  | 1 => entry 5153 c437_123_60 c397_107_53
  | _ => entry 10057 c353_123_60 c313_107_53
private def pr40_16_7i : List AQInterval := [⟨0, 349, 2, 5197207, 6029677, 118376835642, 114791004714, 0⟩, ⟨1, 384, 2, 6029678, 7490834, 12292164823, 9992941443, 0⟩, ⟨2, 338, 2, 7490835, 8400000, 0, 0, 0⟩]
private theorem pr40_16_7ok : Graded 40 16 7 :=
  ⟨3, pr40_16_7, pr40_16_7i, by decide +kernel⟩

private def pr41_16_7 : Nat → Ticket 41 16 7
  | 0 => entry 512 c389_123_60 c348_107_53
  | 1 => entry 5153 c437_123_60 c396_107_53
  | _ => entry 10057 c353_123_60 c312_107_53
private def pr41_16_7i : List AQInterval := [⟨0, 350, 2, 5328278, 6202006, 81446525674, 78418744250, 0⟩, ⟨1, 386, 2, 6202007, 7639478, 0, 0, 0⟩, ⟨2, 340, 2, 7639479, 8400000, 0, 0, 0⟩]
private theorem pr41_16_7ok : Graded 41 16 7 :=
  ⟨3, pr41_16_7, pr41_16_7i, by decide +kernel⟩

private def pr42_16_7 : Nat → Ticket 42 16 7
  | 0 => entry 512 c389_123_60 c347_107_53
  | 1 => entry 5270 c450_123_60 c408_107_53
  | _ => entry 9820 c342_123_60 c300_107_53
private def pr42_16_7i : List AQInterval := [⟨0, 352, 2, 5459349, 6390527, 58160571385, 55498354487, 0⟩, ⟨1, 398, 2, 6390528, 7838068, 10467372171, 7873869480, 0⟩, ⟨2, 289, 1, 7838069, 8400000, 336916664245, 334637335993, 0⟩]
private theorem pr42_16_7ok : Graded 42 16 7 :=
  ⟨3, pr42_16_7, pr42_16_7i, by decide +kernel⟩

private def pr43_16_7 : Nat → Ticket 43 16 7
  | 0 => entry 512 c389_123_60 c346_107_53
  | 1 => entry 5270 c450_123_60 c407_107_53
  | _ => entry 10280 c363_123_60 c320_107_53
private def pr43_16_7i : List AQInterval := [⟨0, 353, 2, 5590420, 6520326, 29368185367, 27007033862, 0⟩, ⟨1, 399, 2, 6520327, 7894472, 0, 0, 0⟩, ⟨2, 350, 2, 7894473, 8400000, 0, 0, 0⟩]
private theorem pr43_16_7ok : Graded 43 16 7 :=
  ⟨3, pr43_16_7, pr43_16_7i, by decide +kernel⟩

private def pr44_16_7 : Nat → Ticket 44 16 7
  | 0 => entry 514 c391_123_60 c347_107_53
  | _ => entry 6763 c450_144_69 c406_128_62
private def pr44_16_7i : List AQInterval := [⟨0, 355, 2, 5721491, 6606012, 5836039949, 3499415779, 0⟩, ⟨1, 399, 2, 6606013, 8400000, 259732328832, 253126808824, 0⟩]
private theorem pr44_16_7ok : Graded 44 16 7 :=
  ⟨2, pr44_16_7, pr44_16_7i, by decide +kernel⟩

private def pr45_16_7 : Nat → Ticket 45 16 7
  | 0 => entry 523 c400_123_60 c355_107_53
  | 1 => entry 5270 c450_123_60 c405_107_53
  | _ => entry 8054 c380_123_60 c335_107_53
private def pr45_16_7i : List AQInterval := [⟨0, 364, 2, 5852562, 6781685, 16379507667, 14202893973, 0⟩, ⟨1, 402, 2, 6781686, 8040391, 0, 0, 0⟩, ⟨2, 365, 2, 8040392, 8400000, 0, 0, 0⟩]
private theorem pr45_16_7ok : Graded 45 16 7 :=
  ⟨3, pr45_16_7, pr45_16_7i, by decide +kernel⟩

private def pr46_16_7 : Nat → Ticket 46 16 7
  | 0 => entry 523 c400_123_60 c354_107_53
  | 1 => entry 5270 c450_123_60 c404_107_53
  | _ => entry 8202 c389_123_60 c343_107_53
private def pr46_16_7i : List AQInterval := [⟨0, 365, 2, 5983633, 6872073, 0, 0, 0⟩, ⟨1, 403, 2, 6872074, 8070879, 0, 0, 0⟩, ⟨2, 372, 2, 8070880, 8400000, 0, 0, 0⟩]
private theorem pr46_16_7ok : Graded 46 16 7 :=
  ⟨3, pr46_16_7, pr46_16_7i, by decide +kernel⟩

private def pr47_16_7 : Nat → Ticket 47 16 7
  | 0 => entry 535 c412_123_60 c365_107_53
  | _ => entry 4509 c450_144_69 c403_128_62
private def pr47_16_7i : List AQInterval := [⟨0, 376, 2, 6114704, 6997693, 19782295272, 17287075217, 0⟩, ⟨1, 406, 2, 6997694, 8400000, 168398373277, 163366570459, 0⟩]
private theorem pr47_16_7ok : Graded 47 16 7 :=
  ⟨2, pr47_16_7, pr47_16_7i, by decide +kernel⟩

private def pr48_16_7 : Nat → Ticket 48 16 7
  | 0 => entry 535 c412_123_60 c364_107_53
  | _ => entry 3006 c450_144_69 c402_128_62
private def pr48_16_7i : List AQInterval := [⟨0, 377, 2, 6245775, 7091294, 0, 0, 0⟩, ⟨1, 409, 2, 7091295, 8400000, 197068180969, 191561089478, 0⟩]
private theorem pr48_16_7ok : Graded 48 16 7 :=
  ⟨2, pr48_16_7, pr48_16_7i, by decide +kernel⟩

private def pr49_16_7 : Nat → Ticket 49 16 7
  | 0 => entry 533 c398_135_66 c349_119_59
  | _ => entry 6336 c387_135_66 c338_119_59
private def pr49_16_7i : List AQInterval := [⟨0, 368, 2, 6376846, 7355800, 58566045061, 55301874659, 0⟩, ⟨1, 361, 2, 7355801, 8400000, 0, 0, 0⟩]
private theorem pr49_16_7ok : Graded 49 16 7 :=
  ⟨2, pr49_16_7, pr49_16_7i, by decide +kernel⟩

private def pr50_16_7 : Nat → Ticket 50 16 7
  | 0 => entry 518 c395_123_60 c345_107_53
  | _ => entry 3515 c427_144_69 c377_128_62
private def pr50_16_7i : List AQInterval := [⟨0, 367, 2, 6507917, 7134640, 0, 0, 0⟩, ⟨1, 389, 2, 7134641, 8400000, 0, 0, 0⟩]
private theorem pr50_16_7ok : Graded 50 16 7 :=
  ⟨2, pr50_16_7, pr50_16_7i, by decide +kernel⟩

private def pr51_16_7 : Nat → Ticket 51 16 7
  | 0 => entry 518 c395_123_60 c344_107_53
  | _ => entry 3667 c427_144_69 c376_128_62
private def pr51_16_7i : List AQInterval := [⟨0, 369, 2, 6638988, 7198086, 0, 0, 0⟩, ⟨1, 389, 2, 7198087, 8400000, 0, 0, 0⟩]
private theorem pr51_16_7ok : Graded 51 16 7 :=
  ⟨2, pr51_16_7, pr51_16_7i, by decide +kernel⟩

private def pr52_16_7 : Nat → Ticket 52 16 7
  | 0 => entry 518 c395_123_60 c343_107_53
  | _ => entry 4139 c450_144_69 c398_128_62
private def pr52_16_7i : List AQInterval := [⟨0, 370, 2, 6770059, 7215346, 0, 0, 0⟩, ⟨1, 406, 2, 7215347, 8400000, 112527031763, 108489867076, 0⟩]
private theorem pr52_16_7ok : Graded 52 16 7 :=
  ⟨2, pr52_16_7, pr52_16_7i, by decide +kernel⟩

private def pr53_16_7 : Nat → Ticket 53 16 7
  | 0 => entry 544 c400_144_69 c347_128_62
  | _ => entry 3793 c400_144_69 c347_128_62
private def pr53_16_7i : List AQInterval := [⟨0, 376, 2, 6901130, 8026226, 49834724455, 46739790989, 0⟩, ⟨1, 383, 2, 8026227, 8400000, 0, 0, 0⟩]
private theorem pr53_16_7ok : Graded 53 16 7 :=
  ⟨2, pr53_16_7, pr53_16_7i, by decide +kernel⟩

private def pr54_16_7 : Nat → Ticket 54 16 7
  | 0 => entry 544 c400_144_69 c346_128_62
  | _ => entry 2874 c400_144_69 c346_128_62
private def pr54_16_7i : List AQInterval := [⟨0, 377, 2, 7032201, 8164824, 4697064850, 1879901767, 0⟩, ⟨1, 385, 2, 8164825, 8400000, 0, 0, 0⟩]
private theorem pr54_16_7ok : Graded 54 16 7 :=
  ⟨2, pr54_16_7, pr54_16_7i, by decide +kernel⟩

private def pr55_16_7 : Nat → Ticket 55 16 7
  | 0 => entry 557 c413_144_69 c358_128_62
  | _ => entry 3793 c400_144_69 c345_128_62
private def pr55_16_7i : List AQInterval := [⟨0, 388, 2, 7163272, 8340019, 23429599250, 20464315615, 0⟩, ⟨1, 387, 2, 8340020, 8400000, 0, 0, 0⟩]
private theorem pr55_16_7ok : Graded 55 16 7 :=
  ⟨2, pr55_16_7, pr55_16_7i, by decide +kernel⟩

private def pr56_16_7 : Nat → Ticket 56 16 7
  | _ => entry 571 c427_144_69 c371_128_62
private def pr56_16_7i : List AQInterval := [⟨0, 399, 2, 7294343, 8400000, 51176846943, 47450443487, 0⟩]
private theorem pr56_16_7ok : Graded 56 16 7 :=
  ⟨1, pr56_16_7, pr56_16_7i, by decide +kernel⟩

private def pr57_16_7 : Nat → Ticket 57 16 7
  | _ => entry 594 c450_144_69 c393_128_62
private def pr57_16_7i : List AQInterval := [⟨0, 418, 2, 7425414, 8400000, 198152712203, 191222031429, 0⟩]
private theorem pr57_16_7ok : Graded 57 16 7 :=
  ⟨1, pr57_16_7, pr57_16_7i, by decide +kernel⟩

private def pr58_16_7 : Nat → Ticket 58 16 7
  | _ => entry 594 c450_144_69 c392_128_62
private def pr58_16_7i : List AQInterval := [⟨0, 416, 2, 7556485, 8400000, 92727289056, 88257558933, 0⟩]
private theorem pr58_16_7ok : Graded 58 16 7 :=
  ⟨1, pr58_16_7, pr58_16_7i, by decide +kernel⟩

private def pr59_16_7 : Nat → Ticket 59 16 7
  | _ => entry 594 c450_144_69 c391_128_62
private def pr59_16_7i : List AQInterval := [⟨0, 416, 2, 7687556, 8400000, 41312379085, 37773564398, 0⟩]
private theorem pr59_16_7ok : Graded 59 16 7 :=
  ⟨1, pr59_16_7, pr59_16_7i, by decide +kernel⟩

private def pr60_16_7 : Nat → Ticket 60 16 7
  | _ => entry 541 c406_135_66 c346_119_59
private def pr60_16_7i : List AQInterval := [⟨0, 390, 2, 7818627, 8400000, 0, 0, 0⟩]
private theorem pr60_16_7ok : Graded 60 16 7 :=
  ⟨1, pr60_16_7, pr60_16_7i, by decide +kernel⟩

theorem group_16_7 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 16 7) : Graded d 16 7 := by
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
  | 9 => exact pr9_16_7ok
  | 10 => exact pr10_16_7ok
  | 11 => exact pr11_16_7ok
  | 12 => exact pr12_16_7ok
  | 13 => exact pr13_16_7ok
  | 14 => exact pr14_16_7ok
  | 15 => exact pr15_16_7ok
  | 16 => exact pr16_16_7ok
  | 17 => exact pr17_16_7ok
  | 18 => exact pr18_16_7ok
  | 19 => exact pr19_16_7ok
  | 20 => exact pr20_16_7ok
  | 21 => exact pr21_16_7ok
  | 22 => exact pr22_16_7ok
  | 23 => exact pr23_16_7ok
  | 24 => exact pr24_16_7ok
  | 25 => exact pr25_16_7ok
  | 26 => exact pr26_16_7ok
  | 27 => exact pr27_16_7ok
  | 28 => exact pr28_16_7ok
  | 29 => exact pr29_16_7ok
  | 30 => exact pr30_16_7ok
  | 31 => exact pr31_16_7ok
  | 32 => exact pr32_16_7ok
  | 33 => exact pr33_16_7ok
  | 34 => exact pr34_16_7ok
  | 35 => exact pr35_16_7ok
  | 36 => exact pr36_16_7ok
  | 37 => exact pr37_16_7ok
  | 38 => exact pr38_16_7ok
  | 39 => exact pr39_16_7ok
  | 40 => exact pr40_16_7ok
  | 41 => exact pr41_16_7ok
  | 42 => exact pr42_16_7ok
  | 43 => exact pr43_16_7ok
  | 44 => exact pr44_16_7ok
  | 45 => exact pr45_16_7ok
  | 46 => exact pr46_16_7ok
  | 47 => exact pr47_16_7ok
  | 48 => exact pr48_16_7ok
  | 49 => exact pr49_16_7ok
  | 50 => exact pr50_16_7ok
  | 51 => exact pr51_16_7ok
  | 52 => exact pr52_16_7ok
  | 53 => exact pr53_16_7ok
  | 54 => exact pr54_16_7ok
  | 55 => exact pr55_16_7ok
  | 56 => exact pr56_16_7ok
  | 57 => exact pr57_16_7ok
  | 58 => exact pr58_16_7ok
  | 59 => exact pr59_16_7ok
  | 60 => exact pr60_16_7ok
  | _ + 61 => omega

end
end Koala7049
