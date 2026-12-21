import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R30
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr10_15_5 : Nat → Ticket 10 15 5
  | 0 => entry 578 c450_128_63 c440_113_58
  | 1 => entry 5311 c450_128_63 c440_113_58
  | 2 => entry 9253 c450_128_63 c440_113_58
  | _ => entry 13504 c356_128_63 c346_113_58
private def pr10_15_5i : List AQInterval := [⟨0, 358, 3, 1268503, 2145921, 248013317300, 245266163540, 0⟩, ⟨1, 363, 3, 2145922, 3299590, 0, 0, 0⟩, ⟨2, 361, 2, 3299591, 6283880, 552865899985, 550960062064, 0⟩, ⟨3, 262, 0, 6283881, 8400000, 0, 0, 0⟩]
private theorem pr10_15_5ok : Graded 10 15 5 :=
  ⟨4, pr10_15_5, pr10_15_5i, by decide +kernel⟩

private def pr11_15_5 : Nat → Ticket 11 15 5
  | 0 => entry 573 c450_123_60 c439_108_55
  | 1 => entry 5270 c450_123_60 c439_108_55
  | 2 => entry 9181 c450_123_60 c439_108_55
  | 3 => entry 17109 c342_123_60 c331_108_55
  | _ => entry 9381 c450_123_60 c439_108_55
private def pr11_15_5i : List AQInterval := [⟨0, 360, 3, 1399574, 2378380, 65087272448, 62646127698, 0⟩, ⟨1, 367, 3, 2378381, 3449782, 0, 0, 0⟩, ⟨4, 364, 2, 3449783, 6494108, 448286335537, 446524360761, 0⟩, ⟨3, 251, 0, 6494109, 8400000, 0, 0, 0⟩]
private theorem pr11_15_5ok : Graded 11 15 5 :=
  ⟨5, pr11_15_5, pr11_15_5i, by decide +kernel⟩

private def pr12_15_5 : Nat → Ticket 12 15 5
  | 0 => entry 558 c435_123_60 c423_108_55
  | 1 => entry 6468 c432_136_64 c420_121_59
  | 2 => entry 9526 c435_123_60 c423_108_55
  | _ => entry 14553 c432_136_64 c420_121_59
private def pr12_15_5i : List AQInterval := [⟨0, 351, 3, 1530645, 2456156, 56881177856, 54527044206, 0⟩, ⟨1, 355, 3, 2456157, 3684918, 175706112290, 172939590770, 0⟩, ⟨3, 353, 2, 3684919, 6963428, 717913280286, 715815737496, 0⟩, ⟨3, 317, 0, 6963429, 8400000, 0, 0, 0⟩]
private theorem pr12_15_5ok : Graded 12 15 5 :=
  ⟨4, pr12_15_5, pr12_15_5i, by decide +kernel⟩

private def pr13_15_5 : Nat → Ticket 13 15 5
  | 0 => entry 558 c435_123_60 c422_108_55
  | 1 => entry 6468 c432_136_64 c419_121_59
  | 2 => entry 9526 c435_123_60 c422_108_55
  | _ => entry 14553 c432_136_64 c419_121_59
private def pr13_15_5i : List AQInterval := [⟨0, 353, 3, 1661716, 2571616, 27534389568, 25199591718, 0⟩, ⟨1, 356, 3, 2571617, 3750149, 135779640660, 133049361780, 0⟩, ⟨3, 352, 2, 3750150, 6895365, 713340189680, 711251707550, 0⟩, ⟨3, 317, 0, 6895366, 8400000, 0, 0, 0⟩]
private theorem pr13_15_5ok : Graded 13 15 5 :=
  ⟨4, pr13_15_5, pr13_15_5i, by decide +kernel⟩

private def pr14_15_5 : Nat → Ticket 14 15 5
  | 0 => entry 573 c450_123_60 c436_108_55
  | 1 => entry 5270 c450_123_60 c436_108_55
  | 2 => entry 9820 c342_123_60 c328_108_55
  | _ => entry 12962 c342_123_60 c328_108_55
private def pr14_15_5i : List AQInterval := [⟨0, 367, 3, 1792787, 2774981, 9129060736, 6697583886, 0⟩, ⟨1, 374, 3, 2774982, 3729095, 0, 0, 0⟩, ⟨3, 287, 2, 3729096, 6446167, 279481708085, 278234593729, 0⟩, ⟨3, 251, 0, 6446168, 8400000, 0, 0, 0⟩]
private theorem pr14_15_5ok : Graded 14 15 5 :=
  ⟨4, pr14_15_5, pr14_15_5i, by decide +kernel⟩

private def pr15_15_5 : Nat → Ticket 15 15 5
  | 0 => entry 582 c450_132_66 c435_117_61
  | 1 => entry 5352 c450_132_66 c435_117_61
  | 2 => entry 9279 c447_132_66 c432_117_61
  | _ => entry 10544 c367_132_66 c352_117_61
private def pr15_15_5i : List AQInterval := [⟨0, 369, 3, 1923858, 2772653, 229321208465, 226413551585, 0⟩, ⟨1, 373, 3, 2772654, 3830852, 0, 0, 0⟩, ⟨2, 388, 3, 3830853, 5270560, 0, 0, 0⟩, ⟨3, 270, 0, 5270561, 8400000, 0, 0, 0⟩]
private theorem pr15_15_5ok : Graded 15 15 5 :=
  ⟨4, pr15_15_5, pr15_15_5i, by decide +kernel⟩

private def pr16_15_5 : Nat → Ticket 16 15 5
  | 0 => entry 582 c450_132_66 c434_117_61
  | 1 => entry 5352 c450_132_66 c434_117_61
  | 2 => entry 9324 c450_132_66 c434_117_61
  | _ => entry 10544 c367_132_66 c351_117_61
private def pr16_15_5i : List AQInterval := [⟨0, 371, 3, 2054929, 2905993, 194261571866, 191376542666, 0⟩, ⟨1, 375, 3, 2905994, 3925483, 0, 0, 0⟩, ⟨2, 392, 3, 3925484, 5335993, 0, 0, 0⟩, ⟨3, 271, 0, 5335994, 8400000, 1526444850000, 1525925858751, 0⟩]
private theorem pr16_15_5ok : Graded 16 15 5 :=
  ⟨4, pr16_15_5, pr16_15_5i, by decide +kernel⟩

private def pr17_15_5 : Nat → Ticket 17 15 5
  | 0 => entry 586 c450_136_64 c433_121_59
  | 1 => entry 4084 c450_136_64 c433_121_59
  | 2 => entry 7114 c450_136_64 c433_121_59
  | 3 => entry 12394 c450_136_64 c433_121_59
  | _ => entry 582 c450_132_66 c433_117_61
private def pr17_15_5i : List AQInterval := [⟨4, 368, 3, 2186000, 2759955, 150744352468, 147938520148, 0⟩, ⟨1, 374, 3, 2759956, 3620585, 131243927050, 128344515850, 0⟩, ⟨2, 388, 3, 3620586, 4981889, 0, 0, 0⟩, ⟨3, 353, 1, 4981890, 8400000, 1351695275910, 1350257651190, 0⟩]
private theorem pr17_15_5ok : Graded 17 15 5 :=
  ⟨5, pr17_15_5, pr17_15_5i, by decide +kernel⟩

private def pr18_15_5 : Nat → Ticket 18 15 5
  | 0 => entry 586 c450_136_64 c432_121_59
  | 1 => entry 4084 c450_136_64 c432_121_59
  | 2 => entry 7114 c450_136_64 c432_121_59
  | _ => entry 9390 c450_136_64 c432_121_59
private def pr18_15_5i : List AQInterval := [⟨0, 375, 3, 2317071, 2998207, 302781993101, 299677282846, 0⟩, ⟨1, 378, 3, 2998208, 3885392, 55961705495, 53110617815, 0⟩, ⟨2, 393, 3, 3885393, 5207582, 0, 0, 0⟩, ⟨3, 356, 1, 5207583, 8400000, 1322849021195, 1321417436915, 0⟩]
private theorem pr18_15_5ok : Graded 18 15 5 :=
  ⟨4, pr18_15_5, pr18_15_5i, by decide +kernel⟩

private def pr19_15_5 : Nat → Ticket 19 15 5
  | 0 => entry 586 c450_136_64 c431_121_59
  | 1 => entry 4084 c450_136_64 c431_121_59
  | 2 => entry 7114 c450_136_64 c431_121_59
  | _ => entry 9390 c450_136_64 c431_121_59
private def pr19_15_5i : List AQInterval := [⟨0, 378, 3, 2448142, 3222643, 267249993100, 264157363725, 0⟩, ⟨1, 382, 3, 3222644, 4125329, 0, 0, 0⟩, ⟨2, 398, 3, 4125330, 5413216, 0, 0, 0⟩, ⟨3, 358, 1, 5413217, 8400000, 1311780516485, 1310348932205, 0⟩]
private theorem pr19_15_5ok : Graded 19 15 5 :=
  ⟨4, pr19_15_5, pr19_15_5i, by decide +kernel⟩

private def pr20_15_5 : Nat → Ticket 20 15 5
  | 0 => entry 586 c450_136_64 c430_121_59
  | 1 => entry 5390 c450_136_64 c430_121_59
  | 2 => entry 7114 c450_136_64 c430_121_59
  | _ => entry 9390 c450_136_64 c430_121_59
private def pr20_15_5i : List AQInterval := [⟨0, 380, 3, 2579213, 3369461, 229313957164, 183697682657, 0⟩, ⟨1, 383, 3, 3369462, 4366667, 0, 0, 0⟩, ⟨2, 402, 3, 4366668, 5559103, 0, 0, 0⟩, ⟨3, 358, 1, 5559104, 8400000, 1287317021195, 1285897517795, 0⟩]
private theorem pr20_15_5ok : Graded 20 15 5 :=
  ⟨4, pr20_15_5, pr20_15_5i, by decide +kernel⟩

private def pr21_15_5 : Nat → Ticket 21 15 5
  | 0 => entry 586 c450_136_64 c429_121_59
  | 1 => entry 5390 c450_136_64 c429_121_59
  | 2 => entry 7114 c450_136_64 c429_121_59
  | _ => entry 9390 c450_136_64 c429_121_59
private def pr21_15_5i : List AQInterval := [⟨0, 382, 3, 2710284, 3504988, 148866463591, 145870406150, 0⟩, ⟨1, 385, 3, 3504989, 4456900, 0, 0, 0⟩, ⟨2, 404, 3, 4456901, 5612508, 0, 0, 0⟩, ⟨3, 394, 2, 5612509, 8400000, 507630400084, 505460372014, 0⟩]
private theorem pr21_15_5ok : Graded 21 15 5 :=
  ⟨4, pr21_15_5, pr21_15_5i, by decide +kernel⟩

private def pr22_15_5 : Nat → Ticket 22 15 5
  | 0 => entry 586 c450_136_64 c428_121_59
  | 1 => entry 5390 c450_136_64 c428_121_59
  | 2 => entry 7114 c450_136_64 c428_121_59
  | _ => entry 9390 c450_136_64 c428_121_59
private def pr22_15_5i : List AQInterval := [⟨0, 384, 3, 2841355, 3633718, 111043227735, 108071331255, 0⟩, ⟨1, 387, 3, 3633719, 4543264, 0, 0, 0⟩, ⟨2, 405, 3, 4543265, 5621887, 0, 0, 0⟩, ⟨3, 394, 2, 5621888, 8400000, 507630400084, 505460372014, 0⟩]
private theorem pr22_15_5ok : Graded 22 15 5 :=
  ⟨4, pr22_15_5, pr22_15_5i, by decide +kernel⟩

private def pr23_15_5 : Nat → Ticket 23 15 5
  | 0 => entry 586 c450_136_64 c427_121_59
  | 1 => entry 5390 c450_136_64 c427_121_59
  | _ => entry 7114 c450_136_64 c427_121_59
private def pr23_15_5i : List AQInterval := [⟨0, 386, 3, 2972426, 3756905, 115639799460, 70300457172, 0⟩, ⟨1, 389, 3, 3756906, 4625774, 0, 0, 0⟩, ⟨2, 406, 3, 4625775, 5628420, 0, 0, 0⟩, ⟨2, 394, 2, 5628421, 8400000, 436087037681, 433971373571, 0⟩]
private theorem pr23_15_5ok : Graded 23 15 5 :=
  ⟨3, pr23_15_5, pr23_15_5i, by decide +kernel⟩

private def pr24_15_5 : Nat → Ticket 24 15 5
  | 0 => entry 586 c450_136_64 c426_121_59
  | 1 => entry 5541 c375_112_54 c351_97_49
  | 2 => entry 9702 c432_136_64 c408_121_59
  | _ => entry 7041 c375_112_54 c351_97_49
private def pr24_15_5i : List AQInterval := [⟨0, 389, 3, 3103497, 3934955, 80107799460, 77123830090, 0⟩, ⟨3, 315, 2, 3934956, 5341645, 196026195041, 194836983416, 0⟩, ⟨2, 374, 2, 5341646, 8400000, 384481208501, 382519575611, 0⟩]
private theorem pr24_15_5ok : Graded 24 15 5 :=
  ⟨4, pr24_15_5, pr24_15_5i, by decide +kernel⟩

private def pr25_15_5 : Nat → Ticket 25 15 5
  | 0 => entry 586 c450_136_64 c425_121_59
  | 1 => entry 5541 c375_112_54 c350_97_49
  | 2 => entry 9702 c432_136_64 c407_121_59
  | _ => entry 7041 c375_112_54 c350_97_49
private def pr25_15_5i : List AQInterval := [⟨0, 391, 3, 3234568, 4050120, 42263413590, 39303601186, 0⟩, ⟨3, 317, 2, 4050121, 5528327, 178753695041, 177570356066, 0⟩, ⟨2, 378, 2, 5528328, 8400000, 474730533505, 472678294814, 0⟩]
private theorem pr25_15_5ok : Graded 25 15 5 :=
  ⟨4, pr25_15_5, pr25_15_5i, by decide +kernel⟩

private def pr26_15_5 : Nat → Ticket 26 15 5
  | 0 => entry 586 c450_136_64 c424_121_59
  | 1 => entry 5541 c375_112_54 c349_97_49
  | 2 => entry 9702 c432_136_64 c406_121_59
  | _ => entry 5741 c375_112_54 c349_97_49
private def pr26_15_5i : List AQInterval := [⟨0, 393, 3, 3365639, 4158487, 0, 0, 0⟩, ⟨3, 318, 2, 4158488, 5657485, 116575077383, 115438719608, 0⟩, ⟨2, 380, 2, 5657486, 8400000, 448081533505, 446038355474, 0⟩]
private theorem pr26_15_5ok : Graded 26 15 5 :=
  ⟨4, pr26_15_5, pr26_15_5i, by decide +kernel⟩

private def pr27_15_5 : Nat → Ticket 27 15 5
  | 0 => entry 586 c450_136_64 c423_121_59
  | 1 => entry 5541 c345_112_54 c318_97_49
  | _ => entry 9390 c450_136_64 c423_121_59
private def pr27_15_5i : List AQInterval := [⟨0, 395, 3, 3496710, 4258417, 0, 0, 0⟩, ⟨1, 296, 2, 4258418, 5545929, 51148883292, 50159341767, 0⟩, ⟨2, 385, 2, 5545930, 8400000, 325484410716, 323504656505, 0⟩]
private theorem pr27_15_5ok : Graded 27 15 5 :=
  ⟨3, pr27_15_5, pr27_15_5i, by decide +kernel⟩

private def pr28_15_5 : Nat → Ticket 28 15 5
  | 0 => entry 586 c450_136_64 c422_121_59
  | 1 => entry 5541 c345_112_54 c317_97_49
  | _ => entry 9390 c450_136_64 c422_121_59
private def pr28_15_5i : List AQInterval := [⟨0, 397, 3, 3627781, 4352558, 0, 0, 0⟩, ⟨1, 297, 2, 4352559, 5623972, 31761389742, 30783593517, 0⟩, ⟨2, 387, 2, 5623973, 8400000, 369563322773, 367538265263, 0⟩]
private theorem pr28_15_5ok : Graded 28 15 5 :=
  ⟨3, pr28_15_5, pr28_15_5i, by decide +kernel⟩

private def pr29_15_5 : Nat → Ticket 29 15 5
  | 0 => entry 594 c450_144_69 c421_129_64
  | 1 => entry 5541 c345_112_54 c316_97_49
  | _ => entry 9390 c450_136_64 c421_121_59
private def pr29_15_5i : List AQInterval := [⟨0, 400, 3, 3758852, 4510330, 86499384920, 83182024810, 0⟩, ⟨1, 299, 2, 4510331, 5821139, 14488889742, 13516966167, 0⟩, ⟨2, 392, 2, 5821140, 8400000, 462736037680, 460611312910, 0⟩]
private theorem pr29_15_5ok : Graded 29 15 5 :=
  ⟨3, pr29_15_5, pr29_15_5i, by decide +kernel⟩

private def pr30_15_5 : Nat → Ticket 30 15 5
  | 0 => entry 594 c450_144_69 c420_129_64
  | 1 => entry 5541 c345_112_54 c315_97_49
  | _ => entry 9390 c450_136_64 c420_121_59
private def pr30_15_5i : List AQInterval := [⟨0, 402, 3, 3889923, 4627115, 43000900580, 39710842300, 0⟩, ⟨1, 300, 2, 4627116, 5869435, 16603883291, 15626087066, 0⟩, ⟨2, 392, 2, 5869436, 8400000, 462736037680, 460611312910, 0⟩]
private theorem pr30_15_5ok : Graded 30 15 5 :=
  ⟨3, pr30_15_5, pr30_15_5i, by decide +kernel⟩

private def pr31_15_5 : Nat → Ticket 31 15 5
  | 0 => entry 594 c450_144_69 c419_129_64
  | 1 => entry 5541 c345_112_54 c314_97_49
  | _ => entry 8294 c395_123_60 c364_108_55
private def pr31_15_5i : List AQInterval := [⟨0, 404, 3, 4020994, 4733553, 0, 0, 0⟩, ⟨1, 301, 2, 4733554, 5915840, 0, 0, 0⟩, ⟨2, 352, 2, 5915841, 8400000, 0, 0, 0⟩]
private theorem pr31_15_5ok : Graded 31 15 5 :=
  ⟨3, pr31_15_5, pr31_15_5i, by decide +kernel⟩

private def pr32_15_5 : Nat → Ticket 32 15 5
  | 0 => entry 594 c450_144_69 c418_129_64
  | 1 => entry 4198 c345_112_54 c313_97_49
  | _ => entry 8294 c395_123_60 c363_108_55
private def pr32_15_5i : List AQInterval := [⟨0, 406, 3, 4152065, 4833509, 0, 0, 0⟩, ⟨1, 305, 2, 4833510, 5931515, 5789163991, 4799623264, 0⟩, ⟨2, 352, 2, 5931516, 8400000, 0, 0, 0⟩]
private theorem pr32_15_5ok : Graded 32 15 5 :=
  ⟨3, pr32_15_5, pr32_15_5i, by decide +kernel⟩

private def pr33_15_5 : Nat → Ticket 33 15 5
  | 0 => entry 594 c450_144_69 c417_129_64
  | 1 => entry 4509 c450_144_69 c417_129_64
  | 2 => entry 5851 c391_123_60 c358_108_55
  | 3 => entry 10144 c450_144_69 c417_129_64
  | _ => entry 6351 c391_123_60 c358_108_55
private def pr33_15_5i : List AQInterval := [⟨0, 408, 3, 4283136, 4924334, 0, 0, 0⟩, ⟨1, 410, 3, 4924335, 5415125, 0, 0, 0⟩, ⟨4, 345, 2, 5415126, 7319366, 92012555831, 90627629156, 0⟩, ⟨3, 412, 2, 7319367, 8400000, 0, 0, 0⟩]
private theorem pr33_15_5ok : Graded 33 15 5 :=
  ⟨5, pr33_15_5, pr33_15_5i, by decide +kernel⟩

private def pr34_15_5 : Nat → Ticket 34 15 5
  | 0 => entry 594 c450_144_69 c416_129_64
  | 1 => entry 4509 c450_144_69 c416_129_64
  | 2 => entry 5851 c391_123_60 c357_108_55
  | 3 => entry 10144 c450_144_69 c416_129_64
  | _ => entry 6351 c391_123_60 c357_108_55
private def pr34_15_5i : List AQInterval := [⟨0, 410, 3, 4414207, 5008927, 0, 0, 0⟩, ⟨1, 412, 3, 5008928, 5457556, 0, 0, 0⟩, ⟨4, 345, 2, 5457557, 7305151, 92012555831, 90627629156, 0⟩, ⟨3, 413, 2, 7305152, 8400000, 372411130584, 370071746474, 0⟩]
private theorem pr34_15_5ok : Graded 34 15 5 :=
  ⟨5, pr34_15_5, pr34_15_5i, by decide +kernel⟩

private def pr35_15_5 : Nat → Ticket 35 15 5
  | 0 => entry 457 c345_112_54 c310_97_49
  | 1 => entry 4761 c395_123_60 c360_108_55
  | 2 => entry 8294 c395_123_60 c360_108_55
  | _ => entry 1957 c345_112_54 c310_97_49
private def pr35_15_5i : List AQInterval := [⟨3, 308, 2, 4545278, 5182055, 97514294101, 96437725496, 0⟩, ⟨2, 340, 2, 5182056, 6171913, 213620316838, 212162888903, 0⟩, ⟨2, 354, 2, 6171914, 8400000, 0, 0, 0⟩]
private theorem pr35_15_5ok : Graded 35 15 5 :=
  ⟨4, pr35_15_5, pr35_15_5i, by decide +kernel⟩

private def pr36_15_5 : Nat → Ticket 36 15 5
  | 0 => entry 468 c356_112_54 c320_97_49
  | 1 => entry 5851 c391_123_60 c355_108_55
  | 2 => entry 6468 c432_136_64 c396_121_59
  | _ => entry 1968 c356_112_54 c320_97_49
private def pr36_15_5i : List AQInterval := [⟨3, 319, 2, 4676349, 5450978, 98339085291, 97215247047, 0⟩, ⟨1, 345, 2, 5450979, 7042033, 119535740319, 118129061668, 0⟩, ⟨2, 395, 2, 7042034, 8400000, 0, 0, 0⟩]
private theorem pr36_15_5ok : Graded 36 15 5 :=
  ⟨4, pr36_15_5, pr36_15_5i, by decide +kernel⟩

private def pr37_15_5 : Nat → Ticket 37 15 5
  | 0 => entry 457 c345_112_54 c308_97_49
  | 1 => entry 4761 c395_123_60 c358_108_55
  | _ => entry 5390 c450_136_64 c413_121_59
private def pr37_15_5i : List AQInterval := [⟨0, 313, 2, 4807420, 5531625, 44035350384, 42981983940, 0⟩, ⟨1, 348, 2, 5531626, 6854043, 100850882367, 99444202917, 0⟩, ⟨2, 408, 2, 6854044, 8400000, 321085050084, 318978447433, 0⟩]
private theorem pr37_15_5ok : Graded 37 15 5 :=
  ⟨3, pr37_15_5, pr37_15_5i, by decide +kernel⟩

private def pr38_15_5 : Nat → Ticket 38 15 5
  | 0 => entry 468 c356_112_54 c318_97_49
  | 1 => entry 5851 c391_123_60 c353_108_55
  | 2 => entry 9702 c432_136_64 c394_121_59
  | _ => entry 968 c356_112_54 c318_97_49
private def pr38_15_5i : List AQInterval := [⟨3, 322, 2, 4938491, 5779334, 40529104278, 39440091248, 0⟩, ⟨1, 349, 2, 5779335, 7472123, 49360055831, 47989631006, 0⟩, ⟨2, 400, 2, 7472124, 8400000, 0, 0, 0⟩]
private theorem pr38_15_5ok : Graded 38 15 5 :=
  ⟨4, pr38_15_5, pr38_15_5i, by decide +kernel⟩

private def pr39_15_5 : Nat → Ticket 39 15 5
  | 0 => entry 468 c356_112_54 c317_97_49
  | 1 => entry 5851 c391_123_60 c352_108_55
  | 2 => entry 9702 c432_136_64 c393_121_59
  | _ => entry 968 c356_112_54 c317_97_49
private def pr39_15_5i : List AQInterval := [⟨3, 323, 2, 5069562, 5897643, 21136910635, 20059570195, 0⟩, ⟨1, 350, 2, 5897644, 7616005, 24962363598, 23606440623, 0⟩, ⟨2, 402, 2, 7616006, 8400000, 0, 0, 0⟩]
private theorem pr39_15_5ok : Graded 39 15 5 :=
  ⟨4, pr39_15_5, pr39_15_5i, by decide +kernel⟩

private def pr40_15_5 : Nat → Ticket 40 15 5
  | 0 => entry 457 c345_112_54 c305_97_49
  | 1 => entry 4761 c395_123_60 c355_108_55
  | _ => entry 5390 c450_136_64 c410_121_59
private def pr40_15_5i : List AQInterval := [⟨0, 317, 2, 5200633, 5895294, 0, 0, 0⟩, ⟨1, 352, 2, 5895295, 7248984, 30776247923, 29405823098, 0⟩, ⟨2, 413, 2, 7248985, 8400000, 272395390714, 270297855914, 0⟩]
private theorem pr40_15_5ok : Graded 40 15 5 :=
  ⟨3, pr40_15_5, pr40_15_5i, by decide +kernel⟩

private def pr41_15_5 : Nat → Ticket 41 15 5
  | 0 => entry 457 c345_112_54 c304_97_49
  | 1 => entry 4761 c395_123_60 c354_108_55
  | _ => entry 5390 c450_136_64 c409_121_59
private def pr41_15_5i : List AQInterval := [⟨0, 318, 2, 5331704, 5945366, 0, 0, 0⟩, ⟨1, 352, 2, 5945367, 7221700, 30776247923, 29405823097, 0⟩, ⟨2, 412, 2, 7221701, 8400000, 267765900084, 265677425944, 0⟩]
private theorem pr41_15_5ok : Graded 41 15 5 :=
  ⟨3, pr41_15_5, pr41_15_5i, by decide +kernel⟩

private def pr42_15_5 : Nat → Ticket 42 15 5
  | 0 => entry 457 c345_112_54 c303_97_49
  | 1 => entry 4761 c395_123_60 c353_108_55
  | _ => entry 5390 c450_136_64 c408_121_59
private def pr42_15_5i : List AQInterval := [⟨0, 320, 2, 5462775, 6032913, 0, 0, 0⟩, ⟨1, 353, 2, 6032914, 7281093, 33817140141, 32439464391, 0⟩, ⟨2, 413, 2, 7281094, 8400000, 272336640714, 270239125889, 0⟩]
private theorem pr42_15_5ok : Graded 42 15 5 :=
  ⟨3, pr42_15_5, pr42_15_5i, by decide +kernel⟩

private def pr43_15_5 : Nat → Ticket 43 15 5
  | 0 => entry 457 c345_112_54 c302_97_49
  | 1 => entry 4761 c395_123_60 c352_108_55
  | _ => entry 5390 c450_136_64 c407_121_59
private def pr43_15_5i : List AQInterval := [⟨0, 322, 2, 5593846, 6064455, 0, 0, 0⟩, ⟨1, 353, 2, 6064456, 7240199, 33817140141, 32439464391, 0⟩, ⟨2, 412, 2, 7240200, 8400000, 267707150084, 265618695919, 0⟩]
private theorem pr43_15_5ok : Graded 43 15 5 :=
  ⟨3, pr43_15_5, pr43_15_5i, by decide +kernel⟩

private def pr44_15_5 : Nat → Ticket 44 15 5
  | 0 => entry 498 c375_123_60 c331_108_55
  | 1 => entry 6270 c415_136_64 c371_121_59
  | _ => entry 1998 c375_123_60 c331_108_55
private def pr44_15_5i : List AQInterval := [⟨2, 344, 2, 5724917, 6537756, 115843900422, 114446549297, 0⟩, ⟨1, 374, 2, 6537757, 8400000, 137543341617, 135772027331, 0⟩]
private theorem pr44_15_5ok : Graded 44 15 5 :=
  ⟨3, pr44_15_5, pr44_15_5i, by decide +kernel⟩

private def pr45_15_5 : Nat → Ticket 45 15 5
  | 0 => entry 498 c375_123_60 c330_108_55
  | 1 => entry 6468 c432_136_64 c387_121_59
  | _ => entry 1998 c375_123_60 c330_108_55
private def pr45_15_5i : List AQInterval := [⟨2, 346, 2, 5855988, 6743677, 94517650422, 93127550222, 0⟩, ⟨1, 389, 2, 6743678, 8400000, 237949280287, 236014925257, 0⟩]
private theorem pr45_15_5ok : Graded 45 15 5 :=
  ⟨3, pr45_15_5, pr45_15_5i, by decide +kernel⟩

private def pr46_15_5 : Nat → Ticket 46 15 5
  | 0 => entry 498 c375_123_60 c329_108_55
  | 1 => entry 4312 c432_136_64 c386_121_59
  | 2 => entry 998 c375_123_60 c329_108_55
  | _ => entry 4512 c432_136_64 c386_121_59
private def pr46_15_5i : List AQInterval := [⟨2, 347, 2, 5987059, 6889095, 43710673117, 42355980602, 0⟩, ⟨3, 392, 2, 6889096, 8400000, 180228589681, 178321365495, 0⟩]
private theorem pr46_15_5ok : Graded 46 15 5 :=
  ⟨4, pr46_15_5, pr46_15_5i, by decide +kernel⟩

private def pr47_15_5 : Nat → Ticket 47 15 5
  | 0 => entry 498 c375_123_60 c328_108_55
  | 1 => entry 4312 c432_136_64 c385_121_59
  | _ => entry 998 c375_123_60 c328_108_55
private def pr47_15_5i : List AQInterval := [⟨2, 349, 2, 6118130, 7065705, 22384423117, 21036981527, 0⟩, ⟨1, 396, 2, 7065706, 8400000, 233575883505, 231605637395, 0⟩]
private theorem pr47_15_5ok : Graded 47 15 5 :=
  ⟨3, pr47_15_5, pr47_15_5i, by decide +kernel⟩

private def pr48_15_5 : Nat → Ticket 48 15 5
  | 0 => entry 518 c395_123_60 c347_108_55
  | 1 => entry 2851 c427_144_69 c379_129_64
  | 2 => entry 1018 c395_123_60 c347_108_55
  | _ => entry 2901 c427_144_69 c379_129_64
private def pr48_15_5i : List AQInterval := [⟨2, 364, 2, 6249201, 7080140, 66670055113, 65213271172, 0⟩, ⟨3, 391, 2, 7080141, 8400000, 172847056549, 170796019553, 0⟩]
private theorem pr48_15_5ok : Graded 48 15 5 :=
  ⟨4, pr48_15_5, pr48_15_5i, by decide +kernel⟩

private def pr49_15_5 : Nat → Ticket 49 15 5
  | 0 => entry 514 c378_136_64 c329_121_59
  | _ => entry 4724 c378_136_64 c329_121_59
private def pr49_15_5i : List AQInterval := [⟨1, 350, 2, 6380272, 7216071, 168375499196, 166719608450, 0⟩, ⟨1, 354, 2, 7216072, 8400000, 0, 0, 0⟩]
private theorem pr49_15_5ok : Graded 49 15 5 :=
  ⟨2, pr49_15_5, pr49_15_5i, by decide +kernel⟩

private def pr50_15_5 : Nat → Ticket 50 15 5
  | 0 => entry 514 c391_123_60 c341_108_55
  | _ => entry 2875 c432_136_64 c382_121_59
private def pr50_15_5i : List AQInterval := [⟨0, 365, 2, 6511343, 7352329, 15071128683, 13650721614, 0⟩, ⟨1, 400, 2, 7352330, 8400000, 179995883505, 178043854595, 0⟩]
private theorem pr50_15_5ok : Graded 50 15 5 :=
  ⟨2, pr50_15_5, pr50_15_5i, by decide +kernel⟩

private def pr51_15_5 : Nat → Ticket 51 15 5
  | 0 => entry 521 c389_132_66 c338_117_61
  | _ => entry 3474 c367_132_66 c316_117_61
private def pr51_15_5i : List AQInterval := [⟨0, 369, 2, 6642414, 7711523, 97621671878, 95968009543, 0⟩, ⟨1, 355, 2, 7711524, 8400000, 0, 0, 0⟩]
private theorem pr51_15_5ok : Graded 51 15 5 :=
  ⟨2, pr51_15_5, pr51_15_5i, by decide +kernel⟩

private def pr52_15_5 : Nat → Ticket 52 15 5
  | 0 => entry 544 c400_144_69 c348_129_64
  | 1 => entry 2178 c400_144_69 c348_129_64
  | _ => entry 7542 c400_144_69 c348_129_64
private def pr52_15_5i : List AQInterval := [⟨0, 369, 2, 6773485, 7198919, 251525189438, 249553581033, 0⟩, ⟨2, 360, 2, 7198920, 7527634, 89539843828, 87746668103, 0⟩, ⟨1, 378, 2, 7527635, 8400000, 0, 0, 0⟩]
private theorem pr52_15_5ok : Graded 52 15 5 :=
  ⟨3, pr52_15_5, pr52_15_5i, by decide +kernel⟩

private def pr53_15_5 : Nat → Ticket 53 15 5
  | 0 => entry 523 c400_123_60 c347_108_55
  | _ => entry 4961 c417_123_60 c364_108_55
private def pr53_15_5i : List AQInterval := [⟨0, 377, 2, 6904556, 7672856, 0, 0, 0⟩, ⟨1, 387, 2, 7672857, 8400000, 0, 0, 0⟩]
private theorem pr53_15_5ok : Graded 53 15 5 :=
  ⟨2, pr53_15_5, pr53_15_5i, by decide +kernel⟩

private def pr54_15_5 : Nat → Ticket 54 15 5
  | 0 => entry 518 c395_123_60 c341_108_55
  | _ => entry 2344 c450_136_64 c396_121_59
private def pr54_15_5i : List AQInterval := [⟨0, 374, 2, 7035627, 7675564, 0, 0, 0⟩, ⟨1, 415, 2, 7675565, 8400000, 173603778266, 171569835876, 0⟩]
private theorem pr54_15_5ok : Graded 54 15 5 :=
  ⟨2, pr54_15_5, pr54_15_5i, by decide +kernel⟩

private def pr55_15_5 : Nat → Ticket 55 15 5
  | _ => entry 544 c400_144_69 c345_129_64
private def pr55_15_5i : List AQInterval := [⟨0, 380, 2, 7166698, 8400000, 108537079331, 106606011387, 0⟩]
private theorem pr55_15_5ok : Graded 55 15 5 :=
  ⟨1, pr55_15_5, pr55_15_5i, by decide +kernel⟩

private def pr56_15_5 : Nat → Ticket 56 15 5
  | _ => entry 537 c401_136_64 c345_121_59
private def pr56_15_5i : List AQInterval := [⟨0, 381, 2, 7297769, 8400000, 0, 0, 0⟩]
private theorem pr56_15_5ok : Graded 56 15 5 :=
  ⟨1, pr56_15_5, pr56_15_5i, by decide +kernel⟩

private def pr57_15_5 : Nat → Ticket 57 15 5
  | _ => entry 552 c420_132_66 c363_117_61
private def pr57_15_5i : List AQInterval := [⟨0, 398, 2, 7428840, 8400000, 47926047530, 46149977596, 0⟩]
private theorem pr57_15_5ok : Graded 57 15 5 :=
  ⟨1, pr57_15_5, pr57_15_5i, by decide +kernel⟩

private def pr58_15_5 : Nat → Ticket 58 15 5
  | _ => entry 544 c400_144_69 c342_129_64
private def pr58_15_5i : List AQInterval := [⟨0, 378, 2, 7559911, 8400000, 0, 0, 0⟩]
private theorem pr58_15_5ok : Graded 58 15 5 :=
  ⟨1, pr58_15_5, pr58_15_5i, by decide +kernel⟩

private def pr59_15_5 : Nat → Ticket 59 15 5
  | _ => entry 529 c397_132_66 c338_117_61
private def pr59_15_5i : List AQInterval := [⟨0, 382, 2, 7690982, 8400000, 0, 0, 0⟩]
private theorem pr59_15_5ok : Graded 59 15 5 :=
  ⟨1, pr59_15_5, pr59_15_5i, by decide +kernel⟩

private def pr60_15_5 : Nat → Ticket 60 15 5
  | _ => entry 594 c450_144_69 c390_129_64
private def pr60_15_5i : List AQInterval := [⟨0, 419, 2, 7822053, 8400000, 272218880584, 269913561839, 0⟩]
private theorem pr60_15_5ok : Graded 60 15 5 :=
  ⟨1, pr60_15_5, pr60_15_5i, by decide +kernel⟩

theorem group_15_5 (d : Nat) (h1 : 10 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 15 5) : Graded d 15 5 := by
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
  | 10 => exact pr10_15_5ok
  | 11 => exact pr11_15_5ok
  | 12 => exact pr12_15_5ok
  | 13 => exact pr13_15_5ok
  | 14 => exact pr14_15_5ok
  | 15 => exact pr15_15_5ok
  | 16 => exact pr16_15_5ok
  | 17 => exact pr17_15_5ok
  | 18 => exact pr18_15_5ok
  | 19 => exact pr19_15_5ok
  | 20 => exact pr20_15_5ok
  | 21 => exact pr21_15_5ok
  | 22 => exact pr22_15_5ok
  | 23 => exact pr23_15_5ok
  | 24 => exact pr24_15_5ok
  | 25 => exact pr25_15_5ok
  | 26 => exact pr26_15_5ok
  | 27 => exact pr27_15_5ok
  | 28 => exact pr28_15_5ok
  | 29 => exact pr29_15_5ok
  | 30 => exact pr30_15_5ok
  | 31 => exact pr31_15_5ok
  | 32 => exact pr32_15_5ok
  | 33 => exact pr33_15_5ok
  | 34 => exact pr34_15_5ok
  | 35 => exact pr35_15_5ok
  | 36 => exact pr36_15_5ok
  | 37 => exact pr37_15_5ok
  | 38 => exact pr38_15_5ok
  | 39 => exact pr39_15_5ok
  | 40 => exact pr40_15_5ok
  | 41 => exact pr41_15_5ok
  | 42 => exact pr42_15_5ok
  | 43 => exact pr43_15_5ok
  | 44 => exact pr44_15_5ok
  | 45 => exact pr45_15_5ok
  | 46 => exact pr46_15_5ok
  | 47 => exact pr47_15_5ok
  | 48 => exact pr48_15_5ok
  | 49 => exact pr49_15_5ok
  | 50 => exact pr50_15_5ok
  | 51 => exact pr51_15_5ok
  | 52 => exact pr52_15_5ok
  | 53 => exact pr53_15_5ok
  | 54 => exact pr54_15_5ok
  | 55 => exact pr55_15_5ok
  | 56 => exact pr56_15_5ok
  | 57 => exact pr57_15_5ok
  | 58 => exact pr58_15_5ok
  | 59 => exact pr59_15_5ok
  | 60 => exact pr60_15_5ok
  | _ + 61 => omega

end
end Koala7049
