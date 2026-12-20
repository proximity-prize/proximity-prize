import ProximityPrize.SubmissionLower.Bundle7049R12
import ProximityPrize.SubmissionLower.Bundle7049R25
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr11_13_2 : Nat → Ticket 11 13 2
  | 0 => entry 586 c450_136_64 c439_123_62
  | 1 => entry 4084 c450_136_64 c439_123_62
  | 2 => entry 6284 c395_123_60 c384_110_58
  | _ => entry 9390 c450_136_64 c439_123_62
private def pr11_13_2i : List AQInterval := [⟨0, 367, 4, 1406678, 2016470, 98487147731, 90219264963, 0⟩, ⟨1, 372, 4, 2016471, 2640853, 0, 0, 0⟩, ⟨2, 330, 3, 2640854, 3950194, 19248774701, 16241482306, 0⟩, ⟨3, 327, 0, 3950195, 8400000, 2209136066312, 2208242530027, 0⟩]
private theorem pr11_13_2ok : Graded 11 13 2 :=
  ⟨4, pr11_13_2, pr11_13_2i, by decide +kernel⟩

private def pr12_13_2 : Nat → Ticket 12 13 2
  | 0 => entry 586 c450_136_64 c438_123_62
  | 1 => entry 4084 c450_136_64 c438_123_62
  | 2 => entry 6284 c395_123_60 c383_110_58
  | _ => entry 9390 c450_136_64 c438_123_62
private def pr12_13_2i : List AQInterval := [⟨0, 370, 4, 1537749, 2153838, 51199833767, 45415326989, 0⟩, ⟨1, 375, 4, 2153839, 2753155, 0, 0, 0⟩, ⟨2, 332, 3, 2753156, 4061513, 0, 0, 0⟩, ⟨3, 351, 1, 4061514, 8400000, 1498262429636, 1496188003815, 0⟩]
private theorem pr12_13_2ok : Graded 12 13 2 :=
  ⟨4, pr12_13_2, pr12_13_2i, by decide +kernel⟩

private def pr13_13_2 : Nat → Ticket 13 13 2
  | 0 => entry 586 c450_136_64 c437_123_62
  | 1 => entry 4761 c395_123_60 c382_110_58
  | 2 => entry 6284 c395_123_60 c382_110_58
  | _ => entry 9390 c450_136_64 c437_123_62
private def pr13_13_2i : List AQInterval := [⟨0, 373, 4, 1668820, 2289605, 55459904011, 40465689250, 0⟩, ⟨1, 323, 3, 2289606, 2923982, 223903019272, 216116093222, 0⟩, ⟨2, 335, 3, 2923983, 4219753, 0, 0, 0⟩, ⟨3, 352, 1, 4219754, 8400000, 1513108575803, 1511034585908, 0⟩]
private theorem pr13_13_2ok : Graded 13 13 2 :=
  ⟨4, pr13_13_2, pr13_13_2i, by decide +kernel⟩

private def pr14_13_2 : Nat → Ticket 14 13 2
  | 0 => entry 586 c450_136_64 c436_123_62
  | 1 => entry 4761 c395_123_60 c381_110_58
  | _ => entry 7114 c450_136_64 c436_123_62
private def pr14_13_2i : List AQInterval := [⟨0, 376, 4, 1799891, 2421590, 8115208557, 2152591808, 0⟩, ⟨1, 326, 3, 2421591, 3181200, 167091956663, 160745679342, 0⟩, ⟨2, 379, 3, 3181201, 4636315, 293169754978, 286413779118, 0⟩, ⟨2, 331, 0, 4636316, 8400000, 1826485538566, 1825611081461, 0⟩]
private theorem pr14_13_2ok : Graded 14 13 2 :=
  ⟨3, pr14_13_2, pr14_13_2i, by decide +kernel⟩

private def pr15_13_2 : Nat → Ticket 15 13 2
  | 0 => entry 586 c450_136_64 c435_123_62
  | 1 => entry 4234 c435_123_60 c420_110_58
  | _ => entry 9702 c432_136_64 c417_123_62
private def pr15_13_2i : List AQInterval := [⟨0, 379, 4, 1930962, 2545923, 0, 0, 0⟩, ⟨1, 359, 3, 2545924, 3434064, 173726139678, 168340852225, 0⟩, ⟨2, 369, 3, 3434065, 5395771, 92701591124, 88177939212, 0⟩, ⟨2, 317, 0, 5395772, 8400000, 0, 0, 0⟩]
private theorem pr15_13_2ok : Graded 15 13 2 :=
  ⟨3, pr15_13_2, pr15_13_2i, by decide +kernel⟩

private def pr16_13_2 : Nat → Ticket 16 13 2
  | 0 => entry 586 c450_136_64 c434_123_62
  | 1 => entry 4234 c435_123_60 c419_110_58
  | _ => entry 9702 c432_136_64 c416_123_62
private def pr16_13_2i : List AQInterval := [⟨0, 382, 4, 2062033, 2661975, 0, 0, 0⟩, ⟨1, 361, 3, 2661976, 3566109, 142029425309, 137203726292, 0⟩, ⟨2, 371, 3, 3566110, 5530421, 45206834814, 40974552922, 0⟩, ⟨2, 317, 0, 5530422, 8400000, 0, 0, 0⟩]
private theorem pr16_13_2ok : Graded 16 13 2 :=
  ⟨3, pr16_13_2, pr16_13_2i, by decide +kernel⟩

private def pr17_13_2 : Nat → Ticket 17 13 2
  | 0 => entry 586 c450_136_64 c433_123_62
  | 1 => entry 5851 c391_123_60 c374_110_58
  | _ => entry 9702 c432_136_64 c415_123_62
private def pr17_13_2i : List AQInterval := [⟨0, 385, 4, 2193104, 2770389, 0, 0, 0⟩, ⟨1, 328, 3, 2770390, 3690321, 59158775194, 55895680095, 0⟩, ⟨2, 373, 3, 3690322, 5653693, 7133429345, 2940701786, 0⟩, ⟨2, 317, 0, 5653694, 8400000, 0, 0, 0⟩]
private theorem pr17_13_2ok : Graded 17 13 2 :=
  ⟨3, pr17_13_2, pr17_13_2i, by decide +kernel⟩

private def pr18_13_2 : Nat → Ticket 18 13 2
  | 0 => entry 586 c450_136_64 c432_123_62
  | 1 => entry 4761 c395_123_60 c377_110_58
  | 2 => entry 7114 c450_136_64 c432_123_62
  | _ => entry 9390 c450_136_64 c432_123_62
private def pr18_13_2i : List AQInterval := [⟨0, 387, 4, 2324175, 2838208, 0, 0, 0⟩, ⟨1, 332, 3, 2838209, 3564764, 50028288618, 46680065557, 0⟩, ⟨2, 385, 3, 3564765, 5024087, 160127217625, 154883477670, 0⟩, ⟨3, 356, 1, 5024088, 8400000, 1462258436239, 1459031433584, 0⟩]
private theorem pr18_13_2ok : Graded 18 13 2 :=
  ⟨4, pr18_13_2, pr18_13_2i, by decide +kernel⟩

private def pr19_13_2 : Nat → Ticket 19 13 2
  | 0 => entry 594 c450_144_69 c431_131_67
  | 1 => entry 4761 c395_123_60 c376_110_58
  | 2 => entry 7114 c450_136_64 c431_123_62
  | _ => entry 9390 c450_136_64 c431_123_62
private def pr19_13_2i : List AQInterval := [⟨0, 390, 4, 2455246, 2949284, 0, 0, 0⟩, ⟨1, 334, 3, 2949285, 3685608, 25190372251, 22044958649, 0⟩, ⟨2, 387, 3, 3685609, 5154165, 119780653184, 114651277289, 0⟩, ⟨3, 355, 1, 5154166, 8400000, 1362740234113, 1360767269491, 0⟩]
private theorem pr19_13_2ok : Graded 19 13 2 :=
  ⟨4, pr19_13_2, pr19_13_2i, by decide +kernel⟩

private def pr20_13_2 : Nat → Ticket 20 13 2
  | 0 => entry 535 c412_123_60 c392_110_58
  | 1 => entry 5851 c391_123_60 c371_110_58
  | _ => entry 9702 c432_136_64 c412_123_62
private def pr20_13_2i : List AQInterval := [⟨0, 351, 3, 2586317, 3180080, 208670000584, 201929013903, 0⟩, ⟨1, 335, 3, 3180081, 4092353, 0, 0, 0⟩, ⟨2, 380, 3, 4092354, 5972473, 0, 0, 0⟩, ⟨2, 317, 0, 5972474, 8400000, 0, 0, 0⟩]
private theorem pr20_13_2ok : Graded 20 13 2 :=
  ⟨3, pr20_13_2, pr20_13_2i, by decide +kernel⟩

private def pr21_13_2 : Nat → Ticket 21 13 2
  | 0 => entry 558 c435_123_60 c414_110_58
  | 1 => entry 4234 c435_123_60 c414_110_58
  | _ => entry 9702 c432_136_64 c411_123_62
private def pr21_13_2i : List AQInterval := [⟨0, 370, 3, 2717388, 3367064, 202786399178, 196074641735, 0⟩, ⟨1, 373, 3, 3367065, 4289726, 0, 0, 0⟩, ⟨2, 383, 3, 4289727, 6109627, 0, 0, 0⟩, ⟨2, 317, 0, 6109628, 8400000, 0, 0, 0⟩]
private theorem pr21_13_2ok : Graded 21 13 2 :=
  ⟨3, pr21_13_2, pr21_13_2i, by decide +kernel⟩

private def pr22_13_2 : Nat → Ticket 22 13 2
  | 0 => entry 558 c435_123_60 c413_110_58
  | 1 => entry 4234 c435_123_60 c413_110_58
  | _ => entry 9702 c432_136_64 c410_123_62
private def pr22_13_2i : List AQInterval := [⟨0, 372, 3, 2848459, 3525290, 158175856256, 152005537204, 0⟩, ⟨1, 376, 3, 3525291, 4440298, 0, 0, 0⟩, ⟨2, 386, 3, 4440299, 6242480, 0, 0, 0⟩, ⟨2, 317, 0, 6242481, 8400000, 0, 0, 0⟩]
private theorem pr22_13_2ok : Graded 22 13 2 :=
  ⟨3, pr22_13_2, pr22_13_2i, by decide +kernel⟩

private def pr23_13_2 : Nat → Ticket 23 13 2
  | 0 => entry 558 c435_123_60 c412_110_58
  | 1 => entry 6468 c432_136_64 c409_123_62
  | 2 => entry 8505 c375_123_60 c352_110_58
  | _ => entry 14553 c432_136_64 c409_123_62
private def pr23_13_2i : List AQInterval := [⟨0, 374, 3, 2979530, 3666005, 120034586902, 114630790207, 0⟩, ⟨1, 373, 3, 3666006, 4741221, 180896339923, 174794820158, 0⟩, ⟨2, 323, 2, 4741222, 7280813, 266619062209, 263010920932, 0⟩, ⟨3, 317, 0, 7280814, 8400000, 0, 0, 0⟩]
private theorem pr23_13_2ok : Graded 23 13 2 :=
  ⟨4, pr23_13_2, pr23_13_2i, by decide +kernel⟩

private def pr24_13_2 : Nat → Ticket 24 13 2
  | 0 => entry 560 c437_123_60 c413_110_58
  | 1 => entry 5153 c437_123_60 c413_110_58
  | 2 => entry 7440 c342_123_60 c318_110_58
  | _ => entry 9820 c342_123_60 c318_110_58
private def pr24_13_2i : List AQInterval := [⟨0, 378, 3, 3110601, 3818304, 94876854251, 90061062626, 0⟩, ⟨1, 380, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨2, 298, 2, 4667050, 6861350, 175915947990, 173201614957, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_2ok : Graded 24 13 2 :=
  ⟨4, pr24_13_2, pr24_13_2i, by decide +kernel⟩

private def pr25_13_2 : Nat → Ticket 25 13 2
  | 0 => entry 573 c450_123_60 c425_110_58
  | 1 => entry 5153 c437_123_60 c412_110_58
  | 2 => entry 7440 c342_123_60 c317_110_58
  | _ => entry 9820 c342_123_60 c317_110_58
private def pr25_13_2i : List AQInterval := [⟨0, 390, 3, 3241672, 3942134, 100435535916, 95610476142, 0⟩, ⟨1, 382, 3, 3942135, 4743395, 0, 0, 0⟩, ⟨2, 299, 2, 4743396, 6936963, 166778418408, 164376133641, 0⟩, ⟨3, 251, 0, 6936964, 8400000, 0, 0, 0⟩]
private theorem pr25_13_2ok : Graded 25 13 2 :=
  ⟨4, pr25_13_2, pr25_13_2i, by decide +kernel⟩

private def pr26_13_2 : Nat → Ticket 26 13 2
  | 0 => entry 518 c395_123_60 c369_110_58
  | 1 => entry 4084 c450_136_64 c424_123_62
  | 2 => entry 7211 c450_144_69 c424_131_67
  | _ => entry 9390 c450_136_64 c424_123_62
private def pr26_13_2i : List AQInterval := [⟨0, 351, 3, 3372743, 3976304, 0, 0, 0⟩, ⟨1, 393, 3, 3976305, 4762047, 150311656878, 144517838321, 0⟩, ⟨2, 406, 3, 4762048, 6294842, 0, 0, 0⟩, ⟨3, 362, 1, 6294843, 8400000, 1274234734448, 1272114318601, 0⟩]
private theorem pr26_13_2ok : Graded 26 13 2 :=
  ⟨4, pr26_13_2, pr26_13_2i, by decide +kernel⟩

private def pr27_13_2 : Nat → Ticket 27 13 2
  | 0 => entry 558 c435_123_60 c408_110_58
  | 1 => entry 4447 c450_136_64 c423_123_62
  | 2 => entry 8505 c375_123_60 c348_110_58
  | _ => entry 14553 c432_136_64 c405_123_62
private def pr27_13_2i : List AQInterval := [⟨0, 383, 3, 3503814, 4190585, 7285068967, 3776907216, 0⟩, ⟨1, 397, 3, 4190586, 5116724, 69557620422, 64863265932, 0⟩, ⟨2, 328, 2, 5116725, 7701695, 211592933003, 208436101778, 0⟩, ⟨3, 317, 0, 7701696, 8400000, 0, 0, 0⟩]
private theorem pr27_13_2ok : Graded 27 13 2 :=
  ⟨4, pr27_13_2, pr27_13_2i, by decide +kernel⟩

private def pr28_13_2 : Nat → Ticket 28 13 2
  | 0 => entry 558 c435_123_60 c407_110_58
  | 1 => entry 6468 c432_136_64 c404_123_62
  | 2 => entry 8505 c375_123_60 c347_110_58
  | _ => entry 14553 c432_136_64 c404_123_62
private def pr28_13_2i : List AQInterval := [⟨0, 385, 3, 3634885, 4291832, 0, 0, 0⟩, ⟨1, 383, 3, 4291833, 5370905, 0, 0, 0⟩, ⟨2, 332, 2, 5370906, 8169784, 148776553480, 146081996804, 0⟩, ⟨3, 317, 0, 8169785, 8400000, 0, 0, 0⟩]
private theorem pr28_13_2ok : Graded 28 13 2 :=
  ⟨4, pr28_13_2, pr28_13_2i, by decide +kernel⟩

private def pr29_13_2 : Nat → Ticket 29 13 2
  | 0 => entry 518 c395_123_60 c366_110_58
  | 1 => entry 4084 c450_136_64 c421_123_62
  | 2 => entry 7211 c450_144_69 c421_131_67
  | _ => entry 7114 c450_136_64 c421_123_62
private def pr29_13_2i : List AQInterval := [⟨0, 358, 3, 3765956, 4280528, 0, 0, 0⟩, ⟨1, 398, 3, 4280529, 5065995, 58599498107, 53833257189, 0⟩, ⟨2, 410, 3, 5065996, 6436209, 0, 0, 0⟩, ⟨3, 402, 2, 6436210, 8400000, 439533728620, 435526198100, 0⟩]
private theorem pr29_13_2ok : Graded 29 13 2 :=
  ⟨4, pr29_13_2, pr29_13_2i, by decide +kernel⟩

private def pr30_13_2 : Nat → Ticket 30 13 2
  | 0 => entry 573 c450_123_60 c420_110_58
  | 1 => entry 5153 c437_123_60 c407_110_58
  | 2 => entry 5637 c342_123_60 c312_110_58
  | _ => entry 9820 c342_123_60 c312_110_58
private def pr30_13_2i : List AQInterval := [⟨0, 401, 3, 3897027, 4512582, 0, 0, 0⟩, ⟨1, 391, 3, 4512583, 4992256, 0, 0, 0⟩, ⟨2, 301, 2, 4992257, 6471340, 165182813254, 162319604715, 0⟩, ⟨3, 283, 1, 6471341, 8400000, 533911790103, 532545740201, 0⟩]
private theorem pr30_13_2ok : Graded 30 13 2 :=
  ⟨4, pr30_13_2, pr30_13_2i, by decide +kernel⟩

private def pr31_13_2 : Nat → Ticket 31 13 2
  | 0 => entry 518 c395_123_60 c364_110_58
  | 1 => entry 4084 c450_136_64 c419_123_62
  | 2 => entry 5463 c450_144_69 c419_131_67
  | _ => entry 6284 c395_123_60 c364_110_58
private def pr31_13_2i : List AQInterval := [⟨0, 362, 3, 4028098, 4405289, 0, 0, 0⟩, ⟨1, 399, 3, 4405290, 5083814, 29554969220, 25263516293, 0⟩, ⟨2, 412, 3, 5083815, 6214946, 0, 0, 0⟩, ⟨3, 359, 2, 6214947, 8400000, 75811057238, 73356931532, 0⟩]
private theorem pr31_13_2ok : Graded 31 13 2 :=
  ⟨4, pr31_13_2, pr31_13_2i, by decide +kernel⟩

private def pr32_13_2 : Nat → Ticket 32 13 2
  | 0 => entry 586 c450_136_64 c418_123_62
  | 1 => entry 4084 c450_136_64 c418_123_62
  | 2 => entry 7114 c450_136_64 c418_123_62
  | _ => entry 9390 c450_136_64 c418_123_62
private def pr32_13_2i : List AQInterval := [⟨0, 404, 3, 4159169, 4646630, 228791839762, 215059092548, 0⟩, ⟨1, 404, 3, 4646631, 5397883, 0, 0, 0⟩, ⟨2, 416, 3, 5397884, 6477391, 0, 0, 0⟩, ⟨3, 399, 2, 6477392, 8400000, 429952337779, 424999735282, 0⟩]
private theorem pr32_13_2ok : Graded 32 13 2 :=
  ⟨4, pr32_13_2, pr32_13_2i, by decide +kernel⟩

private def pr33_13_2 : Nat → Ticket 33 13 2
  | 0 => entry 586 c450_136_64 c417_123_62
  | 1 => entry 4509 c450_144_69 c417_131_67
  | _ => entry 8776 c391_123_60 c358_110_58
private def pr33_13_2i : List AQInterval := [⟨0, 407, 3, 4290240, 4884899, 166258504276, 157643313980, 0⟩, ⟨1, 409, 3, 4884900, 5833922, 0, 0, 0⟩, ⟨2, 348, 2, 5833923, 8400000, 127436220747, 124823226039, 0⟩]
private theorem pr33_13_2ok : Graded 33 13 2 :=
  ⟨3, pr33_13_2, pr33_13_2i, by decide +kernel⟩

private def pr34_13_2 : Nat → Ticket 34 13 2
  | 0 => entry 586 c450_136_64 c416_123_62
  | 1 => entry 4509 c450_144_69 c416_131_67
  | _ => entry 8776 c391_123_60 c357_110_58
private def pr34_13_2i : List AQInterval := [⟨0, 410, 3, 4421311, 5078482, 123812011919, 118094160946, 0⟩, ⟨1, 412, 3, 5078483, 5986078, 0, 0, 0⟩, ⟨2, 349, 2, 5986079, 8400000, 74316931825, 72081472270, 0⟩]
private theorem pr34_13_2ok : Graded 34 13 2 :=
  ⟨3, pr34_13_2, pr34_13_2i, by decide +kernel⟩

private def pr35_13_2 : Nat → Ticket 35 13 2
  | 0 => entry 586 c450_136_64 c415_123_62
  | 1 => entry 5541 c345_112_54 c310_99_52
  | _ => entry 9390 c450_136_64 c415_123_62
private def pr35_13_2i : List AQInterval := [⟨0, 412, 3, 4552382, 5217652, 77716700028, 72685671199, 0⟩, ⟨1, 306, 2, 5217653, 6616356, 48153847620, 46376748430, 0⟩, ⟨2, 399, 2, 6616357, 8400000, 432034358020, 425110957071, 0⟩]
private theorem pr35_13_2ok : Graded 35 13 2 :=
  ⟨3, pr35_13_2, pr35_13_2i, by decide +kernel⟩

private def pr36_13_2 : Nat → Ticket 36 13 2
  | 0 => entry 586 c450_136_64 c414_123_62
  | 1 => entry 5541 c345_112_54 c309_99_52
  | _ => entry 9390 c450_136_64 c414_123_62
private def pr36_13_2i : List AQInterval := [⟨0, 414, 3, 4683453, 5346460, 36211860361, 31742970883, 0⟩, ⟨1, 307, 2, 5346461, 6744757, 20767235092, 19179355978, 0⟩, ⟨2, 401, 2, 6744758, 8400000, 416996530901, 410551533191, 0⟩]
private theorem pr36_13_2ok : Graded 36 13 2 :=
  ⟨3, pr36_13_2, pr36_13_2i, by decide +kernel⟩

private def pr37_13_2 : Nat → Ticket 37 13 2
  | 0 => entry 594 c450_144_69 c413_131_67
  | 1 => entry 4139 c450_144_69 c413_131_67
  | _ => entry 6284 c395_123_60 c358_110_58
private def pr37_13_2i : List AQInterval := [⟨0, 416, 3, 4814524, 5478708, 116490211542, 109965570147, 0⟩, ⟨1, 419, 3, 5478709, 6239538, 0, 0, 0⟩, ⟨2, 357, 2, 6239539, 8400000, 108529563539, 105970490793, 0⟩]
private theorem pr37_13_2ok : Graded 37 13 2 :=
  ⟨3, pr37_13_2, pr37_13_2i, by decide +kernel⟩

private def pr38_13_2 : Nat → Ticket 38 13 2
  | 0 => entry 594 c450_144_69 c412_131_67
  | 1 => entry 4139 c450_144_69 c412_131_67
  | _ => entry 6284 c395_123_60 c357_110_58
private def pr38_13_2i : List AQInterval := [⟨0, 418, 3, 4945595, 5624031, 60259198620, 54581792138, 0⟩, ⟨1, 421, 3, 5624032, 6316981, 0, 0, 0⟩, ⟨2, 357, 2, 6316982, 8400000, 77469965740, 75129887925, 0⟩]
private theorem pr38_13_2ok : Graded 38 13 2 :=
  ⟨3, pr38_13_2, pr38_13_2i, by decide +kernel⟩

private def pr39_13_2 : Nat → Ticket 39 13 2
  | 0 => entry 594 c450_144_69 c411_131_67
  | 1 => entry 4139 c450_144_69 c411_131_67
  | _ => entry 6284 c395_123_60 c356_110_58
private def pr39_13_2i : List AQInterval := [⟨0, 421, 3, 5076666, 5804790, 20035601760, 15029417867, 0⟩, ⟨1, 424, 3, 5804791, 6434593, 0, 0, 0⟩, ⟨2, 359, 2, 6434594, 8400000, 69082771270, 66527474522, 0⟩]
private theorem pr39_13_2ok : Graded 39 13 2 :=
  ⟨3, pr39_13_2, pr39_13_2i, by decide +kernel⟩

private def pr40_13_2 : Nat → Ticket 40 13 2
  | 0 => entry 594 c450_144_69 c410_131_67
  | 1 => entry 4139 c450_144_69 c410_131_67
  | _ => entry 6284 c395_123_60 c355_110_58
private def pr40_13_2i : List AQInterval := [⟨0, 423, 3, 5207737, 5915102, 0, 0, 0⟩, ⟨1, 426, 3, 5915103, 6496700, 0, 0, 0⟩, ⟨2, 359, 2, 6496701, 8400000, 49990264368, 47659361379, 0⟩]
private theorem pr40_13_2ok : Graded 40 13 2 :=
  ⟨3, pr40_13_2, pr40_13_2i, by decide +kernel⟩

private def pr41_13_2 : Nat → Ticket 41 13 2
  | 0 => entry 594 c450_144_69 c409_131_67
  | 1 => entry 3780 c375_123_60 c334_110_58
  | _ => entry 6468 c432_136_64 c391_123_62
private def pr41_13_2i : List AQInterval := [⟨0, 425, 3, 5338808, 6005944, 0, 0, 0⟩, ⟨1, 339, 2, 6005945, 7171129, 147919027147, 143818481898, 0⟩, ⟨2, 396, 2, 7171130, 8400000, 271184868231, 266274552682, 0⟩]
private theorem pr41_13_2ok : Graded 41 13 2 :=
  ⟨3, pr41_13_2, pr41_13_2i, by decide +kernel⟩

private def pr42_13_2 : Nat → Ticket 42 13 2
  | 0 => entry 594 c450_144_69 c408_131_67
  | 1 => entry 4139 c450_144_69 c408_131_67
  | _ => entry 6284 c395_123_60 c353_110_58
private def pr42_13_2i : List AQInterval := [⟨0, 427, 3, 5469879, 6090878, 0, 0, 0⟩, ⟨1, 429, 3, 6090879, 6559385, 0, 0, 0⟩, ⟨2, 358, 2, 6559386, 8400000, 29921689240, 27788229204, 0⟩]
private theorem pr42_13_2ok : Graded 42 13 2 :=
  ⟨3, pr42_13_2, pr42_13_2i, by decide +kernel⟩

private def pr43_13_2 : Nat → Ticket 43 13 2
  | 0 => entry 594 c450_144_69 c407_131_67
  | 1 => entry 4139 c450_144_69 c407_131_67
  | _ => entry 6284 c395_123_60 c352_110_58
private def pr43_13_2i : List AQInterval := [⟨0, 429, 3, 5600950, 6169703, 0, 0, 0⟩, ⟨1, 430, 3, 6169704, 6560480, 0, 0, 0⟩, ⟨2, 358, 2, 6560481, 8400000, 46877376100, 44556568717, 0⟩]
private theorem pr43_13_2ok : Graded 43 13 2 :=
  ⟨3, pr43_13_2, pr43_13_2i, by decide +kernel⟩

private def pr44_13_2 : Nat → Ticket 44 13 2
  | 0 => entry 594 c450_144_69 c406_131_67
  | 1 => entry 3901 c391_123_60 c347_110_58
  | _ => entry 6468 c432_136_64 c388_123_62
private def pr44_13_2i : List AQInterval := [⟨0, 432, 3, 5732021, 6275194, 0, 0, 0⟩, ⟨1, 352, 2, 6275195, 7181966, 183083832494, 176914156771, 0⟩, ⟨2, 395, 2, 7181967, 8400000, 315711141098, 309159779782, 0⟩]
private theorem pr44_13_2ok : Graded 44 13 2 :=
  ⟨3, pr44_13_2, pr44_13_2i, by decide +kernel⟩

private def pr45_13_2 : Nat → Ticket 45 13 2
  | 0 => entry 465 c342_123_60 c297_110_58
  | 1 => entry 4623 c380_123_60 c335_110_58
  | _ => entry 5637 c342_123_60 c297_110_58
private def pr45_13_2i : List AQInterval := [⟨0, 317, 2, 5863092, 6298301, 127513614095, 116589499382, 0⟩, ⟨1, 344, 2, 6298302, 7527612, 95813457587, 93194095277, 0⟩, ⟨2, 335, 2, 7527613, 8400000, 0, 0, 0⟩]
private theorem pr45_13_2ok : Graded 45 13 2 :=
  ⟨3, pr45_13_2, pr45_13_2i, by decide +kernel⟩

private def pr46_13_2 : Nat → Ticket 46 13 2
  | 0 => entry 465 c342_123_60 c296_110_58
  | _ => entry 4623 c380_123_60 c334_110_58
private def pr46_13_2i : List AQInterval := [⟨0, 322, 2, 5994163, 6832763, 89468122534, 86575983151, 0⟩, ⟨1, 352, 2, 6832764, 8400000, 0, 0, 0⟩]
private theorem pr46_13_2ok : Graded 46 13 2 :=
  ⟨2, pr46_13_2, pr46_13_2i, by decide +kernel⟩

private def pr47_13_2 : Nat → Ticket 47 13 2
  | 0 => entry 457 c345_112_54 c298_99_52
  | _ => entry 4761 c395_123_60 c348_110_58
private def pr47_13_2i : List AQInterval := [⟨0, 326, 2, 6125234, 6917035, 0, 0, 0⟩, ⟨1, 363, 2, 6917036, 8400000, 10161995544, 8111445027, 0⟩]
private theorem pr47_13_2ok : Graded 47 13 2 :=
  ⟨2, pr47_13_2, pr47_13_2i, by decide +kernel⟩

private def pr48_13_2 : Nat → Ticket 48 13 2
  | 0 => entry 457 c345_112_54 c297_99_52
  | _ => entry 4761 c395_123_60 c347_110_58
private def pr48_13_2i : List AQInterval := [⟨0, 327, 2, 6256305, 6975290, 0, 0, 0⟩, ⟨1, 364, 2, 6975291, 8400000, 11835725198, 9774361524, 0⟩]
private theorem pr48_13_2ok : Graded 48 13 2 :=
  ⟨2, pr48_13_2, pr48_13_2i, by decide +kernel⟩

private def pr49_13_2 : Nat → Ticket 49 13 2
  | 0 => entry 2520 c375_123_60 c326_110_58
  | _ => entry 3901 c391_123_60 c342_110_58
private def pr49_13_2i : List AQInterval := [⟨0, 343, 2, 6387376, 7056982, 115069189494, 111210199629, 0⟩, ⟨1, 363, 2, 7056983, 8400000, 0, 0, 0⟩]
private theorem pr49_13_2ok : Graded 49 13 2 :=
  ⟨2, pr49_13_2, pr49_13_2i, by decide +kernel⟩

private def pr50_13_2 : Nat → Ticket 50 13 2
  | 0 => entry 498 c375_123_60 c325_110_58
  | _ => entry 2601 c391_123_60 c341_110_58
private def pr50_13_2i : List AQInterval := [⟨0, 351, 2, 6518447, 7261596, 125489072434, 119129361120, 0⟩, ⟨1, 368, 2, 7261597, 8400000, 0, 0, 0⟩]
private theorem pr50_13_2ok : Graded 50 13 2 :=
  ⟨2, pr50_13_2, pr50_13_2i, by decide +kernel⟩

private def pr51_13_2 : Nat → Ticket 51 13 2
  | _ => entry 2712 c378_136_64 c327_123_62
private def pr51_13_2i : List AQInterval := [⟨0, 347, 2, 6649518, 7412071, 190526007326, 184122179884, 0⟩, ⟨0, 360, 2, 7412072, 8400000, 0, 0, 0⟩]
private theorem pr51_13_2ok : Graded 51 13 2 :=
  ⟨1, pr51_13_2, pr51_13_2i, by decide +kernel⟩

private def pr52_13_2 : Nat → Ticket 52 13 2
  | _ => entry 2601 c391_123_60 c339_110_58
private def pr52_13_2i : List AQInterval := [⟨0, 359, 2, 6780589, 7397222, 122718201058, 118262672112, 0⟩, ⟨0, 369, 2, 7397223, 8400000, 0, 0, 0⟩]
private theorem pr52_13_2ok : Graded 52 13 2 :=
  ⟨1, pr52_13_2, pr52_13_2i, by decide +kernel⟩

private def pr53_13_2 : Nat → Ticket 53 13 2
  | _ => entry 2733 c395_123_60 c342_110_58
private def pr53_13_2i : List AQInterval := [⟨0, 362, 2, 6911660, 7377853, 123020086880, 113897329711, 0⟩, ⟨0, 370, 2, 7377854, 8400000, 0, 0, 0⟩]
private theorem pr53_13_2ok : Graded 53 13 2 :=
  ⟨1, pr53_13_2, pr53_13_2i, by decide +kernel⟩

private def pr54_13_2 : Nat → Ticket 54 13 2
  | _ => entry 2733 c395_123_60 c341_110_58
private def pr54_13_2i : List AQInterval := [⟨0, 364, 2, 7042731, 7695049, 69273087349, 66358143218, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_2ok : Graded 54 13 2 :=
  ⟨1, pr54_13_2, pr54_13_2i, by decide +kernel⟩

private def pr55_13_2 : Nat → Ticket 55 13 2
  | _ => entry 514 c378_136_64 c323_123_62
private def pr55_13_2i : List AQInterval := [⟨0, 361, 2, 7173802, 8400000, 41873708763, 39327680116, 0⟩]
private theorem pr55_13_2ok : Graded 55 13 2 :=
  ⟨1, pr55_13_2, pr55_13_2i, by decide +kernel⟩

private def pr56_13_2 : Nat → Ticket 56 13 2
  | _ => entry 530 c394_136_64 c338_123_62
private def pr56_13_2i : List AQInterval := [⟨0, 374, 2, 7304873, 8400000, 120243953708, 116959595994, 0⟩]
private theorem pr56_13_2ok : Graded 56 13 2 :=
  ⟨1, pr56_13_2, pr56_13_2i, by decide +kernel⟩

private def pr57_13_2 : Nat → Ticket 57 13 2
  | _ => entry 498 c375_123_60 c318_110_58
private def pr57_13_2i : List AQInterval := [⟨0, 364, 2, 7435944, 8400000, 0, 0, 0⟩]
private theorem pr57_13_2ok : Graded 57 13 2 :=
  ⟨1, pr57_13_2, pr57_13_2i, by decide +kernel⟩

private def pr58_13_2 : Nat → Ticket 58 13 2
  | _ => entry 514 c378_136_64 c320_123_62
private def pr58_13_2i : List AQInterval := [⟨0, 362, 2, 7567015, 8400000, 0, 0, 0⟩]
private theorem pr58_13_2ok : Graded 58 13 2 :=
  ⟨1, pr58_13_2, pr58_13_2i, by decide +kernel⟩

private def pr59_13_2 : Nat → Ticket 59 13 2
  | _ => entry 518 c395_123_60 c336_110_58
private def pr59_13_2i : List AQInterval := [⟨0, 378, 2, 7698086, 8400000, 0, 0, 0⟩]
private theorem pr59_13_2ok : Graded 59 13 2 :=
  ⟨1, pr59_13_2, pr59_13_2i, by decide +kernel⟩

private def pr60_13_2 : Nat → Ticket 60 13 2
  | _ => entry 518 c395_123_60 c335_110_58
private def pr60_13_2i : List AQInterval := [⟨0, 378, 2, 7829157, 8400000, 0, 0, 0⟩]
private theorem pr60_13_2ok : Graded 60 13 2 :=
  ⟨1, pr60_13_2, pr60_13_2i, by decide +kernel⟩

theorem group_13_2 (d : Nat) (h1 : 11 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 2) : Graded d 13 2 := by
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
  | 11 => exact pr11_13_2ok
  | 12 => exact pr12_13_2ok
  | 13 => exact pr13_13_2ok
  | 14 => exact pr14_13_2ok
  | 15 => exact pr15_13_2ok
  | 16 => exact pr16_13_2ok
  | 17 => exact pr17_13_2ok
  | 18 => exact pr18_13_2ok
  | 19 => exact pr19_13_2ok
  | 20 => exact pr20_13_2ok
  | 21 => exact pr21_13_2ok
  | 22 => exact pr22_13_2ok
  | 23 => exact pr23_13_2ok
  | 24 => exact pr24_13_2ok
  | 25 => exact pr25_13_2ok
  | 26 => exact pr26_13_2ok
  | 27 => exact pr27_13_2ok
  | 28 => exact pr28_13_2ok
  | 29 => exact pr29_13_2ok
  | 30 => exact pr30_13_2ok
  | 31 => exact pr31_13_2ok
  | 32 => exact pr32_13_2ok
  | 33 => exact pr33_13_2ok
  | 34 => exact pr34_13_2ok
  | 35 => exact pr35_13_2ok
  | 36 => exact pr36_13_2ok
  | 37 => exact pr37_13_2ok
  | 38 => exact pr38_13_2ok
  | 39 => exact pr39_13_2ok
  | 40 => exact pr40_13_2ok
  | 41 => exact pr41_13_2ok
  | 42 => exact pr42_13_2ok
  | 43 => exact pr43_13_2ok
  | 44 => exact pr44_13_2ok
  | 45 => exact pr45_13_2ok
  | 46 => exact pr46_13_2ok
  | 47 => exact pr47_13_2ok
  | 48 => exact pr48_13_2ok
  | 49 => exact pr49_13_2ok
  | 50 => exact pr50_13_2ok
  | 51 => exact pr51_13_2ok
  | 52 => exact pr52_13_2ok
  | 53 => exact pr53_13_2ok
  | 54 => exact pr54_13_2ok
  | 55 => exact pr55_13_2ok
  | 56 => exact pr56_13_2ok
  | 57 => exact pr57_13_2ok
  | 58 => exact pr58_13_2ok
  | 59 => exact pr59_13_2ok
  | 60 => exact pr60_13_2ok
  | _ + 61 => omega

end
end Koala7049
