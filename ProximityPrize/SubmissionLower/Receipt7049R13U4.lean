import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R16
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R20
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R3
import ProximityPrize.SubmissionLower.Bundle7049R31

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_13_4 : Nat → Ticket 9 13 4
  | 0 => entry 586 c450_136_64 c441_123_60
  | 1 => entry 4084 c450_136_64 c441_123_60
  | 2 => entry 6284 c395_123_60 c386_110_56
  | _ => entry 9390 c450_136_64 c441_123_60
private def pr9_13_4i : List AQInterval := [⟨0, 361, 4, 1144536, 1729681, 187212930024, 165364654809, 0⟩, ⟨1, 365, 4, 1729682, 2340716, 0, 0, 0⟩, ⟨2, 325, 3, 2340717, 3618540, 101433788946, 97667352371, 0⟩, ⟨3, 327, 0, 3618541, 8400000, 2173123752096, 2172230507256, 0⟩]
private theorem pr9_13_4ok : Graded 9 13 4 :=
  ⟨4, pr9_13_4, pr9_13_4i, by decide +kernel⟩

private def pr10_13_4 : Nat → Ticket 10 13 4
  | 0 => entry 578 c450_128_63 c440_115_59
  | 1 => entry 4024 c450_128_63 c440_115_59
  | 2 => entry 7010 c450_128_63 c440_115_59
  | _ => entry 7751 c356_128_63 c346_115_59
private def pr10_13_4i : List AQInterval := [⟨0, 364, 4, 1275607, 1950272, 0, 0, 0⟩, ⟨1, 371, 4, 1950273, 2481846, 0, 0, 0⟩, ⟨2, 367, 3, 2481847, 3869842, 265571188392, 259457216551, 0⟩, ⟨3, 261, 0, 3869843, 8400000, 1379472681380, 1378977375194, 0⟩]
private theorem pr10_13_4ok : Graded 10 13 4 :=
  ⟨4, pr10_13_4, pr10_13_4i, by decide +kernel⟩

private def pr11_13_4 : Nat → Ticket 11 13 4
  | 0 => entry 586 c450_136_64 c439_123_60
  | 1 => entry 4447 c450_136_64 c439_123_60
  | 2 => entry 8776 c391_123_60 c380_110_56
  | _ => entry 9702 c432_136_64 c421_123_60
private def pr11_13_4i : List AQInterval := [⟨0, 367, 4, 1406678, 2017949, 92647750000, 84354167283, 0⟩, ⟨1, 372, 4, 2017950, 2675702, 0, 0, 0⟩, ⟨2, 326, 3, 2675703, 4312978, 0, 0, 0⟩, ⟨3, 317, 0, 4312979, 8400000, 0, 0, 0⟩]
private theorem pr11_13_4ok : Graded 11 13 4 :=
  ⟨4, pr11_13_4, pr11_13_4i, by decide +kernel⟩

private def pr12_13_4 : Nat → Ticket 12 13 4
  | 0 => entry 586 c450_136_64 c438_123_60
  | 1 => entry 4084 c450_136_64 c438_123_60
  | 2 => entry 6284 c395_123_60 c383_110_56
  | _ => entry 9390 c450_136_64 c438_123_60
private def pr12_13_4i : List AQInterval := [⟨0, 370, 4, 1537749, 2154595, 45406389658, 39624034360, 0⟩, ⟨1, 375, 4, 2154596, 2748961, 0, 0, 0⟩, ⟨2, 332, 3, 2748962, 4061513, 0, 0, 0⟩, ⟨3, 351, 1, 4061514, 8400000, 1495467458968, 1493393992153, 0⟩]
private theorem pr12_13_4ok : Graded 12 13 4 :=
  ⟨4, pr12_13_4, pr12_13_4i, by decide +kernel⟩

private def pr13_13_4 : Nat → Ticket 13 13 4
  | 0 => entry 586 c450_136_64 c437_123_60
  | 1 => entry 4761 c395_123_60 c382_110_56
  | 2 => entry 6284 c395_123_60 c382_110_56
  | _ => entry 9390 c450_136_64 c437_123_60
private def pr13_13_4i : List AQInterval := [⟨0, 373, 4, 1668820, 2290225, 49592221387, 43184479673, 0⟩, ⟨1, 323, 3, 2290226, 2924968, 223216075934, 215416190028, 0⟩, ⟨2, 335, 3, 2924969, 4219753, 0, 0, 0⟩, ⟨3, 352, 1, 4219754, 8400000, 1510298401783, 1508225375605, 0⟩]
private theorem pr13_13_4ok : Graded 13 13 4 :=
  ⟨4, pr13_13_4, pr13_13_4i, by decide +kernel⟩

private def pr14_13_4 : Nat → Ticket 14 13 4
  | 0 => entry 586 c450_136_64 c436_123_60
  | 1 => entry 4761 c395_123_60 c381_110_56
  | _ => entry 7114 c450_136_64 c436_123_60
private def pr14_13_4i : List AQInterval := [⟨0, 376, 4, 1799891, 2421660, 1088675088, 0, 0⟩, ⟨1, 326, 3, 2421661, 3181308, 167021145134, 160674050332, 0⟩, ⟨2, 379, 3, 3181309, 4642190, 283097823687, 276344846320, 0⟩, ⟨2, 331, 0, 4642191, 8400000, 1775732913358, 1774867881372, 0⟩]
private theorem pr14_13_4ok : Graded 14 13 4 :=
  ⟨3, pr14_13_4, pr14_13_4i, by decide +kernel⟩

private def pr15_13_4 : Nat → Ticket 15 13 4
  | 0 => entry 586 c450_136_64 c435_123_60
  | 1 => entry 4761 c395_123_60 c380_110_56
  | 2 => entry 7114 c450_136_64 c435_123_60
  | _ => entry 9390 c450_136_64 c435_123_60
private def pr15_13_4i : List AQInterval := [⟨0, 379, 4, 1930962, 2545209, 0, 0, 0⟩, ⟨1, 328, 3, 2545210, 3333119, 123947170135, 119842820349, 0⟩, ⟨2, 382, 3, 3333120, 4856698, 227115804313, 220848667769, 0⟩, ⟨3, 331, 0, 4856699, 8400000, 1349021672398, 1348244888773, 0⟩]
private theorem pr15_13_4ok : Graded 15 13 4 :=
  ⟨4, pr15_13_4, pr15_13_4i, by decide +kernel⟩

private def pr16_13_4 : Nat → Ticket 16 13 4
  | 0 => entry 586 c450_136_64 c434_123_60
  | 1 => entry 4234 c435_123_60 c419_110_56
  | _ => entry 9702 c432_136_64 c416_123_60
private def pr16_13_4i : List AQInterval := [⟨0, 382, 4, 2062033, 2659596, 0, 0, 0⟩, ⟨1, 361, 3, 2659597, 3564973, 143342908439, 138522153577, 0⟩, ⟨2, 371, 3, 3564974, 5529143, 39977614027, 35927195569, 0⟩, ⟨2, 317, 0, 5529144, 8400000, 0, 0, 0⟩]
private theorem pr16_13_4ok : Graded 16 13 4 :=
  ⟨3, pr16_13_4, pr16_13_4i, by decide +kernel⟩

private def pr17_13_4 : Nat → Ticket 17 13 4
  | 0 => entry 586 c450_136_64 c433_123_60
  | 1 => entry 5851 c391_123_60 c374_110_56
  | _ => entry 9702 c432_136_64 c415_123_60
private def pr17_13_4i : List AQInterval := [⟨0, 385, 4, 2193104, 2766434, 0, 0, 0⟩, ⟨1, 328, 3, 2766435, 3688147, 61294138547, 57627546077, 0⟩, ⟨2, 373, 3, 3688148, 5650373, 2801628753, 0, 0⟩, ⟨2, 317, 0, 5650374, 8400000, 0, 0, 0⟩]
private theorem pr17_13_4ok : Graded 17 13 4 :=
  ⟨3, pr17_13_4, pr17_13_4i, by decide +kernel⟩

private def pr18_13_4 : Nat → Ticket 18 13 4
  | 0 => entry 586 c450_136_64 c432_123_60
  | 1 => entry 4761 c395_123_60 c377_110_56
  | 2 => entry 7114 c450_136_64 c432_123_60
  | _ => entry 9390 c450_136_64 c432_123_60
private def pr18_13_4i : List AQInterval := [⟨0, 387, 4, 2324175, 2833256, 0, 0, 0⟩, ⟨1, 332, 3, 2833257, 3563600, 52342382686, 48995128167, 0⟩, ⟨2, 385, 3, 3563601, 5025074, 153475986194, 148235836955, 0⟩, ⟨3, 356, 1, 5025075, 8400000, 1451703572770, 1448472529605, 0⟩]
private theorem pr18_13_4ok : Graded 18 13 4 :=
  ⟨4, pr18_13_4, pr18_13_4i, by decide +kernel⟩

private def pr19_13_4 : Nat → Ticket 19 13 4
  | 0 => entry 487 c375_112_54 c356_99_50
  | 1 => entry 6088 c412_123_60 c393_110_56
  | 2 => entry 7992 c356_112_54 c337_99_50
  | _ => entry 14553 c432_136_64 c413_123_60
private def pr19_13_4i : List AQInterval := [⟨0, 322, 3, 2455246, 3153507, 0, 0, 0⟩, ⟨1, 350, 3, 3153508, 4216247, 0, 0, 0⟩, ⟨2, 304, 2, 4216248, 6737515, 144747478810, 142778834036, 0⟩, ⟨3, 317, 0, 6737516, 8400000, 0, 0, 0⟩]
private theorem pr19_13_4ok : Graded 19 13 4 :=
  ⟨4, pr19_13_4, pr19_13_4i, by decide +kernel⟩

private def pr20_13_4 : Nat → Ticket 20 13 4
  | 0 => entry 535 c412_123_60 c392_110_56
  | 1 => entry 5851 c391_123_60 c371_110_56
  | _ => entry 9702 c432_136_64 c412_123_60
private def pr20_13_4i : List AQInterval := [⟨0, 351, 3, 2586317, 3180080, 208670000584, 201929013903, 0⟩, ⟨1, 335, 3, 3180081, 4092353, 0, 0, 0⟩, ⟨2, 380, 3, 4092354, 5965585, 0, 0, 0⟩, ⟨2, 317, 0, 5965586, 8400000, 0, 0, 0⟩]
private theorem pr20_13_4ok : Graded 20 13 4 :=
  ⟨3, pr20_13_4, pr20_13_4i, by decide +kernel⟩

private def pr21_13_4 : Nat → Ticket 21 13 4
  | 0 => entry 558 c435_123_60 c414_110_56
  | 1 => entry 4234 c435_123_60 c414_110_56
  | _ => entry 9702 c432_136_64 c411_123_60
private def pr21_13_4i : List AQInterval := [⟨0, 370, 3, 2717388, 3367064, 202786399178, 196074641735, 0⟩, ⟨1, 373, 3, 3367065, 4289726, 0, 0, 0⟩, ⟨2, 383, 3, 4289727, 6102009, 0, 0, 0⟩, ⟨2, 317, 0, 6102010, 8400000, 0, 0, 0⟩]
private theorem pr21_13_4ok : Graded 21 13 4 :=
  ⟨3, pr21_13_4, pr21_13_4i, by decide +kernel⟩

private def pr22_13_4 : Nat → Ticket 22 13 4
  | 0 => entry 558 c435_123_60 c413_110_56
  | 1 => entry 4234 c435_123_60 c413_110_56
  | _ => entry 9702 c432_136_64 c410_123_60
private def pr22_13_4i : List AQInterval := [⟨0, 372, 3, 2848459, 3525290, 158175856256, 152005537204, 0⟩, ⟨1, 376, 3, 3525291, 4440298, 0, 0, 0⟩, ⟨2, 386, 3, 4440299, 6234145, 0, 0, 0⟩, ⟨2, 317, 0, 6234146, 8400000, 0, 0, 0⟩]
private theorem pr22_13_4ok : Graded 22 13 4 :=
  ⟨3, pr22_13_4, pr22_13_4i, by decide +kernel⟩

private def pr23_13_4 : Nat → Ticket 23 13 4
  | 0 => entry 560 c437_123_60 c414_110_56
  | 1 => entry 5153 c437_123_60 c414_110_56
  | 2 => entry 7440 c342_123_60 c319_110_56
  | _ => entry 9820 c342_123_60 c319_110_56
private def pr23_13_4i : List AQInterval := [⟨0, 375, 3, 2979530, 3641156, 121568877551, 116144548000, 0⟩, ⟨1, 377, 3, 3641157, 4530112, 0, 0, 0⟩, ⟨2, 296, 2, 4530113, 6616736, 212638161359, 209653660287, 0⟩, ⟨3, 251, 0, 6616737, 8400000, 0, 0, 0⟩]
private theorem pr23_13_4ok : Graded 23 13 4 :=
  ⟨4, pr23_13_4, pr23_13_4i, by decide +kernel⟩

private def pr24_13_4 : Nat → Ticket 24 13 4
  | 0 => entry 560 c437_123_60 c413_110_56
  | 1 => entry 5153 c437_123_60 c413_110_56
  | 2 => entry 7440 c342_123_60 c318_110_56
  | _ => entry 9820 c342_123_60 c318_110_56
private def pr24_13_4i : List AQInterval := [⟨0, 378, 3, 3110601, 3818304, 94876854251, 90061062626, 0⟩, ⟨1, 380, 3, 3818305, 4667049, 0, 0, 0⟩, ⟨2, 298, 2, 4667050, 6861350, 175915947990, 173201614957, 0⟩, ⟨3, 251, 0, 6861351, 8400000, 0, 0, 0⟩]
private theorem pr24_13_4ok : Graded 24 13 4 :=
  ⟨4, pr24_13_4, pr24_13_4i, by decide +kernel⟩

private def pr25_13_4 : Nat → Ticket 25 13 4
  | 0 => entry 558 c435_123_60 c410_110_56
  | 1 => entry 6468 c432_136_64 c407_123_60
  | 2 => entry 8505 c375_123_60 c350_110_56
  | _ => entry 14553 c432_136_64 c407_123_60
private def pr25_13_4i : List AQInterval := [⟨0, 379, 3, 3241672, 3963981, 62519163989, 58227237858, 0⟩, ⟨1, 378, 3, 3963982, 5111154, 54075138008, 49705100702, 0⟩, ⟨2, 328, 2, 5111155, 7915716, 163286883880, 160689368041, 0⟩, ⟨3, 317, 0, 7915717, 8400000, 0, 0, 0⟩]
private theorem pr25_13_4ok : Graded 25 13 4 :=
  ⟨4, pr25_13_4, pr25_13_4i, by decide +kernel⟩

private def pr26_13_4 : Nat → Ticket 26 13 4
  | 0 => entry 558 c435_123_60 c409_110_56
  | 1 => entry 6468 c432_136_64 c406_123_60
  | 2 => entry 8505 c375_123_60 c349_110_56
  | _ => entry 14553 c432_136_64 c406_123_60
private def pr26_13_4i : List AQInterval := [⟨0, 381, 3, 3372743, 4080018, 33930645574, 30061972311, 0⟩, ⟨1, 380, 3, 4080019, 5232657, 20078323986, 16049963911, 0⟩, ⟨2, 330, 2, 5232658, 8072074, 151719555779, 149165105893, 0⟩, ⟨3, 317, 0, 8072075, 8400000, 0, 0, 0⟩]
private theorem pr26_13_4ok : Graded 26 13 4 :=
  ⟨4, pr26_13_4, pr26_13_4i, by decide +kernel⟩

private def pr27_13_4 : Nat → Ticket 27 13 4
  | 0 => entry 558 c435_123_60 c408_110_56
  | 1 => entry 4447 c450_136_64 c423_123_60
  | 2 => entry 8505 c375_123_60 c348_110_56
  | _ => entry 14553 c432_136_64 c405_123_60
private def pr27_13_4i : List AQInterval := [⟨0, 383, 3, 3503814, 4190585, 7285068967, 3776907216, 0⟩, ⟨1, 397, 3, 4190586, 5117202, 62690183308, 57998166122, 0⟩, ⟨2, 328, 2, 5117203, 7702921, 211187006894, 208029433252, 0⟩, ⟨3, 317, 0, 7702922, 8400000, 0, 0, 0⟩]
private theorem pr27_13_4ok : Graded 27 13 4 :=
  ⟨4, pr27_13_4, pr27_13_4i, by decide +kernel⟩

private def pr28_13_4 : Nat → Ticket 28 13 4
  | 0 => entry 558 c435_123_60 c407_110_56
  | 1 => entry 6468 c432_136_64 c404_123_60
  | 2 => entry 8505 c375_123_60 c347_110_56
  | _ => entry 14553 c432_136_64 c404_123_60
private def pr28_13_4i : List AQInterval := [⟨0, 385, 3, 3634885, 4291832, 0, 0, 0⟩, ⟨1, 383, 3, 4291833, 5364939, 0, 0, 0⟩, ⟨2, 332, 2, 5364940, 8156110, 153404805533, 150714327393, 0⟩, ⟨3, 317, 0, 8156111, 8400000, 0, 0, 0⟩]
private theorem pr28_13_4ok : Graded 28 13 4 :=
  ⟨4, pr28_13_4, pr28_13_4i, by decide +kernel⟩

private def pr29_13_4 : Nat → Ticket 29 13 4
  | 0 => entry 558 c435_123_60 c406_110_56
  | 1 => entry 4447 c450_136_64 c421_123_60
  | 2 => entry 8505 c375_123_60 c346_110_56
  | _ => entry 14553 c432_136_64 c403_123_60
private def pr29_13_4i : List AQInterval := [⟨0, 388, 3, 3765956, 4428878, 0, 0, 0⟩, ⟨1, 401, 3, 4428879, 5351686, 0, 0, 0⟩, ⟨2, 331, 2, 5351687, 8028408, 158533984670, 155871194823, 0⟩, ⟨3, 317, 0, 8028409, 8400000, 0, 0, 0⟩]
private theorem pr29_13_4ok : Graded 29 13 4 :=
  ⟨4, pr29_13_4, pr29_13_4i, by decide +kernel⟩

private def pr30_13_4 : Nat → Ticket 30 13 4
  | 0 => entry 578 c450_128_63 c420_115_59
  | 1 => entry 5311 c450_128_63 c420_115_59
  | 2 => entry 5872 c356_128_63 c326_115_59
  | _ => entry 10231 c356_128_63 c326_115_59
private def pr30_13_4i : List AQInterval := [⟨0, 401, 3, 3897027, 4574988, 51699500023, 47288480347, 0⟩, ⟨1, 402, 3, 4574989, 5311096, 0, 0, 0⟩, ⟨2, 317, 2, 5311097, 7247780, 179754449400, 176960921957, 0⟩, ⟨3, 262, 0, 7247781, 8400000, 1057883974232, 1057506488084, 0⟩]
private theorem pr30_13_4ok : Graded 30 13 4 :=
  ⟨4, pr30_13_4, pr30_13_4i, by decide +kernel⟩

private def pr31_13_4 : Nat → Ticket 31 13 4
  | 0 => entry 574 c439_135_66 c408_122_62
  | 1 => entry 4081 c450_135_66 c419_122_62
  | 2 => entry 7109 c450_135_66 c419_122_62
  | _ => entry 6197 c375_135_66 c344_122_62
private def pr31_13_4i : List AQInterval := [⟨0, 395, 3, 4028098, 4666780, 141478058358, 134399546129, 0⟩, ⟨1, 405, 3, 4666781, 5441065, 0, 0, 0⟩, ⟨2, 417, 3, 5441066, 6457209, 0, 0, 0⟩, ⟨3, 348, 2, 6457210, 8400000, 0, 0, 0⟩]
private theorem pr31_13_4ok : Graded 31 13 4 :=
  ⟨4, pr31_13_4, pr31_13_4i, by decide +kernel⟩

private def pr32_13_4 : Nat → Ticket 32 13 4
  | 0 => entry 586 c450_136_64 c418_123_60
  | 1 => entry 4084 c450_136_64 c418_123_60
  | 2 => entry 7114 c450_136_64 c418_123_60
  | _ => entry 9390 c450_136_64 c418_123_60
private def pr32_13_4i : List AQInterval := [⟨0, 405, 3, 4159169, 4681757, 233232758538, 219489044572, 0⟩, ⟨1, 405, 3, 4681758, 5454888, 0, 0, 0⟩, ⟨2, 417, 3, 5454889, 6512384, 0, 0, 0⟩, ⟨3, 400, 2, 6512385, 8400000, 432148452562, 427028615145, 0⟩]
private theorem pr32_13_4ok : Graded 32 13 4 :=
  ⟨4, pr32_13_4, pr32_13_4i, by decide +kernel⟩

private def pr33_13_4 : Nat → Ticket 33 13 4
  | 0 => entry 586 c450_136_64 c417_123_60
  | 1 => entry 4084 c450_136_64 c417_123_60
  | 2 => entry 7114 c450_136_64 c417_123_60
  | _ => entry 9390 c450_136_64 c417_123_60
private def pr33_13_4i : List AQInterval := [⟨0, 407, 3, 4290240, 4895260, 154666002389, 148101117327, 0⟩, ⟨1, 409, 3, 4895261, 5656329, 0, 0, 0⟩, ⟨2, 421, 3, 5656330, 6651708, 0, 0, 0⟩, ⟨3, 402, 2, 6651709, 8400000, 416388091293, 411435484439, 0⟩]
private theorem pr33_13_4ok : Graded 33 13 4 :=
  ⟨4, pr33_13_4, pr33_13_4i, by decide +kernel⟩

private def pr34_13_4 : Nat → Ticket 34 13 4
  | 0 => entry 586 c450_136_64 c416_123_60
  | 1 => entry 5328 c356_112_54 c322_99_50
  | _ => entry 9702 c432_136_64 c398_123_60
private def pr34_13_4i : List AQInterval := [⟨0, 410, 3, 4421311, 5082354, 115506717157, 109791690242, 0⟩, ⟨1, 313, 2, 5082355, 6263589, 139928761127, 133617457889, 0⟩, ⟨2, 381, 2, 6263590, 8400000, 394624268689, 388634823646, 0⟩]
private theorem pr34_13_4ok : Graded 34 13 4 :=
  ⟨3, pr34_13_4, pr34_13_4i, by decide +kernel⟩

private def pr35_13_4 : Nat → Ticket 35 13 4
  | 0 => entry 586 c450_136_64 c415_123_60
  | 1 => entry 5541 c345_112_54 c310_99_50
  | _ => entry 9390 c450_136_64 c415_123_60
private def pr35_13_4i : List AQInterval := [⟨0, 412, 3, 4552382, 5219143, 70413795036, 65385249424, 0⟩, ⟨1, 306, 2, 5219144, 6618424, 47478277467, 45700653389, 0⟩, ⟨2, 399, 2, 6618425, 8400000, 417434394811, 410493791601, 0⟩]
private theorem pr35_13_4ok : Graded 35 13 4 :=
  ⟨3, pr35_13_4, pr35_13_4i, by decide +kernel⟩

private def pr36_13_4 : Nat → Ticket 36 13 4
  | 0 => entry 586 c450_136_64 c414_123_60
  | 1 => entry 5541 c345_112_54 c309_99_50
  | _ => entry 9390 c450_136_64 c414_123_60
private def pr36_13_4i : List AQInterval := [⟨0, 414, 3, 4683453, 5346253, 29729633312, 25262947997, 0⟩, ⟨1, 307, 2, 5346254, 6744494, 20855815529, 19267934791, 0⟩, ⟨2, 401, 2, 6744495, 8400000, 408111365463, 401671555599, 0⟩]
private theorem pr36_13_4ok : Graded 36 13 4 :=
  ⟨3, pr36_13_4, pr36_13_4i, by decide +kernel⟩

private def pr37_13_4 : Nat → Ticket 37 13 4
  | 0 => entry 586 c450_136_64 c413_123_60
  | 1 => entry 4084 c450_136_64 c413_123_60
  | 2 => entry 6235 c378_136_64 c341_123_60
  | _ => entry 10863 c378_136_64 c341_123_60
private def pr37_13_4i : List AQInterval := [⟨0, 416, 3, 4814524, 5460697, 0, 0, 0⟩, ⟨1, 418, 3, 5460698, 5995811, 0, 0, 0⟩, ⟨2, 340, 2, 5995812, 8002862, 232031753877, 228074404969, 0⟩, ⟨3, 322, 1, 8002863, 8400000, 581434548485, 580075789035, 0⟩]
private theorem pr37_13_4ok : Graded 37 13 4 :=
  ⟨4, pr37_13_4, pr37_13_4i, by decide +kernel⟩

private def pr38_13_4 : Nat → Ticket 38 13 4
  | 0 => entry 586 c450_136_64 c412_123_60
  | 1 => entry 4084 c450_136_64 c412_123_60
  | 2 => entry 5390 c450_136_64 c412_123_60
  | _ => entry 9390 c450_136_64 c412_123_60
private def pr38_13_4i : List AQInterval := [⟨0, 418, 3, 4945595, 5550811, 0, 0, 0⟩, ⟨1, 420, 3, 5550812, 6048379, 0, 0, 0⟩, ⟨2, 429, 3, 6048380, 6508063, 0, 0, 0⟩, ⟨3, 393, 2, 6508064, 8400000, 447594133796, 438953782571, 0⟩]
private theorem pr38_13_4ok : Graded 38 13 4 :=
  ⟨4, pr38_13_4, pr38_13_4i, by decide +kernel⟩

private def pr39_13_4 : Nat → Ticket 39 13 4
  | 0 => entry 586 c450_136_64 c411_123_60
  | 1 => entry 4084 c450_136_64 c411_123_60
  | 2 => entry 5390 c450_136_64 c411_123_60
  | _ => entry 12394 c450_136_64 c411_123_60
private def pr39_13_4i : List AQInterval := [⟨0, 421, 3, 5076666, 5671132, 0, 0, 0⟩, ⟨1, 422, 3, 5671133, 6090376, 0, 0, 0⟩, ⟨2, 429, 3, 6090377, 6441443, 0, 0, 0⟩, ⟨3, 389, 2, 6441444, 8400000, 439312916796, 429263122531, 0⟩]
private theorem pr39_13_4ok : Graded 39 13 4 :=
  ⟨4, pr39_13_4, pr39_13_4i, by decide +kernel⟩

private def pr40_13_4 : Nat → Ticket 40 13 4
  | 0 => entry 586 c450_136_64 c410_123_60
  | 1 => entry 4084 c450_136_64 c410_123_60
  | 2 => entry 5390 c450_136_64 c410_123_60
  | _ => entry 6235 c378_136_64 c338_123_60
private def pr40_13_4i : List AQInterval := [⟨0, 423, 3, 5207737, 5740780, 0, 0, 0⟩, ⟨1, 422, 3, 5740781, 6047866, 0, 0, 0⟩, ⟨2, 427, 3, 6047867, 6320133, 0, 0, 0⟩, ⟨3, 344, 2, 6320134, 8400000, 128698083116, 125677117674, 0⟩]
private theorem pr40_13_4ok : Graded 40 13 4 :=
  ⟨4, pr40_13_4, pr40_13_4i, by decide +kernel⟩

private def pr41_13_4 : Nat → Ticket 41 13 4
  | 0 => entry 423 c311_112_54 c270_99_50
  | 1 => entry 4373 c364_112_54 c323_99_50
  | _ => entry 9142 c321_112_54 c280_99_50
private def pr41_13_4i : List AQInterval := [⟨0, 292, 2, 5338808, 5918285, 44785367552, 42819384474, 0⟩, ⟨1, 329, 2, 5918286, 7121117, 12804865704, 11060277585, 0⟩, ⟨2, 310, 2, 7121118, 8400000, 0, 0, 0⟩]
private theorem pr41_13_4ok : Graded 41 13 4 :=
  ⟨3, pr41_13_4, pr41_13_4i, by decide +kernel⟩

private def pr42_13_4 : Nat → Ticket 42 13 4
  | 0 => entry 433 c321_112_54 c279_99_50
  | 1 => entry 5772 c364_112_54 c322_99_50
  | _ => entry 8931 c311_112_54 c269_99_50
private def pr42_13_4i : List AQInterval := [⟨0, 302, 2, 5469879, 6204670, 44970474352, 42940671663, 0⟩, ⟨1, 331, 2, 6204671, 7596519, 0, 0, 0⟩, ⟨2, 267, 1, 7596520, 8400000, 300842549339, 295991080240, 0⟩]
private theorem pr42_13_4ok : Graded 42 13 4 :=
  ⟨3, pr42_13_4, pr42_13_4i, by decide +kernel⟩

private def pr43_13_4 : Nat → Ticket 43 13 4
  | 0 => entry 433 c321_112_54 c278_99_50
  | 1 => entry 5772 c364_112_54 c321_99_50
  | _ => entry 8931 c311_112_54 c268_99_50
private def pr43_13_4i : List AQInterval := [⟨0, 303, 2, 5600950, 6388809, 11844880076, 10181104299, 0⟩, ⟨1, 333, 2, 6388810, 7712792, 0, 0, 0⟩, ⟨2, 268, 1, 7712793, 8400000, 293722713542, 290458828449, 0⟩]
private theorem pr43_13_4ok : Graded 43 13 4 :=
  ⟨3, pr43_13_4, pr43_13_4i, by decide +kernel⟩

private def pr44_13_4 : Nat → Ticket 44 13 4
  | 0 => entry 457 c345_112_54 c301_99_50
  | 1 => entry 4761 c395_123_60 c351_110_56
  | _ => entry 5390 c450_136_64 c406_123_60
private def pr44_13_4i : List AQInterval := [⟨0, 321, 2, 5732021, 6386588, 66907828038, 63819912545, 0⟩, ⟨1, 356, 2, 6386589, 7659008, 137483429171, 134282126508, 0⟩, ⟨2, 415, 2, 7659009, 8400000, 302970933220, 297008607802, 0⟩]
private theorem pr44_13_4ok : Graded 44 13 4 :=
  ⟨3, pr44_13_4, pr44_13_4i, by decide +kernel⟩

private def pr45_13_4 : Nat → Ticket 45 13 4
  | 0 => entry 457 c345_112_54 c300_99_50
  | 1 => entry 4761 c395_123_60 c350_110_56
  | _ => entry 7114 c450_136_64 c405_123_60
private def pr45_13_4i : List AQInterval := [⟨0, 323, 2, 5863092, 6612758, 40502453167, 38139175129, 0⟩, ⟨1, 360, 2, 6612759, 8099803, 87952958309, 85227867378, 0⟩, ⟨2, 421, 2, 8099804, 8400000, 137382007663, 133850115773, 0⟩]
private theorem pr45_13_4ok : Graded 45 13 4 :=
  ⟨3, pr45_13_4, pr45_13_4i, by decide +kernel⟩

private def pr46_13_4 : Nat → Ticket 46 13 4
  | 0 => entry 465 c342_123_60 c296_110_56
  | _ => entry 4623 c380_123_60 c334_110_56
private def pr46_13_4i : List AQInterval := [⟨0, 322, 2, 5994163, 6832763, 89468122534, 86575983151, 0⟩, ⟨1, 352, 2, 6832764, 8400000, 0, 0, 0⟩]
private theorem pr46_13_4ok : Graded 46 13 4 :=
  ⟨2, pr46_13_4, pr46_13_4i, by decide +kernel⟩

private def pr47_13_4 : Nat → Ticket 47 13 4
  | 0 => entry 457 c345_112_54 c298_99_50
  | _ => entry 4761 c395_123_60 c348_110_56
private def pr47_13_4i : List AQInterval := [⟨0, 326, 2, 6125234, 6917035, 0, 0, 0⟩, ⟨1, 363, 2, 6917036, 8400000, 10161995544, 8111445027, 0⟩]
private theorem pr47_13_4ok : Graded 47 13 4 :=
  ⟨2, pr47_13_4, pr47_13_4i, by decide +kernel⟩

private def pr48_13_4 : Nat → Ticket 48 13 4
  | 0 => entry 457 c345_112_54 c297_99_50
  | _ => entry 4761 c395_123_60 c347_110_56
private def pr48_13_4i : List AQInterval := [⟨0, 327, 2, 6256305, 6975290, 0, 0, 0⟩, ⟨1, 364, 2, 6975291, 8400000, 11835725198, 9774361524, 0⟩]
private theorem pr48_13_4ok : Graded 48 13 4 :=
  ⟨2, pr48_13_4, pr48_13_4i, by decide +kernel⟩

private def pr49_13_4 : Nat → Ticket 49 13 4
  | 0 => entry 457 c345_112_54 c296_99_50
  | _ => entry 4761 c395_123_60 c346_110_56
private def pr49_13_4i : List AQInterval := [⟨0, 329, 2, 6387376, 7076358, 0, 0, 0⟩, ⟨1, 365, 2, 7076359, 8400000, 0, 0, 0⟩]
private theorem pr49_13_4ok : Graded 49 13 4 :=
  ⟨2, pr49_13_4, pr49_13_4i, by decide +kernel⟩

private def pr50_13_4 : Nat → Ticket 50 13 4
  | 0 => entry 2695 c375_135_66 c325_122_62
  | _ => entry 2042 c375_135_66 c325_122_62
private def pr50_13_4i : List AQInterval := [⟨0, 343, 2, 6518447, 7131261, 205608558458, 197505271342, 0⟩, ⟨1, 355, 2, 7131262, 8400000, 0, 0, 0⟩]
private theorem pr50_13_4ok : Graded 50 13 4 :=
  ⟨2, pr50_13_4, pr50_13_4i, by decide +kernel⟩

private def pr51_13_4 : Nat → Ticket 51 13 4
  | 0 => entry 2712 c378_136_64 c327_123_60
  | _ => entry 2055 c378_136_64 c327_123_60
private def pr51_13_4i : List AQInterval := [⟨0, 347, 2, 6649518, 7428252, 181738200590, 175337364379, 0⟩, ⟨1, 361, 2, 7428253, 8400000, 0, 0, 0⟩]
private theorem pr51_13_4ok : Graded 51 13 4 :=
  ⟨2, pr51_13_4, pr51_13_4i, by decide +kernel⟩

private def pr52_13_4 : Nat → Ticket 52 13 4
  | _ => entry 2601 c391_123_60 c339_110_56
private def pr52_13_4i : List AQInterval := [⟨0, 359, 2, 6780589, 7397222, 122718201058, 118262672112, 0⟩, ⟨0, 369, 2, 7397223, 8400000, 0, 0, 0⟩]
private theorem pr52_13_4ok : Graded 52 13 4 :=
  ⟨1, pr52_13_4, pr52_13_4i, by decide +kernel⟩

private def pr53_13_4 : Nat → Ticket 53 13 4
  | _ => entry 2733 c395_123_60 c342_110_56
private def pr53_13_4i : List AQInterval := [⟨0, 362, 2, 6911660, 7377853, 123020086880, 113897329711, 0⟩, ⟨0, 370, 2, 7377854, 8400000, 0, 0, 0⟩]
private theorem pr53_13_4ok : Graded 53 13 4 :=
  ⟨1, pr53_13_4, pr53_13_4i, by decide +kernel⟩

private def pr54_13_4 : Nat → Ticket 54 13 4
  | _ => entry 2733 c395_123_60 c341_110_56
private def pr54_13_4i : List AQInterval := [⟨0, 364, 2, 7042731, 7695049, 69273087349, 66358143218, 0⟩, ⟨0, 375, 2, 7695050, 8400000, 0, 0, 0⟩]
private theorem pr54_13_4ok : Graded 54 13 4 :=
  ⟨1, pr54_13_4, pr54_13_4i, by decide +kernel⟩

private def pr55_13_4 : Nat → Ticket 55 13 4
  | _ => entry 514 c378_136_64 c323_123_60
private def pr55_13_4i : List AQInterval := [⟨0, 361, 2, 7173802, 8400000, 38223173706, 35678386314, 0⟩]
private theorem pr55_13_4ok : Graded 55 13 4 :=
  ⟨1, pr55_13_4, pr55_13_4i, by decide +kernel⟩

private def pr56_13_4 : Nat → Ticket 56 13 4
  | _ => entry 530 c394_136_64 c338_123_60
private def pr56_13_4i : List AQInterval := [⟨0, 374, 2, 7304873, 8400000, 115521715412, 112238963361, 0⟩]
private theorem pr56_13_4ok : Graded 56 13 4 :=
  ⟨1, pr56_13_4, pr56_13_4i, by decide +kernel⟩

private def pr57_13_4 : Nat → Ticket 57 13 4
  | _ => entry 498 c375_123_60 c318_110_56
private def pr57_13_4i : List AQInterval := [⟨0, 364, 2, 7435944, 8400000, 0, 0, 0⟩]
private theorem pr57_13_4ok : Graded 57 13 4 :=
  ⟨1, pr57_13_4, pr57_13_4i, by decide +kernel⟩

private def pr58_13_4 : Nat → Ticket 58 13 4
  | _ => entry 514 c378_136_64 c320_123_60
private def pr58_13_4i : List AQInterval := [⟨0, 362, 2, 7567015, 8400000, 0, 0, 0⟩]
private theorem pr58_13_4ok : Graded 58 13 4 :=
  ⟨1, pr58_13_4, pr58_13_4i, by decide +kernel⟩

private def pr59_13_4 : Nat → Ticket 59 13 4
  | _ => entry 518 c395_123_60 c336_110_56
private def pr59_13_4i : List AQInterval := [⟨0, 378, 2, 7698086, 8400000, 0, 0, 0⟩]
private theorem pr59_13_4ok : Graded 59 13 4 :=
  ⟨1, pr59_13_4, pr59_13_4i, by decide +kernel⟩

private def pr60_13_4 : Nat → Ticket 60 13 4
  | _ => entry 518 c395_123_60 c335_110_56
private def pr60_13_4i : List AQInterval := [⟨0, 378, 2, 7829157, 8400000, 0, 0, 0⟩]
private theorem pr60_13_4ok : Graded 60 13 4 :=
  ⟨1, pr60_13_4, pr60_13_4i, by decide +kernel⟩

theorem group_13_4 (d : Nat) (h1 : 9 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 13 4) : Graded d 13 4 := by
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
  | 9 => exact pr9_13_4ok
  | 10 => exact pr10_13_4ok
  | 11 => exact pr11_13_4ok
  | 12 => exact pr12_13_4ok
  | 13 => exact pr13_13_4ok
  | 14 => exact pr14_13_4ok
  | 15 => exact pr15_13_4ok
  | 16 => exact pr16_13_4ok
  | 17 => exact pr17_13_4ok
  | 18 => exact pr18_13_4ok
  | 19 => exact pr19_13_4ok
  | 20 => exact pr20_13_4ok
  | 21 => exact pr21_13_4ok
  | 22 => exact pr22_13_4ok
  | 23 => exact pr23_13_4ok
  | 24 => exact pr24_13_4ok
  | 25 => exact pr25_13_4ok
  | 26 => exact pr26_13_4ok
  | 27 => exact pr27_13_4ok
  | 28 => exact pr28_13_4ok
  | 29 => exact pr29_13_4ok
  | 30 => exact pr30_13_4ok
  | 31 => exact pr31_13_4ok
  | 32 => exact pr32_13_4ok
  | 33 => exact pr33_13_4ok
  | 34 => exact pr34_13_4ok
  | 35 => exact pr35_13_4ok
  | 36 => exact pr36_13_4ok
  | 37 => exact pr37_13_4ok
  | 38 => exact pr38_13_4ok
  | 39 => exact pr39_13_4ok
  | 40 => exact pr40_13_4ok
  | 41 => exact pr41_13_4ok
  | 42 => exact pr42_13_4ok
  | 43 => exact pr43_13_4ok
  | 44 => exact pr44_13_4ok
  | 45 => exact pr45_13_4ok
  | 46 => exact pr46_13_4ok
  | 47 => exact pr47_13_4ok
  | 48 => exact pr48_13_4ok
  | 49 => exact pr49_13_4ok
  | 50 => exact pr50_13_4ok
  | 51 => exact pr51_13_4ok
  | 52 => exact pr52_13_4ok
  | 53 => exact pr53_13_4ok
  | 54 => exact pr54_13_4ok
  | 55 => exact pr55_13_4ok
  | 56 => exact pr56_13_4ok
  | 57 => exact pr57_13_4ok
  | 58 => exact pr58_13_4ok
  | 59 => exact pr59_13_4ok
  | 60 => exact pr60_13_4ok
  | _ + 61 => omega

end
end Koala7049
