import ProximityPrize.SubmissionLower.Bundle7049R15
import ProximityPrize.SubmissionLower.Bundle7049R17
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R21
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
private def pr8_14_6 : Nat → Ticket 8 14 6
  | 0 => entry 586 c450_136_64 c442_122_58
  | 1 => entry 4761 c395_123_60 c387_109_54
  | _ => entry 7114 c450_136_64 c442_122_58
private def pr8_14_6i : List AQInterval := [⟨0, 359, 4, 1009878, 1669319, 3832738708, 0, 0⟩, ⟨1, 314, 3, 1669320, 2407130, 215816706078, 213670783838, 0⟩, ⟨2, 368, 3, 2407131, 3875929, 353436384431, 350427374401, 0⟩, ⟨2, 331, 0, 3875930, 8400000, 0, 0, 0⟩]
private theorem pr8_14_6ok : Graded 8 14 6 :=
  ⟨3, pr8_14_6, pr8_14_6i, by decide +kernel⟩

private def pr9_14_6 : Nat → Ticket 9 14 6
  | 0 => entry 586 c450_136_64 c441_122_58
  | 1 => entry 4234 c435_123_60 c426_109_54
  | _ => entry 9702 c432_136_64 c423_122_58
private def pr9_14_6i : List AQInterval := [⟨0, 362, 4, 1140949, 1796348, 0, 0, 0⟩, ⟨1, 347, 3, 1796349, 2747279, 162579524704, 160226885184, 0⟩, ⟨2, 360, 3, 2747280, 4730287, 157155269067, 154440418877, 0⟩, ⟨2, 317, 0, 4730288, 8400000, 0, 0, 0⟩]
private theorem pr9_14_6ok : Graded 9 14 6 :=
  ⟨3, pr9_14_6, pr9_14_6i, by decide +kernel⟩

private def pr10_14_6 : Nat → Ticket 10 14 6
  | 0 => entry 586 c450_136_64 c440_122_58
  | 1 => entry 4234 c435_123_60 c425_109_54
  | _ => entry 9702 c432_136_64 c422_122_58
private def pr10_14_6i : List AQInterval := [⟨0, 365, 4, 1272020, 1914747, 0, 0, 0⟩, ⟨1, 349, 3, 1914748, 2871206, 132198736416, 129865784256, 0⟩, ⟨2, 361, 3, 2871207, 4856094, 71944340187, 69315286617, 0⟩, ⟨2, 317, 0, 4856095, 8400000, 0, 0, 0⟩]
private theorem pr10_14_6ok : Graded 10 14 6 :=
  ⟨3, pr10_14_6, pr10_14_6i, by decide +kernel⟩

private def pr11_14_6 : Nat → Ticket 11 14 6
  | 0 => entry 558 c435_123_60 c424_109_54
  | 1 => entry 6088 c412_123_60 c401_109_54
  | 2 => entry 9702 c432_136_64 c421_122_58
  | _ => entry 14553 c432_136_64 c421_122_58
private def pr11_14_6i : List AQInterval := [⟨2, 348, 4, 1403091, 2076761, 0, 0, 0⟩, ⟨1, 333, 3, 2076762, 3171660, 76099758945, 73963680385, 0⟩, ⟨2, 367, 3, 3171661, 5226606, 0, 0, 0⟩, ⟨3, 317, 0, 5226607, 8400000, 0, 0, 0⟩]
private theorem pr11_14_6ok : Graded 11 14 6 :=
  ⟨4, pr11_14_6, pr11_14_6i, by decide +kernel⟩

private def pr12_14_6 : Nat → Ticket 12 14 6
  | 0 => entry 573 c450_123_60 c438_109_54
  | 1 => entry 5270 c450_123_60 c438_109_54
  | 2 => entry 9181 c450_123_60 c438_109_54
  | _ => entry 9820 c342_123_60 c330_109_54
private def pr12_14_6i : List AQInterval := [⟨0, 362, 3, 1534162, 2307528, 283773443637, 281155024757, 0⟩, ⟨1, 365, 3, 2307529, 3386718, 55344254432, 52971927552, 0⟩, ⟨2, 383, 3, 3386719, 5005730, 0, 0, 0⟩, ⟨3, 251, 0, 5005731, 8400000, 0, 0, 0⟩]
private theorem pr12_14_6ok : Graded 12 14 6 :=
  ⟨4, pr12_14_6, pr12_14_6i, by decide +kernel⟩

private def pr13_14_6 : Nat → Ticket 13 14 6
  | 0 => entry 558 c435_123_60 c422_109_54
  | 1 => entry 6351 c435_123_60 c422_109_54
  | 2 => entry 9132 c412_123_60 c399_109_54
  | _ => entry 14553 c432_136_64 c419_122_58
private def pr13_14_6i : List AQInterval := [⟨0, 353, 3, 1665233, 2437195, 237826384244, 235335933204, 0⟩, ⟨1, 356, 3, 2437196, 3647860, 9246794976, 7002435936, 0⟩, ⟨3, 338, 2, 3647861, 6525798, 685234341026, 683276339591, 0⟩, ⟨3, 317, 0, 6525799, 8400000, 0, 0, 0⟩]
private theorem pr13_14_6ok : Graded 13 14 6 :=
  ⟨4, pr13_14_6, pr13_14_6i, by decide +kernel⟩

private def pr14_14_6 : Nat → Ticket 14 14 6
  | 0 => entry 535 c412_123_60 c398_109_54
  | 1 => entry 6088 c412_123_60 c398_109_54
  | _ => entry 10144 c450_144_69 c436_130_63
private def pr14_14_6i : List AQInterval := [⟨0, 339, 3, 1796304, 2545368, 185454483720, 183141219719, 0⟩, ⟨1, 341, 3, 2545369, 3626567, 0, 0, 0⟩, ⟨2, 387, 3, 3626568, 5786885, 56534835595, 53467902859, 0⟩, ⟨2, 331, 0, 5786886, 8400000, 0, 0, 0⟩]
private theorem pr14_14_6ok : Graded 14 14 6 :=
  ⟨3, pr14_14_6, pr14_14_6i, by decide +kernel⟩

private def pr15_14_6 : Nat → Ticket 15 14 6
  | 0 => entry 518 c395_123_60 c380_109_54
  | 1 => entry 4761 c395_123_60 c380_109_54
  | 2 => entry 7114 c450_136_64 c435_122_58
  | _ => entry 9390 c450_136_64 c435_122_58
private def pr15_14_6i : List AQInterval := [⟨0, 328, 3, 1927375, 2561101, 171472113426, 169267239368, 0⟩, ⟨1, 329, 3, 2561102, 3352870, 0, 0, 0⟩, ⟨2, 383, 3, 3352871, 4896577, 41391762425, 38591115615, 0⟩, ⟨3, 331, 0, 4896578, 8400000, 2189976750000, 2189232157905, 0⟩]
private theorem pr15_14_6ok : Graded 15 14 6 :=
  ⟨4, pr15_14_6, pr15_14_6i, by decide +kernel⟩

private def pr16_14_6 : Nat → Ticket 16 14 6
  | 0 => entry 535 c412_123_60 c396_109_54
  | 1 => entry 6468 c432_136_64 c416_122_58
  | _ => entry 10144 c450_144_69 c434_130_63
private def pr16_14_6i : List AQInterval := [⟨0, 343, 3, 2058446, 2822281, 124298106974, 122024216894, 0⟩, ⟨1, 361, 3, 2822282, 3874867, 293046227477, 290172043903, 0⟩, ⟨2, 391, 3, 3874868, 5960886, 0, 0, 0⟩, ⟨2, 331, 0, 5960887, 8400000, 0, 0, 0⟩]
private theorem pr16_14_6ok : Graded 16 14 6 :=
  ⟨3, pr16_14_6, pr16_14_6i, by decide +kernel⟩

private def pr17_14_6 : Nat → Ticket 17 14 6
  | 0 => entry 535 c412_123_60 c395_109_54
  | 1 => entry 6468 c432_136_64 c415_122_58
  | _ => entry 10144 c450_144_69 c433_130_63
private def pr17_14_6i : List AQInterval := [⟨0, 345, 3, 2189517, 2948509, 93762218620, 91508015900, 0⟩, ⟨1, 362, 3, 2948510, 4033228, 206728448122, 203940057972, 0⟩, ⟨2, 394, 3, 4033229, 6101149, 0, 0, 0⟩, ⟨2, 331, 0, 6101150, 8400000, 0, 0, 0⟩]
private theorem pr17_14_6ok : Graded 17 14 6 :=
  ⟨3, pr17_14_6, pr17_14_6i, by decide +kernel⟩

private def pr18_14_6 : Nat → Ticket 18 14 6
  | 0 => entry 518 c395_123_60 c377_109_54
  | 1 => entry 4084 c450_136_64 c432_122_58
  | 2 => entry 7211 c450_144_69 c432_130_63
  | _ => entry 12394 c450_136_64 c432_122_58
private def pr18_14_6i : List AQInterval := [⟨0, 334, 3, 2320588, 2962337, 79356848048, 77210956170, 0⟩, ⟨1, 377, 3, 2962338, 3734844, 245289384431, 242317144381, 0⟩, ⟨2, 389, 3, 3734845, 5269290, 63455553725, 60360803005, 0⟩, ⟨3, 326, 0, 5269291, 8400000, 2126891000000, 2126167857060, 0⟩]
private theorem pr18_14_6ok : Graded 18 14 6 :=
  ⟨4, pr18_14_6, pr18_14_6i, by decide +kernel⟩

private def pr19_14_6 : Nat → Ticket 19 14 6
  | 0 => entry 558 c435_123_60 c416_109_54
  | 1 => entry 6468 c432_136_64 c413_122_58
  | 2 => entry 9132 c412_123_60 c393_109_54
  | _ => entry 14553 c432_136_64 c413_122_58
private def pr19_14_6i : List AQInterval := [⟨0, 367, 3, 2451659, 3310812, 58225331018, 55833316778, 0⟩, ⟨1, 369, 3, 3310813, 4535619, 93103626470, 90376519620, 0⟩, ⟨3, 348, 2, 4535620, 7533172, 477036128985, 475179244995, 0⟩, ⟨3, 317, 0, 7533173, 8400000, 0, 0, 0⟩]
private theorem pr19_14_6ok : Graded 19 14 6 :=
  ⟨4, pr19_14_6, pr19_14_6i, by decide +kernel⟩

private def pr20_14_6 : Nat → Ticket 20 14 6
  | 0 => entry 578 c450_128_63 c430_114_57
  | 1 => entry 5311 c450_128_63 c430_114_57
  | 2 => entry 7751 c356_128_63 c336_114_57
  | _ => entry 10231 c356_128_63 c336_114_57
private def pr20_14_6i : List AQInterval := [⟨0, 380, 3, 2582730, 3398023, 154495054649, 151769588945, 0⟩, ⟨1, 384, 3, 3398024, 4409942, 0, 0, 0⟩, ⟨3, 306, 2, 4409943, 6609512, 339251418457, 337832469563, 0⟩, ⟨3, 262, 0, 6609513, 8400000, 0, 0, 0⟩]
private theorem pr20_14_6ok : Graded 20 14 6 :=
  ⟨4, pr20_14_6, pr20_14_6i, by decide +kernel⟩

private def pr21_14_6 : Nat → Ticket 21 14 6
  | 0 => entry 573 c450_123_60 c429_109_54
  | 1 => entry 5270 c450_123_60 c429_109_54
  | 2 => entry 7788 c363_123_60 c342_109_54
  | 3 => entry 12962 c342_123_60 c321_109_54
  | _ => entry 8288 c363_123_60 c342_109_54
private def pr21_14_6i : List AQInterval := [⟨0, 382, 3, 2713801, 3547700, 13156925600, 10696005600, 0⟩, ⟨1, 386, 3, 3547701, 4356644, 0, 0, 0⟩, ⟨4, 310, 2, 4356645, 6555501, 266833904968, 265508700347, 0⟩, ⟨3, 251, 0, 6555502, 8400000, 0, 0, 0⟩]
private theorem pr21_14_6ok : Graded 21 14 6 :=
  ⟨5, pr21_14_6, pr21_14_6i, by decide +kernel⟩

private def pr22_14_6 : Nat → Ticket 22 14 6
  | 0 => entry 573 c450_123_60 c428_109_54
  | 1 => entry 5270 c450_123_60 c428_109_54
  | 2 => entry 7619 c353_123_60 c331_109_54
  | _ => entry 9820 c342_123_60 c320_109_54
private def pr22_14_6i : List AQInterval := [⟨0, 384, 3, 2844872, 3650198, 0, 0, 0⟩, ⟨1, 388, 3, 3650199, 4420449, 0, 0, 0⟩, ⟨3, 295, 2, 4420450, 6577676, 247921208085, 246684824299, 0⟩, ⟨3, 251, 0, 6577677, 8400000, 0, 0, 0⟩]
private theorem pr22_14_6ok : Graded 22 14 6 :=
  ⟨4, pr22_14_6, pr22_14_6i, by decide +kernel⟩

private def pr23_14_6 : Nat → Ticket 23 14 6
  | 0 => entry 573 c450_123_60 c427_109_54
  | 1 => entry 5270 c450_123_60 c427_109_54
  | 2 => entry 7619 c353_123_60 c330_109_54
  | _ => entry 9820 c342_123_60 c319_109_54
private def pr23_14_6i : List AQInterval := [⟨0, 386, 3, 2975943, 3747215, 0, 0, 0⟩, ⟨1, 389, 3, 3747216, 4435308, 0, 0, 0⟩, ⟨3, 295, 2, 4435309, 6459708, 247737908085, 246501586621, 0⟩, ⟨3, 251, 0, 6459709, 8400000, 0, 0, 0⟩]
private theorem pr23_14_6ok : Graded 23 14 6 :=
  ⟨4, pr23_14_6, pr23_14_6i, by decide +kernel⟩

private def pr24_14_6 : Nat → Ticket 24 14 6
  | 0 => entry 586 c450_136_64 c426_122_58
  | 1 => entry 4084 c450_136_64 c426_122_58
  | _ => entry 7114 c450_136_64 c426_122_58
private def pr24_14_6i : List AQInterval := [⟨1, 386, 3, 3107014, 3733720, 314546065030, 311414927051, 0⟩, ⟨1, 390, 3, 3733721, 4564879, 15753205496, 12915788706, 0⟩, ⟨2, 404, 3, 4564880, 5790933, 0, 0, 0⟩, ⟨2, 396, 2, 5790934, 8400000, 559941400084, 557753586274, 0⟩]
private theorem pr24_14_6ok : Graded 24 14 6 :=
  ⟨3, pr24_14_6, pr24_14_6i, by decide +kernel⟩

private def pr25_14_6 : Nat → Ticket 25 14 6
  | 0 => entry 586 c450_136_64 c425_122_58
  | 1 => entry 5390 c450_136_64 c425_122_58
  | _ => entry 7114 c450_136_64 c425_122_58
private def pr25_14_6i : List AQInterval := [⟨0, 391, 3, 3238085, 3928077, 239848979055, 236754444065, 0⟩, ⟨1, 392, 3, 3928078, 4874353, 0, 0, 0⟩, ⟨2, 410, 3, 4874354, 6030591, 0, 0, 0⟩, ⟨2, 399, 2, 6030592, 8400000, 537921890714, 535734076904, 0⟩]
private theorem pr25_14_6ok : Graded 25 14 6 :=
  ⟨3, pr25_14_6, pr25_14_6i, by decide +kernel⟩

private def pr26_14_6 : Nat → Ticket 26 14 6
  | 0 => entry 586 c450_136_64 c424_122_58
  | 1 => entry 4084 c450_136_64 c424_122_58
  | _ => entry 7114 c450_136_64 c424_122_58
private def pr26_14_6i : List AQInterval := [⟨0, 394, 3, 3369156, 4086614, 203799979056, 200717700726, 0⟩, ⟨1, 397, 3, 4086615, 4940259, 0, 0, 0⟩, ⟨2, 411, 3, 4940260, 6042228, 0, 0, 0⟩, ⟨2, 399, 2, 6042229, 8400000, 537921890714, 535734076904, 0⟩]
private theorem pr26_14_6ok : Graded 26 14 6 :=
  ⟨3, pr26_14_6, pr26_14_6i, by decide +kernel⟩

private def pr27_14_6 : Nat → Ticket 27 14 6
  | 0 => entry 586 c450_136_64 c423_122_58
  | 1 => entry 5390 c450_136_64 c423_122_58
  | _ => entry 7114 c450_136_64 c423_122_58
private def pr27_14_6i : List AQInterval := [⟨0, 396, 3, 3500227, 4225273, 164898093101, 161840263372, 0⟩, ⟨1, 397, 3, 4225274, 5103956, 0, 0, 0⟩, ⟨2, 414, 3, 5103957, 6132111, 0, 0, 0⟩, ⟨2, 399, 2, 6132112, 8400000, 500878859466, 498718623141, 0⟩]
private theorem pr27_14_6ok : Graded 27 14 6 :=
  ⟨3, pr27_14_6, pr27_14_6i, by decide +kernel⟩

private def pr28_14_6 : Nat → Ticket 28 14 6
  | 0 => entry 586 c450_136_64 c422_122_58
  | 1 => entry 5390 c450_136_64 c422_122_58
  | _ => entry 7114 c450_136_64 c422_122_58
private def pr28_14_6i : List AQInterval := [⟨0, 397, 3, 3631298, 4354112, 123178571246, 120157414818, 0⟩, ⟨1, 399, 3, 4354113, 5183438, 0, 0, 0⟩, ⟨2, 415, 3, 5183439, 6136376, 0, 0, 0⟩, ⟨2, 398, 2, 6136377, 8400000, 495918018860, 493766975030, 0⟩]
private theorem pr28_14_6ok : Graded 28 14 6 :=
  ⟨3, pr28_14_6, pr28_14_6i, by decide +kernel⟩

private def pr29_14_6 : Nat → Ticket 29 14 6
  | 0 => entry 586 c450_136_64 c421_122_58
  | 1 => entry 5541 c345_112_54 c316_98_48
  | 2 => entry 9390 c450_136_64 c421_122_58
  | _ => entry 6041 c345_112_54 c316_98_48
private def pr29_14_6i : List AQInterval := [⟨0, 400, 3, 3762369, 4531222, 87129571246, 84120671478, 0⟩, ⟨3, 299, 2, 4531223, 5896020, 108035313990, 107011009573, 0⟩, ⟨2, 391, 2, 5896021, 8400000, 535257047105, 533115195770, 0⟩]
private theorem pr29_14_6ok : Graded 29 14 6 :=
  ⟨4, pr29_14_6, pr29_14_6i, by decide +kernel⟩

private def pr30_14_6 : Nat → Ticket 30 14 6
  | 0 => entry 586 c450_136_64 c420_122_58
  | 1 => entry 5541 c345_112_54 c315_98_48
  | _ => entry 9390 c450_136_64 c420_122_58
private def pr30_14_6i : List AQInterval := [⟨0, 402, 3, 3893440, 4648925, 48265285345, 45280864540, 0⟩, ⟨1, 302, 2, 4648926, 6024871, 92945957576, 91921657953, 0⟩, ⟨2, 393, 2, 6024872, 8400000, 508220297105, 506087638265, 0⟩]
private theorem pr30_14_6ok : Graded 30 14 6 :=
  ⟨3, pr30_14_6, pr30_14_6i, by decide +kernel⟩

private def pr31_14_6 : Nat → Ticket 31 14 6
  | 0 => entry 586 c450_136_64 c419_122_58
  | 1 => entry 5541 c345_112_54 c314_98_48
  | _ => entry 9390 c450_136_64 c419_122_58
private def pr31_14_6i : List AQInterval := [⟨0, 404, 3, 4024511, 4750680, 9415099460, 0, 0⟩, ⟨1, 303, 2, 4750681, 6123118, 72799413991, 71787089780, 0⟩, ⟨2, 394, 2, 6123119, 8400000, 476316706539, 474202432689, 0⟩]
private theorem pr31_14_6ok : Graded 31 14 6 :=
  ⟨3, pr31_14_6, pr31_14_6i, by decide +kernel⟩

private def pr32_14_6 : Nat → Ticket 32 14 6
  | 0 => entry 586 c450_136_64 c418_122_58
  | 1 => entry 5541 c345_112_54 c313_98_48
  | _ => entry 9390 c450_136_64 c418_122_58
private def pr32_14_6i : List AQInterval := [⟨0, 406, 3, 4155582, 4845256, 0, 0, 0⟩, ⟨1, 303, 2, 4845257, 6206228, 50173626849, 49179269751, 0⟩, ⟨2, 395, 2, 6206229, 8400000, 481183547105, 479060080760, 0⟩]
private theorem pr32_14_6ok : Graded 32 14 6 :=
  ⟨3, pr32_14_6, pr32_14_6i, by decide +kernel⟩

private def pr33_14_6 : Nat → Ticket 33 14 6
  | 0 => entry 594 c450_144_69 c417_130_63
  | 1 => entry 5541 c345_112_54 c312_98_48
  | _ => entry 7114 c450_136_64 c417_122_58
private def pr33_14_6i : List AQInterval := [⟨0, 408, 3, 4286653, 4969175, 79846550581, 76543964780, 0⟩, ⟨1, 304, 2, 4969176, 6314219, 30076433291, 29094056399, 0⟩, ⟨2, 397, 2, 6314220, 8400000, 454146797105, 452032523255, 0⟩]
private theorem pr33_14_6ok : Graded 33 14 6 :=
  ⟨3, pr33_14_6, pr33_14_6i, by decide +kernel⟩

private def pr34_14_6 : Nat → Ticket 34 14 6
  | 0 => entry 594 c450_144_69 c416_130_63
  | 1 => entry 5541 c345_112_54 c311_98_48
  | _ => entry 7114 c450_136_64 c416_122_58
private def pr34_14_6i : List AQInterval := [⟨0, 411, 3, 4417724, 5150358, 38937750581, 35649073772, 0⟩, ⟨1, 306, 2, 5150359, 6466072, 12458483291, 11482096502, 0⟩, ⟨2, 399, 2, 6466073, 8400000, 427110047105, 425004965750, 0⟩]
private theorem pr34_14_6ok : Graded 34 14 6 :=
  ⟨3, pr34_14_6, pr34_14_6i, by decide +kernel⟩

private def pr35_14_6 : Nat → Ticket 35 14 6
  | 0 => entry 594 c450_144_69 c415_130_63
  | 1 => entry 4509 c450_144_69 c415_130_63
  | _ => entry 8776 c391_123_60 c356_109_54
private def pr35_14_6i : List AQInterval := [⟨0, 413, 3, 4548795, 5261227, 0, 0, 0⟩, ⟨1, 416, 3, 5261228, 5896296, 0, 0, 0⟩, ⟨2, 348, 2, 5896297, 8400000, 51211894734, 49871923794, 0⟩]
private theorem pr35_14_6ok : Graded 35 14 6 :=
  ⟨3, pr35_14_6, pr35_14_6i, by decide +kernel⟩

private def pr36_14_6 : Nat → Ticket 36 14 6
  | 0 => entry 594 c450_144_69 c414_130_63
  | 1 => entry 5541 c345_112_54 c309_98_48
  | _ => entry 7114 c450_136_64 c414_122_58
private def pr36_14_6i : List AQInterval := [⟨0, 415, 3, 4679866, 5360364, 0, 0, 0⟩, ⟨1, 308, 2, 5360365, 6553634, 0, 0, 0⟩, ⟨2, 400, 2, 6553635, 8400000, 431998037680, 429883763830, 0⟩]
private theorem pr36_14_6ok : Graded 36 14 6 :=
  ⟨3, pr36_14_6, pr36_14_6i, by decide +kernel⟩

private def pr37_14_6 : Nat → Ticket 37 14 6
  | 0 => entry 594 c450_144_69 c413_130_63
  | 1 => entry 5541 c345_112_54 c308_98_48
  | _ => entry 7114 c450_136_64 c413_122_58
private def pr37_14_6i : List AQInterval := [⟨0, 417, 3, 4810937, 5452639, 0, 0, 0⟩, ⟨1, 309, 2, 5452640, 6594512, 0, 0, 0⟩, ⟨2, 400, 2, 6594513, 8400000, 431998037680, 429883763830, 0⟩]
private theorem pr37_14_6ok : Graded 37 14 6 :=
  ⟨3, pr37_14_6, pr37_14_6i, by decide +kernel⟩

private def pr38_14_6 : Nat → Ticket 38 14 6
  | 0 => entry 594 c450_144_69 c412_130_63
  | 1 => entry 5541 c345_112_54 c307_98_48
  | _ => entry 7114 c450_136_64 c412_122_58
private def pr38_14_6i : List AQInterval := [⟨0, 419, 3, 4942008, 5534848, 0, 0, 0⟩, ⟨1, 310, 2, 5534849, 6632678, 0, 0, 0⟩, ⟨2, 400, 2, 6632679, 8400000, 395206456539, 393119760174, 0⟩]
private theorem pr38_14_6ok : Graded 38 14 6 :=
  ⟨3, pr38_14_6, pr38_14_6i, by decide +kernel⟩

private def pr39_14_6 : Nat → Ticket 39 14 6
  | 0 => entry 594 c450_144_69 c411_130_63
  | 1 => entry 4198 c345_112_54 c306_98_48
  | _ => entry 4761 c395_123_60 c356_109_54
private def pr39_14_6i : List AQInterval := [⟨0, 422, 3, 5073079, 5647346, 0, 0, 0⟩, ⟨1, 313, 2, 5647347, 6566068, 0, 0, 0⟩, ⟨2, 363, 2, 6566069, 8400000, 0, 0, 0⟩]
private theorem pr39_14_6ok : Graded 39 14 6 :=
  ⟨3, pr39_14_6, pr39_14_6i, by decide +kernel⟩

private def pr40_14_6 : Nat → Ticket 40 14 6
  | 0 => entry 594 c450_144_69 c410_130_63
  | 1 => entry 5328 c356_112_54 c316_98_48
  | _ => entry 6468 c432_136_64 c392_122_58
private def pr40_14_6i : List AQInterval := [⟨0, 424, 3, 5204150, 5711028, 0, 0, 0⟩, ⟨1, 321, 2, 5711029, 6834626, 0, 0, 0⟩, ⟨2, 393, 2, 6834627, 8400000, 327350292834, 325355617299, 0⟩]
private theorem pr40_14_6ok : Graded 40 14 6 :=
  ⟨3, pr40_14_6, pr40_14_6i, by decide +kernel⟩

private def pr41_14_6 : Nat → Ticket 41 14 6
  | 0 => entry 594 c450_144_69 c409_130_63
  | 1 => entry 3780 c375_123_60 c334_109_54
  | 2 => entry 6468 c432_136_64 c391_122_58
  | _ => entry 4280 c375_123_60 c334_109_54
private def pr41_14_6i : List AQInterval := [⟨0, 426, 3, 5335221, 5763482, 0, 0, 0⟩, ⟨3, 336, 2, 5763483, 6742574, 153904561272, 152542889492, 0⟩, ⟨2, 390, 2, 6742575, 8400000, 349200602177, 347205962597, 0⟩]
private theorem pr41_14_6ok : Graded 41 14 6 :=
  ⟨4, pr41_14_6, pr41_14_6i, by decide +kernel⟩

private def pr42_14_6 : Nat → Ticket 42 14 6
  | 0 => entry 468 c356_112_54 c314_98_48
  | 1 => entry 5851 c391_123_60 c349_109_54
  | 2 => entry 6468 c432_136_64 c390_122_58
  | _ => entry 968 c356_112_54 c314_98_48
private def pr42_14_6i : List AQInterval := [⟨3, 327, 2, 5466292, 6178028, 62069197935, 60967793214, 0⟩, ⟨1, 352, 2, 6178029, 7820408, 64900613598, 63531111618, 0⟩, ⟨2, 404, 2, 7820409, 8400000, 0, 0, 0⟩]
private theorem pr42_14_6ok : Graded 42 14 6 :=
  ⟨4, pr42_14_6, pr42_14_6i, by decide +kernel⟩

private def pr43_14_6 : Nat → Ticket 43 14 6
  | 0 => entry 594 c450_144_69 c407_130_63
  | 1 => entry 3645 c357_123_60 c314_109_54
  | 2 => entry 6270 c415_136_64 c372_122_58
  | _ => entry 1588 c357_123_60 c314_109_54
private def pr43_14_6i : List AQInterval := [⟨0, 429, 3, 5597363, 5766687, 0, 0, 0⟩, ⟨3, 324, 2, 5766688, 5795210, 112688006077, 111416097153, 0⟩, ⟨1, 324, 2, 5795211, 6555708, 112688006077, 111416097153, 0⟩, ⟨2, 374, 2, 6555709, 8400000, 236616972865, 234796990690, 0⟩]
private theorem pr43_14_6ok : Graded 43 14 6 :=
  ⟨4, pr43_14_6, pr43_14_6i, by decide +kernel⟩

private def pr44_14_6 : Nat → Ticket 44 14 6
  | 0 => entry 468 c356_112_54 c312_98_48
  | 1 => entry 5851 c391_123_60 c347_109_54
  | 2 => entry 6468 c432_136_64 c388_122_58
  | _ => entry 968 c356_112_54 c312_98_48
private def pr44_14_6i : List AQInterval := [⟨3, 331, 2, 5728434, 6512059, 26833297935, 25743873420, 0⟩, ⟨1, 356, 2, 6512060, 8167917, 21472613598, 0, 0⟩, ⟨2, 408, 2, 8167918, 8400000, 0, 0, 0⟩]
private theorem pr44_14_6ok : Graded 44 14 6 :=
  ⟨4, pr44_14_6, pr44_14_6i, by decide +kernel⟩

private def pr45_14_6 : Nat → Ticket 45 14 6
  | 0 => entry 480 c357_123_60 c312_109_54
  | 1 => entry 6034 c394_136_64 c349_122_58
  | _ => entry 1980 c357_123_60 c312_109_54
private def pr45_14_6i : List AQInterval := [⟨2, 329, 2, 5859505, 6606784, 99969783438, 98684109342, 0⟩, ⟨1, 359, 2, 6606785, 8400000, 129602834811, 127948633151, 0⟩]
private theorem pr45_14_6ok : Graded 45 14 6 :=
  ⟨3, pr45_14_6, pr45_14_6i, by decide +kernel⟩

private def pr46_14_6 : Nat → Ticket 46 14 6
  | 0 => entry 457 c345_112_54 c299_98_48
  | 1 => entry 4761 c395_123_60 c349_109_54
  | _ => entry 5390 c450_136_64 c404_122_58
private def pr46_14_6i : List AQInterval := [⟨0, 325, 2, 5990576, 6542310, 0, 0, 0⟩, ⟨1, 359, 2, 6542311, 7871437, 31488290141, 30111406200, 0⟩, ⟨2, 419, 2, 7871438, 8400000, 267356990714, 265261168970, 0⟩]
private theorem pr46_14_6ok : Graded 46 14 6 :=
  ⟨3, pr46_14_6, pr46_14_6i, by decide +kernel⟩

private def pr47_14_6 : Nat → Ticket 47 14 6
  | 0 => entry 498 c375_123_60 c328_109_54
  | 1 => entry 6088 c412_123_60 c365_109_54
  | _ => entry 1998 c375_123_60 c328_109_54
private def pr47_14_6i : List AQInterval := [⟨2, 346, 2, 6121647, 6858605, 128479865533, 127090292673, 0⟩, ⟨1, 375, 2, 6858606, 8400000, 56738930766, 55266070146, 0⟩]
private theorem pr47_14_6ok : Graded 47 14 6 :=
  ⟨3, pr47_14_6, pr47_14_6i, by decide +kernel⟩

private def pr48_14_6 : Nat → Ticket 48 14 6
  | 0 => entry 484 c356_128_63 c308_114_57
  | _ => entry 5872 c356_128_63 c308_114_57
private def pr48_14_6i : List AQInterval := [⟨0, 338, 2, 6252718, 7225899, 75463854060, 74083138914, 0⟩, ⟨1, 337, 2, 7225900, 8400000, 0, 0, 0⟩]
private theorem pr48_14_6ok : Graded 48 14 6 :=
  ⟨2, pr48_14_6, pr48_14_6i, by decide +kernel⟩

private def pr49_14_6 : Nat → Ticket 49 14 6
  | 0 => entry 486 c363_123_60 c314_109_54
  | _ => entry 5900 c363_123_60 c314_109_54
private def pr49_14_6i : List AQInterval := [⟨0, 345, 2, 6383789, 7384479, 39649921593, 38335342873, 0⟩, ⟨1, 345, 2, 7384480, 8400000, 0, 0, 0⟩]
private theorem pr49_14_6ok : Graded 49 14 6 :=
  ⟨2, pr49_14_6, pr49_14_6i, by decide +kernel⟩

private def pr50_14_6 : Nat → Ticket 50 14 6
  | 0 => entry 495 c367_128_63 c317_114_57
  | _ => entry 3371 c356_128_63 c306_114_57
private def pr50_14_6i : List AQInterval := [⟨0, 349, 2, 6514860, 7565781, 56337143147, 54914261575, 0⟩, ⟨1, 346, 2, 7565782, 8400000, 0, 0, 0⟩]
private theorem pr50_14_6ok : Graded 50 14 6 :=
  ⟨2, pr50_14_6, pr50_14_6i, by decide +kernel⟩

private def pr51_14_6 : Nat → Ticket 51 14 6
  | 0 => entry 493 c370_123_60 c319_109_54
  | _ => entry 5900 c363_123_60 c312_109_54
private def pr51_14_6i : List AQInterval := [⟨0, 352, 2, 6645931, 7608039, 7020147008, 5697018988, 0⟩, ⟨1, 347, 2, 7608040, 8400000, 0, 0, 0⟩]
private theorem pr51_14_6ok : Graded 51 14 6 :=
  ⟨2, pr51_14_6, pr51_14_6i, by decide +kernel⟩

private def pr52_14_6 : Nat → Ticket 52 14 6
  | 0 => entry 518 c395_123_60 c343_109_54
  | _ => entry 3607 c395_123_60 c343_109_54
private def pr52_14_6i : List AQInterval := [⟨1, 369, 2, 6777002, 7532014, 119782382172, 118289210972, 0⟩, ⟨1, 372, 2, 7532015, 8400000, 0, 0, 0⟩]
private theorem pr52_14_6ok : Graded 52 14 6 :=
  ⟨2, pr52_14_6, pr52_14_6i, by decide +kernel⟩

private def pr53_14_6 : Nat → Ticket 53 14 6
  | 0 => entry 518 c395_123_60 c342_109_54
  | 1 => entry 4084 c450_136_64 c397_122_58
  | _ => entry 1018 c395_123_60 c342_109_54
private def pr53_14_6i : List AQInterval := [⟨2, 372, 2, 6908073, 7723251, 73818739805, 72347294213, 0⟩, ⟨1, 413, 2, 7723252, 8400000, 237570797105, 235530159095, 0⟩]
private theorem pr53_14_6ok : Graded 53 14 6 :=
  ⟨3, pr53_14_6, pr53_14_6i, by decide +kernel⟩

private def pr54_14_6 : Nat → Ticket 54 14 6
  | 0 => entry 544 c400_144_69 c346_130_63
  | _ => entry 3793 c400_144_69 c346_130_63
private def pr54_14_6i : List AQInterval := [⟨1, 376, 2, 7039144, 8112473, 272040659199, 270037914563, 0⟩, ⟨1, 384, 2, 8112474, 8400000, 0, 0, 0⟩]
private theorem pr54_14_6ok : Graded 54 14 6 :=
  ⟨2, pr54_14_6, pr54_14_6i, by decide +kernel⟩

private def pr55_14_6 : Nat → Ticket 55 14 6
  | 0 => entry 544 c400_144_69 c345_130_63
  | _ => entry 1044 c400_144_69 c345_130_63
private def pr55_14_6i : List AQInterval := [⟨1, 379, 2, 7170215, 8400000, 207763469252, 205790610412, 0⟩]
private theorem pr55_14_6ok : Graded 55 14 6 :=
  ⟨2, pr55_14_6, pr55_14_6i, by decide +kernel⟩

private def pr56_14_6 : Nat → Ticket 56 14 6
  | _ => entry 544 c400_144_69 c344_130_63
private def pr56_14_6i : List AQInterval := [⟨0, 378, 2, 7301286, 8400000, 122249369914, 120346065622, 0⟩]
private theorem pr56_14_6ok : Graded 56 14 6 :=
  ⟨1, pr56_14_6, pr56_14_6i, by decide +kernel⟩

private def pr57_14_6 : Nat → Ticket 57 14 6
  | _ => entry 544 c400_144_69 c343_130_63
private def pr57_14_6i : List AQInterval := [⟨0, 378, 2, 7432357, 8400000, 80955190354, 79082257650, 0⟩]
private theorem pr57_14_6ok : Graded 57 14 6 :=
  ⟨1, pr57_14_6, pr57_14_6i, by decide +kernel⟩

private def pr58_14_6 : Nat → Ticket 58 14 6
  | _ => entry 544 c400_144_69 c342_130_63
private def pr58_14_6i : List AQInterval := [⟨0, 378, 2, 7563428, 8400000, 0, 0, 0⟩]
private theorem pr58_14_6ok : Graded 58 14 6 :=
  ⟨1, pr58_14_6, pr58_14_6i, by decide +kernel⟩

private def pr59_14_6 : Nat → Ticket 59 14 6
  | _ => entry 571 c427_144_69 c368_130_63
private def pr59_14_6i : List AQInterval := [⟨0, 400, 2, 7694499, 8400000, 205345154566, 203241533783, 0⟩]
private theorem pr59_14_6ok : Graded 59 14 6 :=
  ⟨1, pr59_14_6, pr59_14_6i, by decide +kernel⟩

private def pr60_14_6 : Nat → Ticket 60 14 6
  | _ => entry 568 c432_136_64 c372_122_58
private def pr60_14_6i : List AQInterval := [⟨0, 405, 2, 7825570, 8400000, 160655392835, 158717393565, 0⟩]
private theorem pr60_14_6ok : Graded 60 14 6 :=
  ⟨1, pr60_14_6, pr60_14_6i, by decide +kernel⟩

theorem group_14_6 (d : Nat) (h1 : 8 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 14 6) : Graded d 14 6 := by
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
  | 8 => exact pr8_14_6ok
  | 9 => exact pr9_14_6ok
  | 10 => exact pr10_14_6ok
  | 11 => exact pr11_14_6ok
  | 12 => exact pr12_14_6ok
  | 13 => exact pr13_14_6ok
  | 14 => exact pr14_14_6ok
  | 15 => exact pr15_14_6ok
  | 16 => exact pr16_14_6ok
  | 17 => exact pr17_14_6ok
  | 18 => exact pr18_14_6ok
  | 19 => exact pr19_14_6ok
  | 20 => exact pr20_14_6ok
  | 21 => exact pr21_14_6ok
  | 22 => exact pr22_14_6ok
  | 23 => exact pr23_14_6ok
  | 24 => exact pr24_14_6ok
  | 25 => exact pr25_14_6ok
  | 26 => exact pr26_14_6ok
  | 27 => exact pr27_14_6ok
  | 28 => exact pr28_14_6ok
  | 29 => exact pr29_14_6ok
  | 30 => exact pr30_14_6ok
  | 31 => exact pr31_14_6ok
  | 32 => exact pr32_14_6ok
  | 33 => exact pr33_14_6ok
  | 34 => exact pr34_14_6ok
  | 35 => exact pr35_14_6ok
  | 36 => exact pr36_14_6ok
  | 37 => exact pr37_14_6ok
  | 38 => exact pr38_14_6ok
  | 39 => exact pr39_14_6ok
  | 40 => exact pr40_14_6ok
  | 41 => exact pr41_14_6ok
  | 42 => exact pr42_14_6ok
  | 43 => exact pr43_14_6ok
  | 44 => exact pr44_14_6ok
  | 45 => exact pr45_14_6ok
  | 46 => exact pr46_14_6ok
  | 47 => exact pr47_14_6ok
  | 48 => exact pr48_14_6ok
  | 49 => exact pr49_14_6ok
  | 50 => exact pr50_14_6ok
  | 51 => exact pr51_14_6ok
  | 52 => exact pr52_14_6ok
  | 53 => exact pr53_14_6ok
  | 54 => exact pr54_14_6ok
  | 55 => exact pr55_14_6ok
  | 56 => exact pr56_14_6ok
  | 57 => exact pr57_14_6ok
  | 58 => exact pr58_14_6ok
  | 59 => exact pr59_14_6ok
  | 60 => exact pr60_14_6ok
  | _ + 61 => omega

end
end Koala7049
