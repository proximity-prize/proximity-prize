import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win9)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w9_0 := movingWindow win9 (57, 17, 8, 17) (140, 45, 20, 45)

private def data_w9_0 : FastRevData :=
  { B := 362406905374864035, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 695932574614703, c11 := 17186279652239, c12 := 489187846383571, c13 := 3101372685155761, c14 := 744221597, m00 := 0, m01 := 157672276115, m02 := 2003046186253, m03 := 12544117324043, m04 := 1797295, m10 := 157672276115, m11 := -59853136032947, m12 := 0, m13 := 59695463756833, m14 := 41, m20 := 2003046186253, m21 := 0, m22 := -146482208348001, m23 := 72239581080875, m24 := 1444809, m30 := 12544117324043, m31 := 59695463756833, m32 := 72239581080875, m33 := -72239581080874, m34 := 8274059, m40 := 1797295, m41 := 41, m42 := 1444809, m43 := 8274059, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 121686247438701, e4 := 0, EB := 8324478944421344, p0 := ⟨0, 80, 34678304675219, 58, 31436738869536, 48, 249785634350123, 40, 324258042738261, 40, 181315893458329, 39, 0, 37, 0, 29⟩, p1 := ⟨1734394322143, 25, 2049738956373, 18, 946035109935, 15, 3626460761321, 13, 2995773227817, 13, 67283112506036, 13, 0, 12, 0, 9⟩, p2 := ⟨3360647433070, 12, 54431367309495, 8, 269198449316893, 7, 0, 5, 0, 5, 990447389008977, 5, 123976195400437, 5, 0, 3⟩, p3 := ⟨0, 25, 159908754571237, 18, 26660075813389, 15, 1137941979950641, 13, 1239196228039662, 13, 382594697567236, 13, 0, 12, 0, 9⟩ }

private def tight_w9_0 : FastRevData :=
  { B := 362406905374864035, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 695932574614703, c11 := 17186279652239, c12 := 489187846383571, c13 := 3101372685155761, c14 := 744221597, m00 := 0, m01 := 157672276115, m02 := 1989989208738, m03 := 11293553768088, m04 := 1590351, m10 := 157672276115, m11 := -60617327176476, m12 := 0, m13 := 60459654900362, m14 := 41, m20 := 1989989208738, m21 := 0, m22 := -145496406545635, m23 := 71753208668450, m24 := 1432773, m30 := 11293553768088, m31 := 60459654900362, m32 := 71753208668450, m33 := -71753208668449, m34 := 7767471, m40 := 1590351, m41 := 41, m42 := 1432773, m43 := 7767471, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 121686247438701, e4 := 0, EB := 8324478944421344, p0 := ⟨0, 80, 34678304675219, 58, 31436738869536, 48, 249785634350123, 40, 324258042738261, 40, 181315893458329, 39, 0, 37, 0, 29⟩, p1 := ⟨1734394322143, 25, 2049738956373, 18, 946035109935, 15, 3626460761321, 13, 2995773227817, 13, 67283112506036, 13, 0, 12, 0, 9⟩, p2 := ⟨3360647433070, 12, 54431367309495, 8, 269198449316893, 7, 0, 5, 0, 5, 990447389008977, 5, 123976195400437, 5, 0, 3⟩, p3 := ⟨0, 25, 159908754571237, 18, 26660075813389, 15, 1137941979950641, 13, 1239196228039662, 13, 382594697567236, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w9_0 : mkFastRevData { moving_w9_0 with tight := false } = data_w9_0 := by decide +kernel

private theorem htight_w9_0 : mkFastRevData { moving_w9_0 with tight := true } = tight_w9_0 := by decide +kernel

private theorem guards_w9_0_ok : reverseGuardsBool moving_w9_0 = true := by decide +kernel

private theorem rev_w9_0_lo :
    checkBoxFuel data_w9_0 288377653086485044 23 0 data_w9_0.u1d 0 data_w9_0.u1t 0 (cutLevel moving_w9_0 - 1) 0 data_w9_0.u1w = true := by
  decide +kernel

private theorem rev_w9_0_hi :
    checkBoxFuel tight_w9_0 288377653086485044 23 0 tight_w9_0.u1d 0 tight_w9_0.u1t (cutLevel moving_w9_0) tight_w9_0.u1u 0 tight_w9_0.u1w = true := by
  decide +kernel

private theorem rev_w9_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_0 Xstar) Xstar ≤ 288377653086485044 :=
  reverse_check_cut (W := moving_w9_0) hdata_w9_0 htight_w9_0 rev_w9_0_lo rev_w9_0_hi hch hle

private def moving_w9_1 := movingWindow win9 (39, 17, 8, 17) (140, 45, 20, 45)

private def data_w9_1 : FastRevData :=
  { B := 351156550512088380, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 693659896613813, c11 := 17186278969247, c12 := 468774716372170, c13 := 2940507727693598, c14 := 658986894, m00 := 0, m01 := 157672276115, m02 := 1996654062796, m03 := 12502568521572, m04 := 1789965, m10 := 157672276115, m11 := -53383107170191, m12 := 0, m13 := 53225434894077, m14 := 23, m20 := 1996654062796, m21 := 0, m22 := -133452660894090, m23 := 65728003415648, m24 := 1205819, m30 := 12502568521572, m31 := 53225434894077, m32 := 65728003415648, m33 := -65728003415647, m34 := 6738269, m40 := 1789965, m41 := 23, m42 := 1205819, m43 := 6738269, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 106024177707353, e4 := 0, EB := 8123896102490352, p0 := ⟨0, 80, 34702714819148, 58, 31340645887659, 48, 248892283288000, 40, 323051053771477, 40, 180612018468199, 39, 0, 37, 0, 29⟩, p1 := ⟨1734394636099, 25, 2049739234329, 18, 946034471925, 15, 3626461459073, 13, 2995773235881, 13, 60733049979947, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 51729346533186, 8, 249700853335984, 7, 0, 5, 0, 5, 954120550305379, 5, 105603809859974, 5, 0, 3⟩, p3 := ⟨0, 25, 130798482529820, 18, 26585387214701, 15, 1082724028690703, 13, 1188435049882966, 13, 385775467739962, 13, 0, 12, 0, 9⟩ }

private def tight_w9_1 : FastRevData :=
  { B := 351156550512088380, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 693659896613813, c11 := 17186278969247, c12 := 468774716372170, c13 := 2940507727693598, c14 := 658986894, m00 := 0, m01 := 157672276115, m02 := 1983699359256, m03 := 11257387133569, m04 := 1583915, m10 := 157672276115, m11 := -54174873934313, m12 := 0, m13 := 54017201658199, m14 := 23, m20 := 1983699359256, m21 := 0, m22 := -132532876942788, m23 := 65274588791767, m24 := 1195812, m30 := 11257387133569, m31 := 54017201658199, m32 := 65274588791767, m33 := -65274588791766, m34 := 6387689, m40 := 1583915, m41 := 23, m42 := 1195812, m43 := 6387689, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 106024177707353, e4 := 0, EB := 8123896102490352, p0 := ⟨0, 80, 34702714819148, 58, 31340645887659, 48, 248892283288000, 40, 323051053771477, 40, 180612018468199, 39, 0, 37, 0, 29⟩, p1 := ⟨1734394636099, 25, 2049739234329, 18, 946034471925, 15, 3626461459073, 13, 2995773235881, 13, 60733049979947, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 51729346533186, 8, 249700853335984, 7, 0, 5, 0, 5, 954120550305379, 5, 105603809859974, 5, 0, 3⟩, p3 := ⟨0, 25, 130798482529820, 18, 26585387214701, 15, 1082724028690703, 13, 1188435049882966, 13, 385775467739962, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w9_1 : mkFastRevData { moving_w9_1 with tight := false } = data_w9_1 := by decide +kernel

private theorem htight_w9_1 : mkFastRevData { moving_w9_1 with tight := true } = tight_w9_1 := by decide +kernel

private theorem guards_w9_1_ok : reverseGuardsBool moving_w9_1 = true := by decide +kernel

private theorem rev_w9_1_lo :
    checkBoxFuel data_w9_1 286584428606124036 23 0 data_w9_1.u1d 0 data_w9_1.u1t 0 (cutLevel moving_w9_1 - 1) 0 data_w9_1.u1w = true := by
  decide +kernel

private theorem rev_w9_1_hi :
    checkBoxFuel tight_w9_1 286584428606124036 23 0 tight_w9_1.u1d 0 tight_w9_1.u1t (cutLevel moving_w9_1) tight_w9_1.u1u 0 tight_w9_1.u1w = true := by
  decide +kernel

private theorem rev_w9_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_1 Xstar) Xstar ≤ 286584428606124036 :=
  reverse_check_cut (W := moving_w9_1) hdata_w9_1 htight_w9_1 rev_w9_1_lo rev_w9_1_hi hch hle

private def moving_w9_2 := movingWindow (reuseWindow win9) (58, 14, 7, 14) (58, 14, 7, 14)

private def data_w9_2 : FastRevData :=
  { B := 335587626621892949, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 673594282488650, c11 := 33211322894129, c12 := 412751644922371, c13 := 3148391086559619, c14 := 152377718, m00 := 0, m01 := 304691020061, m02 := 1369313843193, m03 := 12258411662933, m04 := 329787, m10 := 304691020061, m11 := -63552648561072, m12 := 0, m13 := 63247957541012, m14 := 45, m20 := 1369313843193, m21 := 0, m22 := -152382052251079, m23 := 75506369203944, m24 := 154297, m30 := 12258411662933, m31 := 63247957541012, m32 := 75506369203944, m33 := -75506369203943, m34 := 1880519, m40 := 329787, m41 := 45, m42 := 154297, m43 := 1880519, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 113772017729277, e4 := 0, EB := 8130648196226583, p0 := ⟨0, 80, 30597431394004, 58, 31004538748813, 48, 242656241018709, 40, 317280418492878, 40, 179634767372989, 39, 0, 37, 0, 29⟩, p1 := ⟨3351600435781, 25, 3960982565903, 18, 1828147715391, 15, 7007891717023, 13, 5789129360999, 13, 73634125716518, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 42849437266142, 8, 273210113248731, 7, 0, 5, 0, 5, 954013030469242, 5, 150388993760616, 5, 0, 3⟩, p3 := ⟨0, 25, 170613695766443, 18, 24860469698181, 15, 1157137787913654, 13, 1255647547341047, 13, 373359958885976, 13, 0, 12, 0, 9⟩ }

private def tight_w9_2 : FastRevData :=
  { B := 335587626621892949, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 673594282488650, c11 := 33211322894129, c12 := 412751644922371, c13 := 3148391086559619, c14 := 152377718, m00 := 0, m01 := 304691020061, m02 := 1357918821614, m03 := 11011462207340, m04 := 291040, m10 := 304691020061, m11 := -64309612088777, m12 := 0, m13 := 64004921068717, m14 := 45, m20 := 1357918821614, m21 := 0, m22 := -151390685373725, m23 := 75016383276056, m24 := 153013, m30 := 11011462207340, m31 := 64004921068717, m32 := 75016383276056, m33 := -75016383276055, m34 := 1751718, m40 := 291040, m41 := 45, m42 := 153013, m43 := 1751718, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 113772017729277, e4 := 0, EB := 8130648196226583, p0 := ⟨0, 80, 30597431394004, 58, 31004538748813, 48, 242656241018709, 40, 317280418492878, 40, 179634767372989, 39, 0, 37, 0, 29⟩, p1 := ⟨3351600435781, 25, 3960982565903, 18, 1828147715391, 15, 7007891717023, 13, 5789129360999, 13, 73634125716518, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 42849437266142, 8, 273210113248731, 7, 0, 5, 0, 5, 954013030469242, 5, 150388993760616, 5, 0, 3⟩, p3 := ⟨0, 25, 170613695766443, 18, 24860469698181, 15, 1157137787913654, 13, 1255647547341047, 13, 373359958885976, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w9_2 : mkFastRevData { moving_w9_2 with tight := false } = data_w9_2 := by decide +kernel

private theorem htight_w9_2 : mkFastRevData { moving_w9_2 with tight := true } = tight_w9_2 := by decide +kernel

private theorem guards_w9_2_ok : reverseGuardsBool moving_w9_2 = true := by decide +kernel

private theorem rev_w9_2_lo :
    checkBoxFuel data_w9_2 261697457719123443 23 0 data_w9_2.u1d 0 data_w9_2.u1t 0 (cutLevel moving_w9_2 - 1) 0 data_w9_2.u1w = true := by
  decide +kernel

private theorem rev_w9_2_hi :
    checkBoxFuel tight_w9_2 261697457719123443 23 0 tight_w9_2.u1d 0 tight_w9_2.u1t (cutLevel moving_w9_2) tight_w9_2.u1u 0 tight_w9_2.u1w = true := by
  decide +kernel

private theorem rev_w9_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_2 Xstar) Xstar ≤ 261697457719123443 :=
  reverse_check_cut (W := moving_w9_2) hdata_w9_2 htight_w9_2 rev_w9_2_lo rev_w9_2_hi hch hle

private def moving_w9_3 := movingWindow (reuseWindow win9) (47, 13, 6, 13) (47, 13, 6, 13)

private def data_w9_3 : FastRevData :=
  { B := 321137284726586812, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 657862045704887, c11 := 33211322514689, c12 := 465305657684176, c13 := 2946357270453371, c14 := 130107970, m00 := 0, m01 := 304691020061, m02 := 1886121009938, m03 := 11706754650836, m04 := 300766, m10 := 304691020061, m11 := -58192301884785, m12 := 0, m13 := 57887610864725, m14 := 35, m20 := 1886121009938, m21 := 0, m22 := -141074852041056, m23 := 69594365515560, m24 := 266282, m30 := 11706754650836, m31 := 57887610864725, m32 := 69594365515560, m33 := -69594365515559, m34 := 1482215, m40 := 300766, m41 := 35, m42 := 266282, m43 := 1482215, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 100090949962384, e4 := 0, EB := 7920897057405971, p0 := ⟨0, 80, 27631796164637, 58, 29384028618167, 48, 239312847130066, 40, 312610692437584, 40, 174815115773108, 39, 0, 37, 0, 29⟩, p1 := ⟨3351600610201, 25, 3960982720323, 18, 1828147360941, 15, 7007892104663, 13, 5789129365479, 13, 68224668363229, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 52185022415412, 8, 260129389665767, 7, 0, 5, 0, 5, 965064946013313, 5, 119531130339850, 5, 0, 3⟩, p3 := ⟨0, 25, 131365374863984, 18, 21731580522245, 15, 1095333494762191, 13, 1200293092942324, 13, 366638512477891, 13, 0, 12, 0, 9⟩ }

private def tight_w9_3 : FastRevData :=
  { B := 321137284726586812, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 56373, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 184, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 37944, b00 := 75146983304400, b01 := 0, b02 := 69278361751104, b03 := 326137907541096, b04 := 0, c10 := 657862045704887, c11 := 33211322514689, c12 := 465305657684176, c13 := 2946357270453371, c14 := 130107970, m00 := 0, m01 := 304691020061, m02 := 1873166310761, m03 := 10465413216335, m04 := 264940, m10 := 304691020061, m11 := -58964035474117, m12 := 0, m13 := 58659344454057, m14 := 35, m20 := 1873166310761, m21 := 0, m22 := -140122681651541, m23 := 69124757670391, m24 := 264071, m30 := 10465413216335, m31 := 58659344454057, m32 := 69124757670391, m33 := -69124757670390, m34 := 1382738, m40 := 264940, m41 := 35, m42 := 264071, m43 := 1382738, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 100090949962384, e4 := 0, EB := 7920897057405971, p0 := ⟨0, 80, 27631796164637, 58, 29384028618167, 48, 239312847130066, 40, 312610692437584, 40, 174815115773108, 39, 0, 37, 0, 29⟩, p1 := ⟨3351600610201, 25, 3960982720323, 18, 1828147360941, 15, 7007892104663, 13, 5789129365479, 13, 68224668363229, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 52185022415412, 8, 260129389665767, 7, 0, 5, 0, 5, 965064946013313, 5, 119531130339850, 5, 0, 3⟩, p3 := ⟨0, 25, 131365374863984, 18, 21731580522245, 15, 1095333494762191, 13, 1200293092942324, 13, 366638512477891, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w9_3 : mkFastRevData { moving_w9_3 with tight := false } = data_w9_3 := by decide +kernel

private theorem htight_w9_3 : mkFastRevData { moving_w9_3 with tight := true } = tight_w9_3 := by decide +kernel

private theorem guards_w9_3_ok : reverseGuardsBool moving_w9_3 = true := by decide +kernel

private theorem rev_w9_3_lo :
    checkBoxFuel data_w9_3 250706237339124585 23 0 data_w9_3.u1d 0 data_w9_3.u1t 0 (cutLevel moving_w9_3 - 1) 0 data_w9_3.u1w = true := by
  decide +kernel

private theorem rev_w9_3_hi :
    checkBoxFuel tight_w9_3 250706237339124585 23 0 tight_w9_3.u1d 0 tight_w9_3.u1t (cutLevel moving_w9_3) tight_w9_3.u1u 0 tight_w9_3.u1w = true := by
  decide +kernel

private theorem rev_w9_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_3 Xstar) Xstar ≤ 250706237339124585 :=
  reverse_check_cut (W := moving_w9_3) hdata_w9_3 htight_w9_3 rev_w9_3_lo rev_w9_3_hi hch hle

theorem price_w9 : AdaptiveCover win9 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (57, 17, 8, 17) at h₀
  change leCap4 (addCap4 s₁ m₁) (140, 45, 20, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 81
  · by_cases hc : s₀.1 ≤ 17
    · left
      refine ⟨(57, 17, 8, 17), (140, 45, 20, 45), (17, 17, 8, 17), (81, 45, 20, 45),
        288377653086485044, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_0_ok, fun hch hle => rev_w9_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (57, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 17, 8, 17), (140, 45, 20, 45), (57, 17, 8, 17), (81, 45, 20, 45),
        286584428606124036, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_1_ok, fun hch hle => rev_w9_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 30
  · by_cases hc : s₀.1 ≤ 17
    · left
      refine ⟨(57, 17, 8, 17), (140, 45, 20, 45), (17, 17, 8, 17), (140, 30, 15, 30),
        288377653086485044, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_0_ok, fun hch hle => rev_w9_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (57, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 17, 8, 17), (140, 45, 20, 45), (57, 17, 8, 17), (140, 30, 15, 30),
        286584428606124036, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_1_ok, fun hch hle => rev_w9_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 92
  · right
    refine ⟨(58, 14, 7, 14), (58, 14, 7, 14), (0, 0, 0, 0), (92, 45, 20, 45),
      261697457719123443, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w9_2_ok, fun hch hle => rev_w9_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (58, 14, 7, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (58, 14, 7, 14)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 31
  · right
    refine ⟨(58, 14, 7, 14), (58, 14, 7, 14), (0, 0, 0, 0), (140, 31, 15, 31),
      261697457719123443, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w9_2_ok, fun hch hle => rev_w9_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (58, 14, 7, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (58, 14, 7, 14)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(47, 13, 6, 13), (47, 13, 6, 13), (0, 0, 0, 0), (140, 45, 20, 45),
    250706237339124585, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w9_3_ok, fun hch hle => rev_w9_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (47, 13, 6, 13)
    simp only [leCap4]; omega
  · change leCap4 m₁ (47, 13, 6, 13)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
