import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win3)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w3_0 := movingWindow win3 (103, 32, 14, 32) (167, 54, 25, 54)

private def data_w3_0 : FastRevData :=
  { B := 380884016781930692, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 696156255851613, c11 := 16939120306538, c12 := 510748263638623, c13 := 3147363223470777, c14 := 1272156106, m00 := 0, m01 := 159802982549, m02 := 2725722379768, m03 := 13033462692226, m04 := 3254781, m10 := 159802982549, m11 := -63864846716500, m12 := 0, m13 := 63705043733952, m14 := 72, m20 := 2725722379768, m21 := 0, m22 := -156202735232121, m23 := 76738506426178, m24 := 3492630, m30 := 13033462692226, m31 := 63705043733952, m32 := 76738506426178, m33 := -76738506426177, m34 := 14387207, m40 := 3254781, m41 := 72, m42 := 3492630, m43 := 14387207, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8038971960667775, p0 := ⟨0, 77, 77464734898924, 54, 288242490593844, 46, 212392117223908, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨58207246003485, 24, 0, 16, 0, 15, 15430775471697, 15, 1041615637729, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨209286220289785, 11, 0, 7, 0, 7, 1002006360988806, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 286618515739274, 17, 1315961119766129, 15, 225625559314414, 15, 30466878746889, 14, 574057278731418, 10, 0, 10, 0, 7⟩ }

private def tight_w3_0 : FastRevData :=
  { B := 380884016781930692, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 696156255851613, c11 := 16939120306538, c12 := 510748263638623, c13 := 3147363223470777, c14 := 1272156106, m00 := 0, m01 := 159802982549, m02 := 2721273461175, m03 := 12691409035068, m04 := 3139991, m10 := 159802982549, m11 := -64059641168223, m12 := 0, m13 := 63899838185675, m14 := 72, m20 := 2721273461175, m21 := 0, m22 := -155903767902657, m23 := 76591247220742, m24 := 3482847, m30 := 12691409035068, m31 := 63899838185675, m32 := 76591247220742, m33 := -76591247220741, m34 := 14114823, m40 := 3139991, m41 := 72, m42 := 3482847, m43 := 14114823, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8038971960667775, p0 := ⟨0, 77, 77464734898924, 54, 288242490593844, 46, 212392117223908, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨58207246003485, 24, 0, 16, 0, 15, 15430775471697, 15, 1041615637729, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨209286220289785, 11, 0, 7, 0, 7, 1002006360988806, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 286618515739274, 17, 1315961119766129, 15, 225625559314414, 15, 30466878746889, 14, 574057278731418, 10, 0, 10, 0, 7⟩ }

private theorem hdata_w3_0 : mkFastRevData { moving_w3_0 with tight := false } = data_w3_0 := by decide +kernel

private theorem htight_w3_0 : mkFastRevData { moving_w3_0 with tight := true } = tight_w3_0 := by decide +kernel

private theorem guards_w3_0_ok : reverseGuardsBool moving_w3_0 = true := by decide +kernel

private theorem rev_w3_0_lo :
    checkBoxFuel data_w3_0 311016873439971705 23 0 data_w3_0.u1d 0 data_w3_0.u1t 0 (cutLevel moving_w3_0 - 1) 0 data_w3_0.u1w = true := by
  decide +kernel

private theorem rev_w3_0_hi :
    checkBoxFuel tight_w3_0 311016873439971705 23 0 tight_w3_0.u1d 0 tight_w3_0.u1t (cutLevel moving_w3_0) tight_w3_0.u1u 0 tight_w3_0.u1w = true := by
  decide +kernel

private theorem rev_w3_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_0 Xstar) Xstar ≤ 311016873439971705 :=
  reverse_check_cut (W := moving_w3_0) hdata_w3_0 htight_w3_0 rev_w3_0_lo rev_w3_0_hi hch hle

private def moving_w3_1 := movingWindow win3 (72, 32, 14, 32) (167, 54, 25, 54)

private def data_w3_1 : FastRevData :=
  { B := 358210950521890563, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 692939519916203, c11 := 16939118517001, c12 := 484002531385327, c13 := 2849803522061086, c14 := 1100271242, m00 := 0, m01 := 159802982549, m02 := 2714881336759, m03 := 12971668747076, m04 := 3232563, m10 := 159802982549, m11 := -51282100609877, m12 := 0, m13 := 51122297627329, m14 := 41, m20 := 2714881336759, m21 := 0, m22 := -130902814085566, m23 := 64093966374404, m24 := 2860768, m30 := 12971668747076, m31 := 51122297627329, m32 := 64093966374404, m33 := -64093966374403, m34 := 11180354, m40 := 3232563, m41 := 41, m42 := 2860768, m43 := 11180354, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7715821130922808, p0 := ⟨0, 77, 77383220146772, 54, 286726839330210, 46, 211203112926305, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨45791579005108, 24, 0, 16, 0, 15, 15244085393757, 15, 1087650859535, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨172225690692043, 11, 0, 7, 0, 7, 910025387885527, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 216179096811374, 17, 1208687934624002, 15, 234381556978477, 15, 32204143034545, 14, 520667313554089, 10, 0, 10, 0, 7⟩ }

private def tight_w3_1 : FastRevData :=
  { B := 358210950521890563, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 692939519916203, c11 := 16939118517001, c12 := 484002531385327, c13 := 2849803522061086, c14 := 1100271242, m00 := 0, m01 := 159802982549, m02 := 2710483555161, m03 := 12632064551994, m04 := 3118598, m10 := 159802982549, m11 := -51489771357022, m12 := 0, m13 := 51329968374474, m14 := 41, m20 := 2710483555161, m21 := 0, m22 := -130634549408094, m23 := 63962032926467, m24 := 2852792, m30 := 12632064551994, m31 := 51329968374474, m32 := 63962032926467, m33 := -63962032926466, m34 := 11002198, m40 := 3118598, m41 := 41, m42 := 2852792, m43 := 11002198, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7715821130922808, p0 := ⟨0, 77, 77383220146772, 54, 286726839330210, 46, 211203112926305, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨45791579005108, 24, 0, 16, 0, 15, 15244085393757, 15, 1087650859535, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨172225690692043, 11, 0, 7, 0, 7, 910025387885527, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 216179096811374, 17, 1208687934624002, 15, 234381556978477, 15, 32204143034545, 14, 520667313554089, 10, 0, 10, 0, 7⟩ }

private theorem hdata_w3_1 : mkFastRevData { moving_w3_1 with tight := false } = data_w3_1 := by decide +kernel

private theorem htight_w3_1 : mkFastRevData { moving_w3_1 with tight := true } = tight_w3_1 := by decide +kernel

private theorem guards_w3_1_ok : reverseGuardsBool moving_w3_1 = true := by decide +kernel

private theorem rev_w3_1_lo :
    checkBoxFuel data_w3_1 300191142831394603 23 0 data_w3_1.u1d 0 data_w3_1.u1t 0 (cutLevel moving_w3_1 - 1) 0 data_w3_1.u1w = true := by
  decide +kernel

private theorem rev_w3_1_hi :
    checkBoxFuel tight_w3_1 300191142831394603 23 0 tight_w3_1.u1d 0 tight_w3_1.u1t (cutLevel moving_w3_1) tight_w3_1.u1u 0 tight_w3_1.u1w = true := by
  decide +kernel

private theorem rev_w3_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_1 Xstar) Xstar ≤ 300191142831394603 :=
  reverse_check_cut (W := moving_w3_1) hdata_w3_1 htight_w3_1 rev_w3_1_lo rev_w3_1_hi hch hle

private def moving_w3_2 := movingWindow (reuseWindow win3) (94, 24, 12, 24) (94, 24, 12, 24)

private def data_w3_2 : FastRevData :=
  { B := 331505243627586865, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 656251213624509, c11 := 34329946163119, c12 := 285114259936507, c13 := 3219890855264617, c14 := 208330992, m00 := 0, m01 := 323867377967, m02 := 946383821956, m03 := 12893975472239, m04 := 483811, m10 := 323867377967, m11 := -67993946078466, m12 := 0, m13 := 67670078700500, m14 := 71, m20 := 946383821956, m21 := 0, m22 := -162074492167430, m23 := 80564054172738, m24 := 170994, m30 := 12893975472239, m31 := 67670078700500, m32 := 80564054172738, m33 := -80564054172737, m34 := 2706000, m40 := 483811, m41 := 71, m42 := 170994, m43 := 2706000, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7512822609262594, p0 := ⟨0, 77, 68801491519786, 54, 273362098957847, 46, 211458476291604, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨63538351673111, 24, 0, 16, 0, 15, 24565039340952, 15, 2029353147510, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨205627266475009, 11, 0, 7, 0, 7, 887291647645552, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 311839741451265, 17, 1339403687996222, 15, 218069049526283, 15, 30791373683637, 14, 586471133016291, 10, 0, 10, 0, 7⟩ }

private def tight_w3_2 : FastRevData :=
  { B := 331505243627586865, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 656251213624509, c11 := 34329946163119, c12 := 285114259936507, c13 := 3219890855264617, c14 := 208330992, m00 := 0, m01 := 323867377967, m02 := 943745154231, m03 := 12555206673199, m04 := 465826, m10 := 323867377967, m11 := -68188467708563, m12 := 0, m13 := 67864600330597, m14 := 71, m20 := 943745154231, m21 := 0, m22 := -161783359161820, m23 := 80419807003795, m24 := 170517, m30 := 12555206673199, m31 := 67864600330597, m32 := 80419807003795, m33 := -80419807003794, m34 := 2649934, m40 := 465826, m41 := 71, m42 := 170517, m43 := 2649934, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7512822609262594, p0 := ⟨0, 77, 68801491519786, 54, 273362098957847, 46, 211458476291604, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨63538351673111, 24, 0, 16, 0, 15, 24565039340952, 15, 2029353147510, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨205627266475009, 11, 0, 7, 0, 7, 887291647645552, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 311839741451265, 17, 1339403687996222, 15, 218069049526283, 15, 30791373683637, 14, 586471133016291, 10, 0, 10, 0, 7⟩ }

private theorem hdata_w3_2 : mkFastRevData { moving_w3_2 with tight := false } = data_w3_2 := by decide +kernel

private theorem htight_w3_2 : mkFastRevData { moving_w3_2 with tight := true } = tight_w3_2 := by decide +kernel

private theorem guards_w3_2_ok : reverseGuardsBool moving_w3_2 = true := by decide +kernel

private theorem rev_w3_2_lo :
    checkBoxFuel data_w3_2 261823926587931972 23 0 data_w3_2.u1d 0 data_w3_2.u1t 0 (cutLevel moving_w3_2 - 1) 0 data_w3_2.u1w = true := by
  decide +kernel

private theorem rev_w3_2_hi :
    checkBoxFuel tight_w3_2 261823926587931972 23 0 tight_w3_2.u1d 0 tight_w3_2.u1t (cutLevel moving_w3_2) tight_w3_2.u1u 0 tight_w3_2.u1w = true := by
  decide +kernel

private theorem rev_w3_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_2 Xstar) Xstar ≤ 261823926587931972 :=
  reverse_check_cut (W := moving_w3_2) hdata_w3_2 htight_w3_2 rev_w3_2_lo rev_w3_2_hi hch hle

private def moving_w3_3 := movingWindow (reuseWindow win3) (65, 17, 8, 17) (65, 17, 8, 17)

private def data_w3_3 : FastRevData :=
  { B := 277317065331653260, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 565883331656180, c11 := 34329944893125, c12 := 322853448083995, c13 := 2679033016053958, c14 := 134733722, m00 := 0, m01 := 323867377967, m02 := 1444178257854, m03 := 10772984822164, m04 := 317462, m10 := 323867377967, m11 := -56376971942817, m12 := 0, m13 := 56053104564851, m14 := 49, m20 := 1444178257854, m21 := 0, m22 := -135096357031882, m23 := 66826089387015, m24 := 241093, m30 := 10772984822164, m31 := 56053104564851, m32 := 66826089387015, m33 := -66826089387014, m34 := 1672857, m40 := 317462, m41 := 49, m42 := 241093, m43 := 1672857, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6723801196820553, p0 := ⟨0, 77, 48172903632258, 54, 244314114277622, 46, 186889605091632, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨52079418696539, 24, 0, 16, 0, 15, 24394382244424, 15, 2062155805877, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨169887824191215, 11, 0, 7, 0, 7, 826726411683764, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 196386723496437, 17, 1159682528876247, 15, 197839406935461, 15, 21056901433513, 14, 507102390877842, 10, 0, 10, 0, 7⟩ }

private def tight_w3_3 : FastRevData :=
  { B := 277317065331653260, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 27911, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 54, q1d := 154, q1t := 48, q1u := 23, q1w := 48, A1 := 57727, b00 := 73704532910400, b01 := 0, b02 := 67948559864064, b03 := 319877672831136, b04 := 0, c10 := 565883331656180, c11 := 34329944893125, c12 := 322853448083995, c13 := 2679033016053958, c14 := 134733722, m00 := 0, m01 := 323867377967, m02 := 1441159471976, m03 := 10439679156236, m04 := 304924, m10 := 323867377967, m11 := -56580038560837, m12 := 0, m13 := 56256171182871, m14 := 49, m20 := 1441159471976, m21 := 0, m22 := -134832860150186, m23 := 66695850339106, m24 := 240427, m30 := 10439679156236, m31 := 56256171182871, m32 := 66695850339106, m33 := -66695850339105, m34 := 1635310, m40 := 304924, m41 := 49, m42 := 240427, m43 := 1635310, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6723801196820553, p0 := ⟨0, 77, 48172903632258, 54, 244314114277622, 46, 186889605091632, 46, 0, 42, 0, 35, 0, 33, 0, 22⟩, p1 := ⟨52079418696539, 24, 0, 16, 0, 15, 24394382244424, 15, 2062155805877, 14, 0, 10, 0, 10, 0, 7⟩, p2 := ⟨169887824191215, 11, 0, 7, 0, 7, 826726411683764, 7, 0, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 196386723496437, 17, 1159682528876247, 15, 197839406935461, 15, 21056901433513, 14, 507102390877842, 10, 0, 10, 0, 7⟩ }

private theorem hdata_w3_3 : mkFastRevData { moving_w3_3 with tight := false } = data_w3_3 := by decide +kernel

private theorem htight_w3_3 : mkFastRevData { moving_w3_3 with tight := true } = tight_w3_3 := by decide +kernel

private theorem guards_w3_3_ok : reverseGuardsBool moving_w3_3 = true := by decide +kernel

private theorem rev_w3_3_lo :
    checkBoxFuel data_w3_3 235151293246524882 23 0 data_w3_3.u1d 0 data_w3_3.u1t 0 (cutLevel moving_w3_3 - 1) 0 data_w3_3.u1w = true := by
  decide +kernel

private theorem rev_w3_3_hi :
    checkBoxFuel tight_w3_3 235151293246524882 23 0 tight_w3_3.u1d 0 tight_w3_3.u1t (cutLevel moving_w3_3) tight_w3_3.u1u 0 tight_w3_3.u1w = true := by
  decide +kernel

private theorem rev_w3_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_3 Xstar) Xstar ≤ 235151293246524882 :=
  reverse_check_cut (W := moving_w3_3) hdata_w3_3 htight_w3_3 rev_w3_3_lo rev_w3_3_hi hch hle

theorem price_w3 : AdaptiveCover win3 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (103, 32, 14, 32) at h₀
  change leCap4 (addCap4 s₁ m₁) (167, 54, 25, 54) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 72
  · by_cases hc : s₀.1 ≤ 30
    · left
      refine ⟨(103, 32, 14, 32), (167, 54, 25, 54), (32, 32, 14, 32), (72, 54, 25, 54),
        311016873439971705, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_0_ok, fun hch hle => rev_w3_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (103, 32, 14, 32)
        simp only [leCap4]; omega
      · change leCap4 m₁ (167, 54, 25, 54)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(72, 32, 14, 32), (167, 54, 25, 54), (103, 32, 14, 32), (72, 54, 25, 54),
        300191142831394603, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_1_ok, fun hch hle => rev_w3_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (72, 32, 14, 32)
        simp only [leCap4]; omega
      · change leCap4 m₁ (167, 54, 25, 54)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 29
  · by_cases hc : s₀.1 ≤ 30
    · left
      refine ⟨(103, 32, 14, 32), (167, 54, 25, 54), (32, 32, 14, 32), (167, 29, 14, 29),
        311016873439971705, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_0_ok, fun hch hle => rev_w3_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (103, 32, 14, 32)
        simp only [leCap4]; omega
      · change leCap4 m₁ (167, 54, 25, 54)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(72, 32, 14, 32), (167, 54, 25, 54), (103, 32, 14, 32), (167, 29, 14, 29),
        300191142831394603, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_1_ok, fun hch hle => rev_w3_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (72, 32, 14, 32)
        simp only [leCap4]; omega
      · change leCap4 m₁ (167, 54, 25, 54)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 101
  · right
    refine ⟨(94, 24, 12, 24), (94, 24, 12, 24), (0, 0, 0, 0), (101, 54, 25, 54),
      261823926587931972, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w3_2_ok, fun hch hle => rev_w3_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (94, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (94, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 36
  · right
    refine ⟨(94, 24, 12, 24), (94, 24, 12, 24), (0, 0, 0, 0), (167, 36, 18, 36),
      261823926587931972, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w3_2_ok, fun hch hle => rev_w3_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (94, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (94, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(65, 17, 8, 17), (65, 17, 8, 17), (0, 0, 0, 0), (167, 54, 25, 54),
    235151293246524882, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w3_3_ok, fun hch hle => rev_w3_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (65, 17, 8, 17)
    simp only [leCap4]; omega
  · change leCap4 m₁ (65, 17, 8, 17)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
