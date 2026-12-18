import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win15)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w15_0 := movingWindow win15 (53, 16, 7, 16) (138, 45, 21, 45)

private def data_w15_0 : FastRevData :=
  { B := 348197454579604295, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 692799901319799, c11 := 16319081657247, c12 := 815026834911111, c13 := 2941861300485298, c14 := 683174741, m00 := 0, m01 := 147018743945, m02 := 2808044483350, m03 := 11933144908135, m04 := 1632457, m10 := 147018743945, m11 := -58521626740508, m12 := 0, m13 := 58374607996564, m14 := 38, m20 := 2808044483350, m21 := 0, m22 := -143423550292745, m23 := 70307752904699, m24 := 1904303, m30 := 11933144908135, m31 := 58374607996564, m32 := 70307752904699, m33 := -70307752904698, m34 := 7178527, m40 := 1632457, m41 := 38, m42 := 1904303, m43 := 7178527, m44 := 0, e0 := 86369978710278, e1 := 1911319486605, e2 := 0, e3 := 752352811681486, e4 := 105840949, EB := 9444449981905692, p0 := ⟨0, 81, 95347711013650, 59, 12589940244172, 51, 63431078622374, 42, 201350493692093, 37, 167463118753924, 37, 179691823354051, 34, 0, 32⟩, p1 := ⟨1470186907564, 26, 2499318226405, 19, 735095542623, 16, 1617205520865, 13, 3528448686674, 12, 1323168679697, 11, 735093813965, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 181096406530542, 7, 0, 6, 0, 5, 195497670873275, 5, 774167289053480, 5, 0, 4⟩, p3 := ⟨97374579134474, 26, 322110065683050, 19, 0, 16, 494899036852550, 13, 945744694598537, 12, 448240953525155, 11, 227815630840034, 11, 0, 10⟩ }

private def tight_w15_0 : FastRevData :=
  { B := 348197454579604295, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 692799901319799, c11 := 16319081657247, c12 := 815026834911111, c13 := 2941861300485298, c14 := 683174741, m00 := 0, m01 := 147018743945, m02 := 2788433449872, m03 := 10685202204795, m04 := 1443425, m10 := 147018743945, m11 := -59287464870861, m12 := 0, m13 := 59140446126917, m14 := 38, m20 := 2788433449872, m21 := 0, m22 := -142439730113294, m23 := 69825648331712, m24 := 1888427, m30 := 10685202204795, m31 := 59140446126917, m32 := 69825648331712, m33 := -69825648331711, m34 := 6727291, m40 := 1443425, m41 := 38, m42 := 1888427, m43 := 6727291, m44 := 0, e0 := 86369978710278, e1 := 1911319486605, e2 := 0, e3 := 752352811681486, e4 := 105840949, EB := 9444449981905692, p0 := ⟨0, 81, 95347711013650, 59, 12589940244172, 51, 63431078622374, 42, 201350493692093, 37, 167463118753924, 37, 179691823354051, 34, 0, 32⟩, p1 := ⟨1470186907564, 26, 2499318226405, 19, 735095542623, 16, 1617205520865, 13, 3528448686674, 12, 1323168679697, 11, 735093813965, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 181096406530542, 7, 0, 6, 0, 5, 195497670873275, 5, 774167289053480, 5, 0, 4⟩, p3 := ⟨97374579134474, 26, 322110065683050, 19, 0, 16, 494899036852550, 13, 945744694598537, 12, 448240953525155, 11, 227815630840034, 11, 0, 10⟩ }

private theorem hdata_w15_0 : mkFastRevData { moving_w15_0 with tight := false } = data_w15_0 := by decide +kernel

private theorem htight_w15_0 : mkFastRevData { moving_w15_0 with tight := true } = tight_w15_0 := by decide +kernel

private theorem guards_w15_0_ok : reverseGuardsBool moving_w15_0 = true := by decide +kernel

private theorem rev_w15_0_lo :
    checkBoxFuel data_w15_0 287221909114091590 23 0 data_w15_0.u1d 0 data_w15_0.u1t 0 (cutLevel moving_w15_0 - 1) 0 data_w15_0.u1w = true := by
  decide +kernel

private theorem rev_w15_0_hi :
    checkBoxFuel tight_w15_0 287221909114091590 23 0 tight_w15_0.u1d 0 tight_w15_0.u1t (cutLevel moving_w15_0) tight_w15_0.u1u 0 tight_w15_0.u1w = true := by
  decide +kernel

private theorem rev_w15_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w15_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w15_0 Xstar) Xstar ≤ 287221909114091590 :=
  reverse_check_cut (W := moving_w15_0) hdata_w15_0 htight_w15_0 rev_w15_0_lo rev_w15_0_hi hch hle

private def moving_w15_1 := movingWindow win15 (37, 16, 7, 16) (138, 45, 21, 45)

private def data_w15_1 : FastRevData :=
  { B := 338257582314746308, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 690740752434706, c11 := 16319081202783, c12 := 779277875207402, c13 := 2805458005358626, c14 := 612082677, m00 := 0, m01 := 147018743945, m02 := 2799453469988, m03 := 11897349019128, m04 := 1626495, m10 := 147018743945, m11 := -52801104178245, m12 := 0, m13 := 52654085434301, m14 := 22, m20 := 2799453469988, m21 := 0, m22 := -131902322376843, m23 := 64551434453428, m24 := 1611840, m30 := 11897349019128, m31 := 52654085434301, m32 := 64551434453428, m33 := -64551434453427, m34 := 5959436, m40 := 1626495, m41 := 22, m42 := 1611840, m43 := 5959436, m44 := 0, e0 := 86076822535142, e1 := 1911287564365, e2 := 0, e3 := 724228525624598, e4 := 97079575, EB := 9246119296677061, p0 := ⟨0, 81, 95156304127254, 59, 12566133227928, 51, 63231834990794, 42, 200693654980479, 37, 166898307661569, 37, 179069285143349, 34, 0, 32⟩, p1 := ⟨1470187131516, 26, 2499318403525, 19, 735094775087, 16, 1617205799825, 13, 3528449178466, 12, 1323168686353, 11, 735093774285, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 169995969115236, 7, 0, 6, 0, 5, 194297564670766, 5, 737936551405349, 5, 0, 4⟩, p3 := ⟨71373473370123, 26, 310075687425897, 19, 0, 16, 471281758008650, 13, 913786395797036, 12, 434580583574123, 11, 220455715922822, 11, 0, 10⟩ }

private def tight_w15_1 : FastRevData :=
  { B := 338257582314746308, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 690740752434706, c11 := 16319081202783, c12 := 779277875207402, c13 := 2805458005358626, c14 := 612082677, m00 := 0, m01 := 147018743945, m02 := 2779944710479, m03 := 10654076827021, m04 := 1438173, m10 := 147018743945, m11 := -53590797711771, m12 := 0, m13 := 53443778967827, m14 := 22, m20 := 2779944710479, m21 := 0, m22 := -130975656300173, m23 := 64097855794848, m24 := 1598423, m30 := 10654076827021, m31 := 53443778967827, m32 := 64097855794848, m33 := -64097855794847, m34 := 5636789, m40 := 1438173, m41 := 22, m42 := 1598423, m43 := 5636789, m44 := 0, e0 := 86076822535142, e1 := 1911287564365, e2 := 0, e3 := 724228525624598, e4 := 97079575, EB := 9246119296677061, p0 := ⟨0, 81, 95156304127254, 59, 12566133227928, 51, 63231834990794, 42, 200693654980479, 37, 166898307661569, 37, 179069285143349, 34, 0, 32⟩, p1 := ⟨1470187131516, 26, 2499318403525, 19, 735094775087, 16, 1617205799825, 13, 3528449178466, 12, 1323168686353, 11, 735093774285, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 169995969115236, 7, 0, 6, 0, 5, 194297564670766, 5, 737936551405349, 5, 0, 4⟩, p3 := ⟨71373473370123, 26, 310075687425897, 19, 0, 16, 471281758008650, 13, 913786395797036, 12, 434580583574123, 11, 220455715922822, 11, 0, 10⟩ }

private theorem hdata_w15_1 : mkFastRevData { moving_w15_1 with tight := false } = data_w15_1 := by decide +kernel

private theorem htight_w15_1 : mkFastRevData { moving_w15_1 with tight := true } = tight_w15_1 := by decide +kernel

private theorem guards_w15_1_ok : reverseGuardsBool moving_w15_1 = true := by decide +kernel

private theorem rev_w15_1_lo :
    checkBoxFuel data_w15_1 285781233890407063 23 0 data_w15_1.u1d 0 data_w15_1.u1t 0 (cutLevel moving_w15_1 - 1) 0 data_w15_1.u1w = true := by
  decide +kernel

private theorem rev_w15_1_hi :
    checkBoxFuel tight_w15_1 285781233890407063 23 0 tight_w15_1.u1d 0 tight_w15_1.u1t (cutLevel moving_w15_1) tight_w15_1.u1u 0 tight_w15_1.u1w = true := by
  decide +kernel

private theorem rev_w15_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w15_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w15_1 Xstar) Xstar ≤ 285781233890407063 :=
  reverse_check_cut (W := moving_w15_1) hdata_w15_1 htight_w15_1 rev_w15_1_lo rev_w15_1_hi hch hle

private def moving_w15_2 := movingWindow (reuseWindow win15) (53, 13, 6, 13) (53, 13, 6, 13)

private def data_w15_2 : FastRevData :=
  { B := 321577102585725908, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 673114154636046, c11 := 33820704391335, c12 := 785617813358624, c13 := 2962852327074415, c14 := 141755844, m00 := 0, m01 := 304691020061, m02 := 2478291394119, m03 := 11543478592528, m04 := 303927, m10 := 304691020061, m11 := -61869049571742, m12 := 0, m13 := 61564358551682, m14 := 41, m20 := 2478291394119, m21 := 0, m22 := -148693965682537, m23 := 73107837144210, m24 := 351899, m30 := 11543478592528, m31 := 61564358551682, m32 := 73107837144210, m33 := -73107837144209, m34 := 1617695, m40 := 303927, m41 := 41, m42 := 351899, m43 := 1617695, m44 := 0, e0 := 81143238915159, e1 := 3961065061533, e2 := 0, e3 := 745456124774480, e4 := 21520550, EB := 9284092512641434, p0 := ⟨0, 81, 90324187496376, 59, 12119739137143, 51, 61181554182034, 42, 197063831608260, 37, 164630836291666, 37, 177138632339138, 34, 0, 32⟩, p1 := ⟨3046909626733, 26, 5179746887167, 19, 1523457067116, 16, 3351600505836, 13, 7312583221247, 12, 2742219163493, 11, 1523455201985, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 173884547254086, 7, 0, 6, 0, 5, 176602378202763, 5, 786106958662632, 5, 0, 4⟩, p3 := ⟨108511202400358, 26, 321186993009669, 19, 0, 16, 499693269409108, 13, 949785016274643, 12, 449793191480477, 11, 228238517334709, 11, 0, 10⟩ }

private def tight_w15_2 : FastRevData :=
  { B := 321577102585725908, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 673114154636046, c11 := 33820704391335, c12 := 785617813358624, c13 := 2962852327074415, c14 := 141755844, m00 := 0, m01 := 304691020061, m02 := 2460361493860, m03 := 10299411983645, m04 := 267956, m10 := 304691020061, m11 := -62629008873631, m12 := 0, m13 := 62324317853571, m14 := 41, m20 := 2460361493860, m21 := 0, m22 := -147707821168289, m23 := 72623729837215, m24 := 348967, m30 := 10299411983645, m31 := 62324317853571, m32 := 72623729837215, m33 := -72623729837214, m34 := 1501329, m40 := 267956, m41 := 41, m42 := 348967, m43 := 1501329, m44 := 0, e0 := 81143238915159, e1 := 3961065061533, e2 := 0, e3 := 745456124774480, e4 := 21520550, EB := 9284092512641434, p0 := ⟨0, 81, 90324187496376, 59, 12119739137143, 51, 61181554182034, 42, 197063831608260, 37, 164630836291666, 37, 177138632339138, 34, 0, 32⟩, p1 := ⟨3046909626733, 26, 5179746887167, 19, 1523457067116, 16, 3351600505836, 13, 7312583221247, 12, 2742219163493, 11, 1523455201985, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 173884547254086, 7, 0, 6, 0, 5, 176602378202763, 5, 786106958662632, 5, 0, 4⟩, p3 := ⟨108511202400358, 26, 321186993009669, 19, 0, 16, 499693269409108, 13, 949785016274643, 12, 449793191480477, 11, 228238517334709, 11, 0, 10⟩ }

private theorem hdata_w15_2 : mkFastRevData { moving_w15_2 with tight := false } = data_w15_2 := by decide +kernel

private theorem htight_w15_2 : mkFastRevData { moving_w15_2 with tight := true } = tight_w15_2 := by decide +kernel

private theorem guards_w15_2_ok : reverseGuardsBool moving_w15_2 = true := by decide +kernel

private theorem rev_w15_2_lo :
    checkBoxFuel data_w15_2 260827684355397146 23 0 data_w15_2.u1d 0 data_w15_2.u1t 0 (cutLevel moving_w15_2 - 1) 0 data_w15_2.u1w = true := by
  decide +kernel

private theorem rev_w15_2_hi :
    checkBoxFuel tight_w15_2 260827684355397146 23 0 tight_w15_2.u1d 0 tight_w15_2.u1t (cutLevel moving_w15_2) tight_w15_2.u1u 0 tight_w15_2.u1w = true := by
  decide +kernel

private theorem rev_w15_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w15_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w15_2 Xstar) Xstar ≤ 260827684355397146 :=
  reverse_check_cut (W := moving_w15_2) hdata_w15_2 htight_w15_2 rev_w15_2_lo rev_w15_2_hi hch hle

private def moving_w15_3 := movingWindow (reuseWindow win15) (44, 10, 5, 10) (44, 10, 5, 10)

private def data_w15_3 : FastRevData :=
  { B := 301831990240041852, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 631954528974791, c11 := 33820704220911, c12 := 688328654606867, c13 := 2812004830625372, c14 := 110090567, m00 := 0, m01 := 304691020061, m02 := 1949173001742, m03 := 10986021795701, m04 := 228261, m10 := 304691020061, m11 := -58558613175113, m12 := 0, m13 := 58253922155053, m14 := 35, m20 := 1949173001742, m21 := 0, m22 := -140429060903248, m23 := 69239943950754, m24 := 167958, m30 := 10986021795701, m31 := 58253922155053, m32 := 69239943950754, m33 := -69239943950753, m34 := 1327294, m40 := 228261, m41 := 35, m42 := 167958, m43 := 1327294, m44 := 0, e0 := 76889312749823, e1 := 3961053090693, e2 := 0, e3 := 720324874676600, e4 := 16342824, EB := 8926327162228309, p0 := ⟨0, 81, 79536109355439, 59, 11066332757902, 51, 56811369774790, 42, 188349011481070, 37, 158651490531582, 37, 171628935725661, 34, 0, 32⟩, p1 := ⟨3046909710715, 26, 5179746953587, 19, 1523456779290, 16, 3351600610446, 13, 7312583405669, 12, 2742219165989, 11, 1523455187105, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 145620043396019, 7, 0, 6, 0, 5, 146278835147508, 5, 754803514163932, 5, 0, 4⟩, p3 := ⟨86342296633838, 26, 304088869489865, 19, 0, 16, 475278596674888, 13, 914987337369567, 12, 435470992737409, 11, 220463275592066, 11, 0, 10⟩ }

private def tight_w15_3 : FastRevData :=
  { B := 301831990240041852, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 63890, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 340, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 28404, b00 := 75506964296400, b01 := 0, b02 := 69610229941824, b03 := 327700225046376, b04 := 0, c10 := 631954528974791, c11 := 33820704220911, c12 := 688328654606867, c13 := 2812004830625372, c14 := 110090567, m00 := 0, m01 := 304691020061, m02 := 1933000934841, m03 := 9748596600853, m04 := 200742, m10 := 304691020061, m11 := -59327048429852, m12 := 0, m13 := 59022357409792, m14 := 35, m20 := 1933000934841, m21 := 0, m22 := -139474908956129, m23 := 68770954010645, m24 := 166564, m30 := 9748596600853, m31 := 59022357409792, m32 := 68770954010645, m33 := -68770954010644, m34 := 1229156, m40 := 200742, m41 := 35, m42 := 166564, m43 := 1229156, m44 := 0, e0 := 76889312749823, e1 := 3961053090693, e2 := 0, e3 := 720324874676600, e4 := 16342824, EB := 8926327162228309, p0 := ⟨0, 81, 79536109355439, 59, 11066332757902, 51, 56811369774790, 42, 188349011481070, 37, 158651490531582, 37, 171628935725661, 34, 0, 32⟩, p1 := ⟨3046909710715, 26, 5179746953587, 19, 1523456779290, 16, 3351600610446, 13, 7312583405669, 12, 2742219165989, 11, 1523455187105, 11, 0, 10⟩, p2 := ⟨0, 11, 0, 9, 145620043396019, 7, 0, 6, 0, 5, 146278835147508, 5, 754803514163932, 5, 0, 4⟩, p3 := ⟨86342296633838, 26, 304088869489865, 19, 0, 16, 475278596674888, 13, 914987337369567, 12, 435470992737409, 11, 220463275592066, 11, 0, 10⟩ }

private theorem hdata_w15_3 : mkFastRevData { moving_w15_3 with tight := false } = data_w15_3 := by decide +kernel

private theorem htight_w15_3 : mkFastRevData { moving_w15_3 with tight := true } = tight_w15_3 := by decide +kernel

private theorem guards_w15_3_ok : reverseGuardsBool moving_w15_3 = true := by decide +kernel

private theorem rev_w15_3_lo :
    checkBoxFuel data_w15_3 250198022526070703 23 0 data_w15_3.u1d 0 data_w15_3.u1t 0 (cutLevel moving_w15_3 - 1) 0 data_w15_3.u1w = true := by
  decide +kernel

private theorem rev_w15_3_hi :
    checkBoxFuel tight_w15_3 250198022526070703 23 0 tight_w15_3.u1d 0 tight_w15_3.u1t (cutLevel moving_w15_3) tight_w15_3.u1u 0 tight_w15_3.u1w = true := by
  decide +kernel

private theorem rev_w15_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w15_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w15_3 Xstar) Xstar ≤ 250198022526070703 :=
  reverse_check_cut (W := moving_w15_3) hdata_w15_3 htight_w15_3 rev_w15_3_lo rev_w15_3_hi hch hle

theorem price_w15 : AdaptiveCover win15 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (53, 16, 7, 16) at h₀
  change leCap4 (addCap4 s₁ m₁) (138, 45, 21, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 84
  · by_cases hc : s₀.1 ≤ 15
    · left
      refine ⟨(53, 16, 7, 16), (138, 45, 21, 45), (16, 16, 7, 16), (84, 45, 21, 45),
        287221909114091590, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w15_0_ok, fun hch hle => rev_w15_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (138, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(37, 16, 7, 16), (138, 45, 21, 45), (53, 16, 7, 16), (84, 45, 21, 45),
        285781233890407063, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w15_1_ok, fun hch hle => rev_w15_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (37, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (138, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 15
    · left
      refine ⟨(53, 16, 7, 16), (138, 45, 21, 45), (16, 16, 7, 16), (138, 31, 15, 31),
        287221909114091590, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w15_0_ok, fun hch hle => rev_w15_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (138, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(37, 16, 7, 16), (138, 45, 21, 45), (53, 16, 7, 16), (138, 31, 15, 31),
        285781233890407063, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w15_1_ok, fun hch hle => rev_w15_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (37, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (138, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 93
  · right
    refine ⟨(53, 13, 6, 13), (53, 13, 6, 13), (0, 0, 0, 0), (93, 45, 21, 45),
      260827684355397146, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w15_2_ok, fun hch hle => rev_w15_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (53, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (53, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 34
  · right
    refine ⟨(53, 13, 6, 13), (53, 13, 6, 13), (0, 0, 0, 0), (138, 34, 17, 34),
      260827684355397146, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w15_2_ok, fun hch hle => rev_w15_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (53, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (53, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(44, 10, 5, 10), (44, 10, 5, 10), (0, 0, 0, 0), (138, 45, 21, 45),
    250198022526070703, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w15_3_ok, fun hch hle => rev_w15_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
