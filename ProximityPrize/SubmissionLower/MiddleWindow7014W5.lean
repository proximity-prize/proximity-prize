import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w5_0 := movingWindow win5 (78, 24, 11, 24) (155, 49, 23, 49)

private def data_w5_0 : FastRevData :=
  { B := 365381438116512616, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 694317140433921, c11 := 19044254976588, c12 := 515007561486856, c13 := 3151877617572441, c14 := 1051097652, m00 := 0, m01 := 174717927587, m02 := 2137612767139, m03 := 12990804756530, m04 := 2620661, m10 := 174717927587, m11 := -62648736949189, m12 := 0, m13 := 62474019021603, m14 := 55, m20 := 2137612767139, m21 := 0, m22 := -153067260323403, m23 := 75464823778133, m24 := 2236835, m30 := 12990804756530, m31 := 62474019021603, m32 := 75464823778133, m33 := -75464823778132, m34 := 11950681, m40 := 2620661, m41 := 55, m42 := 2236835, m43 := 11950681, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7404415633608831, p0 := ⟨0, 79, 82631776478843, 57, 175869840994913, 47, 174930517352341, 44, 169067077346650, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨57473977322985, 24, 899795715527, 17, 6660945240216, 15, 0, 14, 0, 13, 15676905713789, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 271353080856412, 7, 0, 6, 142658227340641, 6, 1157397936775529, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 388996526702813, 17, 532700495550025, 15, 1015970243597512, 14, 379841384476007, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_0 : FastRevData :=
  { B := 365381438116512616, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 694317140433921, c11 := 19044254976588, c12 := 515007561486856, c13 := 3151877617572441, c14 := 1051097652, m00 := 0, m01 := 174717927587, m02 := 2133160013046, m03 := 12610556432190, m04 := 2523467, m10 := 174717927587, m11 := -62873633630726, m12 := 0, m13 := 62698915703140, m14 := 55, m20 := 2133160013046, m21 := 0, m22 := -152752104283704, m23 := 75309472135330, m24 := 2230592, m30 := 12610556432190, m31 := 62698915703140, m32 := 75309472135330, m33 := -75309472135329, m34 := 11716753, m40 := 2523467, m41 := 55, m42 := 2230592, m43 := 11716753, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7404415633608831, p0 := ⟨0, 79, 82631776478843, 57, 175869840994913, 47, 174930517352341, 44, 169067077346650, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨57473977322985, 24, 899795715527, 17, 6660945240216, 15, 0, 14, 0, 13, 15676905713789, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 271353080856412, 7, 0, 6, 142658227340641, 6, 1157397936775529, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 388996526702813, 17, 532700495550025, 15, 1015970243597512, 14, 379841384476007, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_0 : mkFastRevData { moving_w5_0 with tight := false } = data_w5_0 := by decide +kernel

private theorem htight_w5_0 : mkFastRevData { moving_w5_0 with tight := true } = tight_w5_0 := by decide +kernel

private theorem guards_w5_0_ok : reverseGuardsBool moving_w5_0 = true := by decide +kernel

private theorem rev_w5_0_lo :
    checkBoxFuel data_w5_0 296638946472264007 23 0 data_w5_0.u1d 0 data_w5_0.u1t 0 (cutLevel moving_w5_0 - 1) 0 data_w5_0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_hi :
    checkBoxFuel tight_w5_0 296638946472264007 23 0 tight_w5_0.u1d 0 tight_w5_0.u1t (cutLevel moving_w5_0) tight_w5_0.u1u 0 tight_w5_0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_0 Xstar) Xstar ≤ 296638946472264007 :=
  reverse_check_cut (W := moving_w5_0) hdata_w5_0 htight_w5_0 rev_w5_0_lo rev_w5_0_hi hch hle

private def moving_w5_1 := movingWindow win5 (54, 24, 11, 24) (155, 49, 23, 49)

private def data_w5_1 : FastRevData :=
  { B := 350184815739225622, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 691625178287835, c11 := 19044254597124, c12 := 487796872451401, c13 := 2946508749750203, c14 := 918526453, m00 := 0, m01 := 174717927587, m02 := 2129121468636, m03 := 12939856965511, m04 := 2606714, m10 := 174717927587, m11 := -54013747018598, m12 := 0, m13 := 53839029091012, m14 := 31, m20 := 2129121468636, m21 := 0, m22 := -135686893581681, m23 := 66778886056523, m24 := 1822530, m30 := 12939856965511, m31 := 53839029091012, m32 := 66778886056523, m33 := -66778886056522, m34 := 9484613, m40 := 2606714, m41 := 31, m42 := 1822530, m43 := 9484613, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7197559577843825, p0 := ⟨0, 79, 82505949173003, 57, 175123532046621, 47, 174140305478481, 44, 168299445590799, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨48972418711166, 24, 901880350437, 17, 6605747976190, 15, 0, 14, 0, 13, 15562744914212, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 245564139106567, 7, 0, 6, 141532043997329, 6, 1076565473203903, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 332296936666021, 17, 512578165812578, 15, 951527202429227, 14, 360113966863609, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_1 : FastRevData :=
  { B := 350184815739225622, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 691625178287835, c11 := 19044254597124, c12 := 487796872451401, c13 := 2946508749750203, c14 := 918526453, m00 := 0, m01 := 174717927587, m02 := 2124720490754, m03 := 12561794747832, m04 := 2510081, m10 := 174717927587, m11 := -54249999948946, m12 := 0, m13 := 54075282021360, m14 := 31, m20 := 2124720490754, m21 := 0, m22 := -135398874029135, m23 := 66637076769192, m24 := 1817476, m30 := 12561794747832, m31 := 54075282021360, m32 := 66637076769192, m33 := -66637076769191, m34 := 9329217, m40 := 2510081, m41 := 31, m42 := 1817476, m43 := 9329217, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7197559577843825, p0 := ⟨0, 79, 82505949173003, 57, 175123532046621, 47, 174140305478481, 44, 168299445590799, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨48972418711166, 24, 901880350437, 17, 6605747976190, 15, 0, 14, 0, 13, 15562744914212, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 245564139106567, 7, 0, 6, 141532043997329, 6, 1076565473203903, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 332296936666021, 17, 512578165812578, 15, 951527202429227, 14, 360113966863609, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_1 : mkFastRevData { moving_w5_1 with tight := false } = data_w5_1 := by decide +kernel

private theorem htight_w5_1 : mkFastRevData { moving_w5_1 with tight := true } = tight_w5_1 := by decide +kernel

private theorem guards_w5_1_ok : reverseGuardsBool moving_w5_1 = true := by decide +kernel

private theorem rev_w5_1_lo :
    checkBoxFuel data_w5_1 291909966568180555 23 0 data_w5_1.u1d 0 data_w5_1.u1t 0 (cutLevel moving_w5_1 - 1) 0 data_w5_1.u1w = true := by
  decide +kernel

private theorem rev_w5_1_hi :
    checkBoxFuel tight_w5_1 291909966568180555 23 0 tight_w5_1.u1d 0 tight_w5_1.u1t (cutLevel moving_w5_1) tight_w5_1.u1u 0 tight_w5_1.u1w = true := by
  decide +kernel

private theorem rev_w5_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_1 Xstar) Xstar ≤ 291909966568180555 :=
  reverse_check_cut (W := moving_w5_1) hdata_w5_1 htight_w5_1 rev_w5_1_lo rev_w5_1_hi hch hle

private def moving_w5_2 := movingWindow (reuseWindow win5) (76, 17, 8, 17) (76, 17, 8, 17)

private def data_w5_2 : FastRevData :=
  { B := 324014926068051540, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 643114297232690, c11 := 37159521157511, c12 := 481710512717960, c13 := 3152888196645744, c14 := 170143694, m00 := 0, m01 := 340913029439, m02 := 1780255573216, m03 := 11948121733088, m04 := 361501, m10 := 340913029439, m11 := -68849701563640, m12 := 0, m13 := 68508788534202, m14 := 60, m20 := 1780255573216, m21 := 0, m22 := -162694076107792, m23 := 80456910267289, m24 := 333916, m30 := 11948121733088, m31 := 68508788534202, m32 := 80456910267289, m33 := -80456910267288, m34 := 2149870, m40 := 361501, m41 := 60, m42 := 333916, m43 := 2149870, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6985129734310308, p0 := ⟨0, 79, 73624356690683, 57, 161885592206817, 47, 165252895520802, 44, 160697450347781, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨65184627072050, 24, 19878345437434, 17, 0, 15, 0, 14, 0, 13, 16298597564078, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 267793632623272, 7, 0, 6, 129967905548635, 6, 1191784887347648, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 385151280647717, 17, 540183163252023, 15, 1031244611043073, 14, 381286786072716, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_2 : FastRevData :=
  { B := 324014926068051540, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 643114297232690, c11 := 37159521157511, c12 := 481710512717960, c13 := 3152888196645744, c14 := 170143694, m00 := 0, m01 := 340913029439, m02 := 1776343594836, m03 := 11571250557120, m04 := 347335, m10 := 340913029439, m11 := -69072049593611, m12 := 0, m13 := 68731136564173, m14 := 60, m20 := 1776343594836, m21 := 0, m22 := -162381117837419, m23 := 80302387121293, m24 := 332990, m30 := 11571250557120, m31 := 68731136564173, m32 := 80302387121293, m33 := -80302387121292, m34 := 2098223, m40 := 347335, m41 := 60, m42 := 332990, m43 := 2098223, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6985129734310308, p0 := ⟨0, 79, 73624356690683, 57, 161885592206817, 47, 165252895520802, 44, 160697450347781, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨65184627072050, 24, 19878345437434, 17, 0, 15, 0, 14, 0, 13, 16298597564078, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 267793632623272, 7, 0, 6, 129967905548635, 6, 1191784887347648, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 385151280647717, 17, 540183163252023, 15, 1031244611043073, 14, 381286786072716, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_2 : mkFastRevData { moving_w5_2 with tight := false } = data_w5_2 := by decide +kernel

private theorem htight_w5_2 : mkFastRevData { moving_w5_2 with tight := true } = tight_w5_2 := by decide +kernel

private theorem guards_w5_2_ok : reverseGuardsBool moving_w5_2 = true := by decide +kernel

private theorem rev_w5_2_lo :
    checkBoxFuel data_w5_2 258184755347249252 23 0 data_w5_2.u1d 0 data_w5_2.u1t 0 (cutLevel moving_w5_2 - 1) 0 data_w5_2.u1w = true := by
  decide +kernel

private theorem rev_w5_2_hi :
    checkBoxFuel tight_w5_2 258184755347249252 23 0 tight_w5_2.u1d 0 tight_w5_2.u1t (cutLevel moving_w5_2) tight_w5_2.u1u 0 tight_w5_2.u1w = true := by
  decide +kernel

private theorem rev_w5_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_2 Xstar) Xstar ≤ 258184755347249252 :=
  reverse_check_cut (W := moving_w5_2) hdata_w5_2 htight_w5_2 rev_w5_2_lo rev_w5_2_hi hch hle

private def moving_w5_3 := movingWindow (reuseWindow win5) (49, 11, 5, 11) (49, 11, 5, 11)

private def data_w5_3 : FastRevData :=
  { B := 275114445035280071, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 558765939380035, c11 := 37159520825480, c12 := 439208520435324, c13 := 2653872412564709, c14 := 102107206, m00 := 0, m01 := 340913029439, m02 := 1766939505633, m03 := 10233023225797, m04 := 218471, m10 := 340913029439, m11 := -56997146789802, m12 := 0, m13 := 56656233760364, m14 := 39, m20 := 1766939505633, m21 := 0, m22 := -135545453477952, m23 := 66889256986160, m24 := 247690, m30 := 10233023225797, m31 := 56656233760364, m32 := 66889256986160, m33 := -66889256986159, m34 := 1263062, m40 := 218471, m41 := 39, m42 := 247690, m43 := 1263062, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6242174844927280, p0 := ⟨0, 79, 53033295027152, 57, 144031652504620, 47, 150530399658028, 44, 146058452446290, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨53483151534794, 24, 20090693053610, 17, 0, 15, 0, 14, 0, 13, 15891303170532, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 227389797846686, 7, 0, 6, 128379988601560, 6, 1065146490186558, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 263926622323581, 17, 473010566280276, 15, 902479602338849, 14, 338943556601082, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_3 : FastRevData :=
  { B := 275114445035280071, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 37303, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 88, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 15811, b00 := 74194960694400, b01 := 0, b02 := 68400687573504, b03 := 322006129413696, b04 := 0, c10 := 558765939380035, c11 := 37159520825480, c12 := 439208520435324, c13 := 2653872412564709, c14 := 102107206, m00 := 0, m01 := 340913029439, m02 := 1763088891620, m03 := 9861300903725, m04 := 209432, m10 := 340913029439, m11 := -57228321700402, m12 := 0, m13 := 56887408670964, m14 := 39, m20 := 1763088891620, m21 := 0, m22 := -135260508040997, m23 := 66748709574689, m24 := 247008, m30 := 9861300903725, m31 := 56887408670964, m32 := 66748709574689, m33 := -66748709574688, m34 := 1230434, m40 := 209432, m41 := 39, m42 := 247008, m43 := 1230434, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6242174844927280, p0 := ⟨0, 79, 53033295027152, 57, 144031652504620, 47, 150530399658028, 44, 146058452446290, 41, 0, 37, 0, 35, 0, 24⟩, p1 := ⟨53483151534794, 24, 20090693053610, 17, 0, 15, 0, 14, 0, 13, 15891303170532, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 227389797846686, 7, 0, 6, 128379988601560, 6, 1065146490186558, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 263926622323581, 17, 473010566280276, 15, 902479602338849, 14, 338943556601082, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_3 : mkFastRevData { moving_w5_3 with tight := false } = data_w5_3 := by decide +kernel

private theorem htight_w5_3 : mkFastRevData { moving_w5_3 with tight := true } = tight_w5_3 := by decide +kernel

private theorem guards_w5_3_ok : reverseGuardsBool moving_w5_3 = true := by decide +kernel

private theorem rev_w5_3_lo :
    checkBoxFuel data_w5_3 242493569490107322 23 0 data_w5_3.u1d 0 data_w5_3.u1t 0 (cutLevel moving_w5_3 - 1) 0 data_w5_3.u1w = true := by
  decide +kernel

private theorem rev_w5_3_hi :
    checkBoxFuel tight_w5_3 242493569490107322 23 0 tight_w5_3.u1d 0 tight_w5_3.u1t (cutLevel moving_w5_3) tight_w5_3.u1u 0 tight_w5_3.u1w = true := by
  decide +kernel

private theorem rev_w5_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_3 Xstar) Xstar ≤ 242493569490107322 :=
  reverse_check_cut (W := moving_w5_3) hdata_w5_3 htight_w5_3 rev_w5_3_lo rev_w5_3_hi hch hle

theorem price_w5 : AdaptiveCover win5 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (78, 24, 11, 24) at h₀
  change leCap4 (addCap4 s₁ m₁) (155, 49, 23, 49) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 78
  · by_cases hc : s₀.1 ≤ 23
    · left
      refine ⟨(78, 24, 11, 24), (155, 49, 23, 49), (24, 24, 11, 24), (78, 49, 23, 49),
        296638946472264007, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_0_ok, fun hch hle => rev_w5_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (78, 24, 11, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (155, 49, 23, 49)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(54, 24, 11, 24), (155, 49, 23, 49), (78, 24, 11, 24), (78, 49, 23, 49),
        291909966568180555, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_1_ok, fun hch hle => rev_w5_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (54, 24, 11, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (155, 49, 23, 49)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 23
    · left
      refine ⟨(78, 24, 11, 24), (155, 49, 23, 49), (24, 24, 11, 24), (155, 31, 15, 31),
        296638946472264007, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_0_ok, fun hch hle => rev_w5_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (78, 24, 11, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (155, 49, 23, 49)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(54, 24, 11, 24), (155, 49, 23, 49), (78, 24, 11, 24), (155, 31, 15, 31),
        291909966568180555, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_1_ok, fun hch hle => rev_w5_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (54, 24, 11, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (155, 49, 23, 49)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 105
  · right
    refine ⟨(76, 17, 8, 17), (76, 17, 8, 17), (0, 0, 0, 0), (105, 49, 23, 49),
      258184755347249252, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w5_2_ok, fun hch hle => rev_w5_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (76, 17, 8, 17)
      simp only [leCap4]; omega
    · change leCap4 m₁ (76, 17, 8, 17)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 37
  · right
    refine ⟨(76, 17, 8, 17), (76, 17, 8, 17), (0, 0, 0, 0), (155, 37, 18, 37),
      258184755347249252, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w5_2_ok, fun hch hle => rev_w5_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (76, 17, 8, 17)
      simp only [leCap4]; omega
    · change leCap4 m₁ (76, 17, 8, 17)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(49, 11, 5, 11), (49, 11, 5, 11), (0, 0, 0, 0), (155, 49, 23, 49),
    242493569490107322, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w5_3_ok, fun hch hle => rev_w5_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (49, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (49, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
