import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w7 : FastRevData :=
  { B := 273779831509781675, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 107689, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 398, q1d := 154, q1t := 48, q1u := 23, q1w := 49, A1 := 25598, b00 := 66197962484160, b01 := 0, b02 := 49432608941976, b03 := 296451745037760, b04 := 0, c10 := 586044067290300, c11 := 68798600980346, c12 := 335979120519740, c13 := 2612398192659312, c14 := 608536076, m00 := 0, m01 := 149149450379, m02 := 1092332281674, m03 := 11300452490737, m04 := 1526649, m10 := 149149450379, m11 := -53137907717826, m12 := 0, m13 := 52988758267448, m14 := 38, m20 := 1092332281674, m21 := 0, m22 := -129670753798040, m23 := 64289210758184, m24 := 623461, m30 := 11300452490737, m31 := 52988758267448, m32 := 64289210758184, m33 := -64289210758183, m34 := 7328384, m40 := 1526649, m41 := 38, m42 := 623461, m43 := 7328384, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 10454003324774323, p0 := ⟨0, 77, 52002921319588, 57, 48329526960942, 46, 67207763862092, 39, 62640253483279, 36, 84654346859547, 32, 85284137175708, 31, 0, 28⟩, p1 := ⟨0, 24, 0, 18, 0, 15, 0, 12, 0, 11, 0, 10, 0, 9, 0, 9⟩, p2 := ⟨246255575344368, 11, 7973237807463, 8, 45434043742893, 6, 104806506014701, 5, 180658129168513, 5, 192992056886403, 4, 308589138584026, 4, 0, 3⟩, p3 := ⟨0, 24, 135176975263133, 18, 192633412365554, 15, 358292284977441, 12, 198031022932865, 11, 378439246227142, 10, 212714704190648, 9, 0, 9⟩ }

private theorem hdata_w7 : mkFastRevData win7 = data_w7 := by decide +kernel

theorem guards_w7_ok : reverseGuardsBool win7 = true := by decide +kernel

private theorem rev_w7_boxes :
    checkBoxFuel data_w7 274529796612377112 20 0 data_w7.u1d 0 data_w7.u1t 0 data_w7.u1u 0 data_w7.u1w = true := by
  decide +kernel

theorem rev_w7_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win7.ones ⟨1, by decide⟩).1) :
    reverseExpr win7 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w7 rev_w7_boxes hch hle

end Koala7014.MiddleWindowCerts
