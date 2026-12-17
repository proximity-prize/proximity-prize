import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win4)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w4 : FastRevData :=
  { B := 261297825534797801, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 33267, u1d := 73, u1t := 23, u1u := 10, u1w := 23, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 398, q1d := 147, q1t := 46, q1u := 21, q1w := 47, A1 := 39270, b00 := 64625058813328, b01 := 13478332793120, b02 := 81934075663440, b03 := 265594094618112, b04 := 0, c10 := 606319579758247, c11 := 100810612917726, c12 := 729279774775385, c13 := 2507141979191195, c14 := 821323490, m00 := 0, m01 := 423473051617, m02 := 3042586833298, m03 := 11124707470160, m04 := 2145271, m10 := 423473051617, m11 := -58457864317319, m12 := 0, m13 := 58034391265704, m14 := 138616, m20 := 3042586833298, m21 := 0, m22 := -141360784305022, m23 := 69159098735863, m24 := 3013499, m30 := 11124707470160, m31 := 58034391265704, m32 := 69159098735863, m33 := -69159098735862, m34 := 9283168, m40 := 2145271, m41 := 138616, m42 := 3013499, m43 := 9283168, m44 := 0, e0 := 104428973098298, e1 := 0, e2 := 0, e3 := 386865426802434, e4 := 138824192, EB := 14052191083028684, p0 := ⟨0, 73, 765107232525, 54, 7917255637059, 44, 52335019504151, 36, 42800746336507, 31, 43952181767257, 28, 46872539136240, 26, 73337927310999, 24⟩, p1 := ⟨0, 23, 0, 17, 0, 13, 0, 11, 0, 10, 0, 9, 0, 8, 0, 7⟩, p2 := ⟨322072586541364, 10, 209831386848625, 7, 0, 5, 0, 5, 0, 4, 21032963621377, 3, 116443051019071, 3, 0, 3⟩, p3 := ⟨0, 23, 0, 17, 139236135949961, 13, 116462836573439, 11, 144502577829859, 10, 171354822360374, 9, 210833560593503, 8, 216648945742482, 7⟩ }

private theorem hdata_w4 : mkFastRevData win4 = data_w4 := by decide +kernel

theorem guards_w4_ok : reverseGuardsBool win4 = true := by decide +kernel

private theorem rev_w4_boxes :
    checkBoxFuel data_w4 274547196469365448 20 0 data_w4.u1d 0 data_w4.u1t 0 data_w4.u1u 0 data_w4.u1w = true := by
  decide +kernel

theorem rev_w4_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win4.ones ⟨1, by decide⟩).1) :
    reverseExpr win4 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w4 rev_w4_boxes hch hle

end Koala7014.MiddleWindowCerts
