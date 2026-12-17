import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win0)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w0 : FastRevData :=
  { B := 282447942901167194, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 18433, u1d := 72, u1t := 22, u1u := 10, u1w := 22, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 398, q1d := 144, q1t := 44, q1u := 20, q1w := 45, A1 := 26355, b00 := 63537797622328, b01 := 13251571403120, b02 := 80555605108440, b03 := 261125701754112, b04 := 0, c10 := 620304413408637, c11 := 93228116910768, c12 := 696740155402859, c13 := 2614515360882952, c14 := 1283329028, m00 := 0, m01 := 325227461515, m02 := 2675438934911, m03 := 12275392840150, m04 := 3526792, m10 := 325227461515, m11 := -61027166021123, m12 := 0, m13 := 60701938559609, m14 := 130230, m20 := 2675438934911, m21 := 0, m22 := -148630101734427, m23 := 72977331399759, m24 := 3759078, m30 := 12275392840150, m31 := 60701938559609, m32 := 72977331399759, m33 := -72977331399758, m34 := 15434653, m40 := 3526792, m41 := 130230, m42 := 3759078, m43 := 15434653, m44 := 0, e0 := 85768537308679, e1 := 0, e2 := 245517187749522, e3 := 255951641195269, e4 := 162396946, EB := 13656823592926864, p0 := ⟨0, 72, 0, 49, 0, 39, 37836701468568, 33, 0, 28, 35759960211930, 24, 0, 22, 263102432807474, 20⟩, p1 := ⟨0, 22, 0, 15, 118319043329004, 12, 14366943093100, 9, 0, 8, 0, 7, 0, 6, 0, 6⟩, p2 := ⟨0, 10, 166422986491763, 7, 0, 5, 0, 4, 0, 4, 27073768347416, 3, 0, 3, 265113650278146, 2⟩, p3 := ⟨0, 22, 0, 15, 0, 12, 0, 10, 183525215563307, 9, 0, 7, 164798643086254, 7, 900148676434422, 6⟩ }

private theorem hdata_w0 : mkFastRevData win0 = data_w0 := by decide +kernel

theorem guards_w0_ok : reverseGuardsBool win0 = true := by decide +kernel

private theorem rev_w0_boxes :
    checkBoxFuel data_w0 274547196469365448 20 0 data_w0.u1d 0 data_w0.u1t 0 data_w0.u1u 0 data_w0.u1w = true := by
  decide +kernel

theorem rev_w0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win0.ones ⟨1, by decide⟩).1) :
    reverseExpr win0 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w0 rev_w0_boxes hch hle

end Koala7014.MiddleWindowCerts
