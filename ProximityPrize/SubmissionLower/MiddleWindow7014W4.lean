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
  { B := 264246701604301283, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 72202, u1d := 74, u1t := 23, u1u := 11, u1w := 23, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 398, q1d := 148, q1t := 47, q1u := 22, q1w := 47, A1 := 14824, b00 := 65263506156160, b01 := 0, b02 := 48734813836176, b03 := 292267005829760, b04 := 0, c10 := 583988995608933, c11 := 18076914112331, c12 := 384851106741038, c13 := 2614788161459913, c14 := 841115539, m00 := 0, m01 := 178979340455, m02 := 1486974966839, m03 := 11549591130950, m04 := 2208189, m10 := 178979340455, m11 := -54453333870075, m12 := 0, m13 := 54274354529621, m14 := 49, m20 := 1486974966839, m21 := 0, m22 := -133134866287978, m23 := 65823945660571, m24 := 1377762, m30 := 11549591130950, m31 := 54274354529621, m32 := 65823945660571, m33 := -65823945660570, m34 := 10297673, m40 := 2208189, m41 := 49, m42 := 1377762, m43 := 10297673, m44 := 0, e0 := 82146267238330, e1 := 1611008549064, e2 := 53043078698514, e3 := 366505387774896, e4 := 121027214, EB := 13081966327083027, p0 := ⟨0, 74, 8501704481462, 53, 30391871523144, 43, 36374574192622, 36, 41131297483406, 32, 46803760696759, 28, 28012631632394, 26, 76399601038860, 23⟩, p1 := ⟨1252855028229, 23, 1610814025287, 17, 1073876033763, 13, 1431834713399, 11, 536939130039, 10, 1431833668131, 9, 715918529784, 8, 0, 7⟩, p2 := ⟨187057676309433, 11, 132558635767831, 7, 0, 6, 0, 5, 108634123162472, 4, 0, 4, 0, 3, 199871230320844, 3⟩, p3 := ⟨0, 23, 0, 17, 76471910127871, 13, 150626509129284, 11, 90190420118985, 10, 274761965212507, 9, 117033950345730, 8, 82555493524027, 7⟩ }

private theorem hdata_w4 : mkFastRevData win4 = data_w4 := by decide +kernel

theorem guards_w4_ok : reverseGuardsBool win4 = true := by decide +kernel

private theorem rev_w4_boxes :
    checkBoxFuel data_w4 274529796612377112 20 0 data_w4.u1d 0 data_w4.u1t 0 data_w4.u1u 0 data_w4.u1w = true := by
  decide +kernel

theorem rev_w4_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win4.ones ⟨1, by decide⟩).1) :
    reverseExpr win4 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w4 rev_w4_boxes hch hle

end Koala7014.MiddleWindowCerts
