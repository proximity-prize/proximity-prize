import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win10)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w10 : FastRevData :=
  { B := 283533707039700938, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 65630, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 96541, b00 := 66011574008064, b01 := 13767507202560, b02 := 83691951678720, b03 := 271292352454656, b04 := 0, c10 := 585286753158580, c11 := 16035756875039, c12 := 723768464905610, c13 := 2538713293905163, c14 := 509045638, m00 := 0, m01 := 151280695181, m02 := 2995155192059, m03 := 10446133568896, m04 := 1243410, m10 := 151280695181, m11 := -54745785477072, m12 := 0, m13 := 54594504781892, m14 := 33, m20 := 2995155192059, m21 := 0, m22 := -133076431893630, m23 := 65040638350787, m24 := 2171437, m30 := 10446133568896, m31 := 54594504781892, m32 := 65040638350787, m33 := -65040638350786, m34 := 5480489, m40 := 1243410, m41 := 33, m42 := 2171437, m43 := 5480489, m44 := 0, e0 := 0, e1 := 0, e2 := 200249907340328, e3 := 0, e4 := 0, EB := 10728310433632034, p0 := ⟨16303473264373, 77, 46402909260785, 58, 80590905397190, 48, 108848610410445, 42, 71582924795581, 38, 100068371707291, 35, 129556377031743, 33, 0, 30⟩, p1 := ⟨1815303221805, 24, 2269202651142, 18, 1966641614024, 15, 303462739453471, 13, 0, 11, 0, 11, 0, 10, 0, 9⟩, p2 := ⟨33826511516466, 11, 140346351480162, 8, 284967475239106, 6, 0, 5, 160464304109727, 5, 287237682835481, 4, 0, 4, 0, 4⟩, p3 := ⟨3303634694568, 24, 234374679248072, 18, 276971791825143, 15, 208027392994076, 13, 560354689546546, 12, 408382042569229, 11, 581284586104935, 10, 0, 9⟩ }

private theorem hdata_w10 : mkFastRevData win10 = data_w10 := by decide +kernel

theorem guards_w10_ok : reverseGuardsBool win10 = true := by decide +kernel

private theorem rev_w10_boxes :
    checkBoxFuel data_w10 274547196469365448 20 0 data_w10.u1d 0 data_w10.u1t 0 data_w10.u1u 0 data_w10.u1w = true := by
  decide +kernel

theorem rev_w10_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win10.ones ⟨1, by decide⟩).1) :
    reverseExpr win10 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w10 rev_w10_boxes hch hle

end Koala7014.MiddleWindowCerts
