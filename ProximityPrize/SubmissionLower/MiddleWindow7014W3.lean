import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win3)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w3 : FastRevData :=
  { B := 263185846399984600, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 26900, u1d := 74, u1t := 22, u1u := 10, u1w := 23, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 398, q1d := 148, q1t := 45, q1u := 20, q1w := 46, A1 := 76106, b00 := 64285811341128, b01 := 13407578655120, b02 := 81503964982440, b03 := 264199865709312, b04 := 0, c10 := 608660350371574, c11 := 97383805292598, c12 := 847163439896313, c13 := 2547675158372765, c14 := 896706801, m00 := 0, m01 := 358730048231, m02 := 3246566598128, m03 := 11465348168758, m04 := 2367100, m10 := 358730048231, m11 := -60785789582235, m12 := 0, m13 := 60427059534005, m14 := 99215, m20 := 3246566598128, m21 := 0, m22 := -147031382003651, m23 := 71892407702763, m24 := 3264778, m30 := 11465348168758, m31 := 60427059534005, m32 := 71892407702763, m33 := -71892407702762, m34 := 10361216, m40 := 2367100, m41 := 99215, m42 := 3264778, m43 := 10361216, m44 := 0, e0 := 107437087318427, e1 := 0, e2 := 164457910219163, e3 := 364933266497475, e4 := 144564184, EB := 14611902224886916, p0 := ⟨0, 74, 0, 52, 0, 43, 39134925483247, 34, 20766062365559, 31, 42959673924413, 27, 30253662549476, 24, 165501967698634, 22⟩, p1 := ⟨0, 22, 125376261155686, 16, 0, 12, 3916267798169, 10, 0, 9, 0, 8, 0, 7, 0, 7⟩, p2 := ⟨91597100408634, 10, 193341387287677, 7, 0, 5, 0, 4, 0, 4, 0, 3, 0, 3, 52505428999889, 3⟩, p3 := ⟨0, 23, 0, 16, 80111020553522, 13, 0, 10, 268346672640153, 9, 79413492908245, 8, 156869524259652, 7, 522610134075918, 7⟩ }

private theorem hdata_w3 : mkFastRevData win3 = data_w3 := by decide +kernel

theorem guards_w3_ok : reverseGuardsBool win3 = true := by decide +kernel

private theorem rev_w3_boxes :
    checkBoxFuel data_w3 274547196469365448 20 0 data_w3.u1d 0 data_w3.u1t 0 data_w3.u1u 0 data_w3.u1w = true := by
  decide +kernel

theorem rev_w3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win3.ones ⟨1, by decide⟩).1) :
    reverseExpr win3 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w3 rev_w3_boxes hch hle

end Koala7014.MiddleWindowCerts
