import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win2)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w2 : FastRevData :=
  { B := 265296136651369693, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 22579, u1d := 72, u1t := 22, u1u := 10, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 398, q1d := 145, q1t := 45, q1u := 20, q1w := 46, A1 := 23293, b00 := 64044038318128, b01 := 13357153985120, b02 := 81197436067440, b03 := 263206234317312, b04 := 0, c10 := 599931080336874, c11 := 142754557319035, c12 := 860689624554543, c13 := 2398790186132872, c14 := 1013465597, m00 := 0, m01 := 834610504718, m02 := 3526194578701, m03 := 10691010751938, m04 := 2714183, m10 := 834610504718, m11 := -60113637190003, m12 := 0, m13 := 59279026685287, m14 := 621653, m20 := 3526194578701, m21 := 0, m22 := -143466269453149, m23 := 69970037437225, m24 := 4081810, m30 := 10691010751938, m31 := 59279026685287, m32 := 69970037437225, m33 := -69970037437224, m34 := 11093446, m40 := 2714183, m41 := 621653, m42 := 4081810, m43 := 11093446, m44 := 0, e0 := 81240334926067, e1 := 0, e2 := 258391399219968, e3 := 251344308714328, e4 := 131741522, EB := 13705422922833386, p0 := ⟨0, 72, 0, 52, 0, 41, 15870868909748, 34, 3998468867434, 29, 41459901354161, 25, 24376452025391, 23, 204899562263600, 21⟩, p1 := ⟨142813478032261, 22, 0, 15, 0, 13, 0, 10, 0, 9, 0, 8, 0, 7, 0, 6⟩, p2 := ⟨113976691940051, 10, 156410895581576, 7, 0, 5, 37554049390313, 4, 0, 3, 0, 3, 0, 3, 68929556197286, 2⟩, p3 := ⟨0, 23, 0, 16, 0, 13, 77586907551859, 10, 138041286104350, 9, 85259862726335, 8, 91924570275644, 7, 732493066655663, 6⟩ }

private theorem hdata_w2 : mkFastRevData win2 = data_w2 := by decide +kernel

theorem guards_w2_ok : reverseGuardsBool win2 = true := by decide +kernel

private theorem rev_w2_boxes :
    checkBoxFuel data_w2 274547196469365448 20 0 data_w2.u1d 0 data_w2.u1t 0 data_w2.u1u 0 data_w2.u1w = true := by
  decide +kernel

theorem rev_w2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win2.ones ⟨1, by decide⟩).1) :
    reverseExpr win2 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w2 rev_w2_boxes hch hle

end Koala7014.MiddleWindowCerts
