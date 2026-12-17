import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win9)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w9 : FastRevData :=
  { B := 287437375460820533, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 124192, u1d := 79, u1t := 24, u1u := 11, u1w := 24, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 158, q1t := 49, q1u := 23, q1w := 49, A1 := 31113, b00 := 66618159236160, b01 := 0, b02 := 49746386299176, b03 := 298333495709760, b04 := 0, c10 := 570836184033427, c11 := 15792797177654, c12 := 458986834738809, c13 := 2600465958658513, c14 := 553564635, m00 := 0, m01 := 144888037511, m02 := 1999869927309, m03 := 10565255210140, m04 := 1354951, m10 := 144888037511, m11 := -52564869204163, m12 := 0, m13 := 52419981166653, m14 := 35, m20 := 1999869927309, m21 := 0, m22 := -127970342680891, m23 := 62985236376792, m24 := 1564794, m30 := 10565255210140, m31 := 52419981166653, m32 := 62985236376792, m33 := -62985236376791, m34 := 6193684, m40 := 1354951, m41 := 35, m42 := 1564794, m43 := 6193684, m44 := 0, e0 := 0, e1 := 0, e2 := 263760877025678, e3 := 0, e4 := 0, EB := 10094153398341282, p0 := ⟨10115858086407, 79, 64824681906508, 58, 64161259950267, 48, 92534734226294, 41, 83946943633958, 37, 85055244561751, 35, 118798381685945, 33, 0, 30⟩, p1 := ⟨48686584760407, 24, 0, 18, 0, 15, 0, 13, 0, 12, 0, 11, 0, 10, 0, 9⟩, p2 := ⟨35866700491792, 11, 225294423537464, 8, 88580085900416, 7, 52491855023794, 6, 192535904970202, 5, 339002551906353, 5, 0, 4, 0, 4⟩, p3 := ⟨0, 24, 179434509921141, 18, 239321003556934, 15, 414789356616417, 13, 372815737045117, 12, 323575301571224, 11, 488191742504657, 10, 0, 9⟩ }

private theorem hdata_w9 : mkFastRevData win9 = data_w9 := by decide +kernel

theorem guards_w9_ok : reverseGuardsBool win9 = true := by decide +kernel

private theorem rev_w9_boxes :
    checkBoxFuel data_w9 274529796612377112 20 0 data_w9.u1d 0 data_w9.u1t 0 data_w9.u1u 0 data_w9.u1w = true := by
  decide +kernel

theorem rev_w9_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win9.ones ⟨1, by decide⟩).1) :
    reverseExpr win9 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w9 rev_w9_boxes hch hle

end Koala7014.MiddleWindowCerts
