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
  { B := 288039958359425957, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 126830, u1d := 78, u1t := 24, u1u := 11, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 156, q1t := 49, q1u := 23, q1w := 50, A1 := 51684, b00 := 66684523325760, b01 := 0, b02 := 49795942961736, b03 := 298630691415360, b04 := 0, c10 := 575417385077615, c11 := 67107598043056, c12 := 475580135464699, c13 := 2494818490495082, c14 := 534207312, m00 := 0, m01 := 147018743945, m02 := 1712117502623, m03 := 10575346349898, m04 := 1304980, m10 := 147018743945, m11 := -51523609479313, m12 := 0, m13 := 51376590735369, m14 := 33, m20 := 1712117502623, m21 := 0, m22 := -125615991673154, m23 := 61951937085267, m24 := 1175592, m30 := 10575346349898, m31 := 51376590735369, m32 := 61951937085267, m33 := -61951937085266, m34 := 6071806, m40 := 1304980, m41 := 33, m42 := 1175592, m43 := 6071806, m44 := 0, e0 := 0, e1 := 0, e2 := 357610589107571, e3 := 0, e4 := 0, EB := 9819291442935738, p0 := ⟨3802945675194, 78, 59892832477508, 58, 79314905863994, 49, 62494846833934, 42, 113411654576656, 37, 90125467065600, 35, 99871960909757, 33, 0, 30⟩, p1 := ⟨0, 24, 0, 18, 0, 15, 0, 13, 0, 12, 0, 11, 0, 10, 0, 9⟩, p2 := ⟨0, 11, 199790857326612, 8, 187432239489135, 7, 0, 6, 220795454753571, 5, 135993706172461, 5, 0, 4, 0, 4⟩, p3 := ⟨54200714465250, 25, 243861283882283, 18, 292100928493496, 15, 424791944385237, 13, 262071934480277, 12, 440787610663305, 11, 524505828915609, 10, 0, 9⟩ }

private theorem hdata_w10 : mkFastRevData win10 = data_w10 := by decide +kernel

theorem guards_w10_ok : reverseGuardsBool win10 = true := by decide +kernel

private theorem rev_w10_boxes :
    checkBoxFuel data_w10 274529796612377112 20 0 data_w10.u1d 0 data_w10.u1t 0 data_w10.u1u 0 data_w10.u1w = true := by
  decide +kernel

theorem rev_w10_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win10.ones ⟨1, by decide⟩).1) :
    reverseExpr win10 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w10 rev_w10_boxes hch hle

end Koala7014.MiddleWindowCerts
