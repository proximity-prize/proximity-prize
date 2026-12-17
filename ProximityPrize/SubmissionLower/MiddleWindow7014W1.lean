import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w1 : FastRevData :=
  { B := 264583129158009256, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 18433, u1d := 72, u1t := 22, u1u := 10, u1w := 22, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 398, q1d := 144, q1t := 44, q1u := 20, q1w := 45, A1 := 26355, b00 := 63802720795128, b01 := 13306824315120, b02 := 80891484652440, b03 := 262214474925312, b04 := 0, c10 := 578572973706976, c11 := 91902001768314, c12 := 747979918153350, c13 := 2424799460095048, c14 := 1135348933, m00 := 0, m01 := 337306243208, m02 := 3238656865950, m03 := 11086165276990, m04 := 3070546, m10 := 337306243208, m11 := -58505419384760, m12 := 0, m13 := 58168113141553, m14 := 123860, m20 := 3238656865950, m21 := 0, m22 := -141747213703033, m23 := 69254278418542, m24 := 4366333, m30 := 11086165276990, m31 := 58168113141553, m32 := 69254278418542, m33 := -69254278418541, m34 := 13342533, m40 := 3070546, m41 := 123860, m42 := 4366333, m43 := 13342533, m44 := 0, e0 := 79638933324468, e1 := 0, e2 := 244945149957464, e3 := 236588938214863, e4 := 144686407, EB := 13073930118672601, p0 := ⟨0, 72, 0, 49, 0, 39, 29368672508814, 33, 0, 28, 32860029428512, 24, 0, 22, 248864363275206, 20⟩, p1 := ⟨0, 22, 0, 15, 113599948418214, 12, 14293698695911, 9, 0, 8, 0, 7, 0, 6, 0, 6⟩, p2 := ⟨0, 10, 162246865425262, 7, 0, 5, 0, 4, 0, 4, 37812476180894, 3, 0, 3, 279546530827767, 2⟩, p3 := ⟨0, 22, 0, 15, 0, 12, 0, 10, 145945247891555, 9, 0, 7, 151575885568060, 7, 849502673297791, 6⟩ }

private theorem hdata_w1 : mkFastRevData win1 = data_w1 := by decide +kernel

theorem guards_w1_ok : reverseGuardsBool win1 = true := by decide +kernel

private theorem rev_w1_boxes :
    checkBoxFuel data_w1 274547196469365448 20 0 data_w1.u1d 0 data_w1.u1t 0 data_w1.u1u 0 data_w1.u1w = true := by
  decide +kernel

theorem rev_w1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win1.ones ⟨1, by decide⟩).1) :
    reverseExpr win1 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w1 rev_w1_boxes hch hle

end Koala7014.MiddleWindowCerts
