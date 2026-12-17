import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win6)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w6 : FastRevData :=
  { B := 268734783699526290, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 98167, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 398, q1d := 152, q1t := 48, q1u := 23, q1w := 48, A1 := 34594, b00 := 65951408924160, b01 := 0, b02 := 49248497750976, b03 := 295347613877760, b04 := 0, c10 := 586529062827700, c11 := 16841105072586, c12 := 317942672462531, c13 := 2683327987476152, c14 := 670094255, m00 := 0, m01 := 161933688983, m02 := 1452178965148, m03 := 11360357977524, m04 := 1703956, m10 := 161933688983, m11 := -54087385770897, m12 := 0, m13 := 53925452081915, m14 := 41, m20 := 1452178965148, m21 := 0, m22 := -132023799084023, m23 := 65285810059439, m24 := 1155283, m30 := 11360357977524, m31 := 53925452081915, m32 := 65285810059439, m33 := -65285810059438, m34 := 8010825, m40 := 1703956, m41 := 41, m42 := 1155283, m43 := 8010825, m44 := 0, e0 := 0, e1 := 0, e2 := 86952184764535, e3 := 0, e4 := 0, EB := 11434696697519774, p0 := ⟨0, 76, 28165230763064, 55, 47924204917752, 46, 71494588709210, 38, 61717497955612, 35, 50015147534829, 31, 104912998981951, 29, 0, 27⟩, p1 := ⟨49782843164981, 24, 0, 17, 0, 14, 0, 12, 0, 11, 0, 10, 0, 9, 0, 8⟩, p2 := ⟨35111746813841, 11, 269747458063786, 8, 40071055086773, 6, 127645783761753, 5, 178580369750765, 5, 0, 4, 190730379321794, 4, 0, 3⟩, p3 := ⟨0, 24, 15422040776695, 17, 159142058873453, 14, 298480496984300, 12, 178166172068379, 11, 300832182908750, 10, 349930287097114, 9, 0, 8⟩ }

private theorem hdata_w6 : mkFastRevData win6 = data_w6 := by decide +kernel

theorem guards_w6_ok : reverseGuardsBool win6 = true := by decide +kernel

private theorem rev_w6_boxes :
    checkBoxFuel data_w6 274529796612377112 20 0 data_w6.u1d 0 data_w6.u1t 0 data_w6.u1u 0 data_w6.u1w = true := by
  decide +kernel

theorem rev_w6_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win6.ones ⟨1, by decide⟩).1) :
    reverseExpr win6 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w6 rev_w6_boxes hch hle

end Koala7014.MiddleWindowCerts
