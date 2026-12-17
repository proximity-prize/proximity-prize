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
  { B := 272399972311341528, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 47246, u1d := 79, u1t := 23, u1u := 10, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 398, q1d := 158, q1t := 47, q1u := 21, q1w := 50, A1 := 47246, b00 := 65306232097728, b01 := 13620399669120, b02 := 82797692725440, b03 := 268393559795712, b04 := 0, c10 := 605582269871814, c11 := 244341060485491, c12 := 999598351921258, c13 := 2299043383585165, c14 := 694285777, m00 := 0, m01 := 689541647348, m02 := 3444512177089, m03 := 10015180923256, m04 := 1693489, m10 := 689541647348, m11 := -56620009966687, m12 := 0, m13 := 55930468319341, m14 := 222933, m20 := 3444512177089, m21 := 0, m22 := -135335810662281, m23 := 65945649242597, m24 := 2857168, m30 := 10015180923256, m31 := 55930468319341, m32 := 65945649242597, m33 := -65945649242596, m34 := 7124725, m40 := 1693489, m41 := 222933, m42 := 2857168, m43 := 7124725, m44 := 0, e0 := 13209285331610, e1 := 0, e2 := 94787488422979, e3 := 0, e4 := 0, EB := 11919995909797921, p0 := ⟨0, 79, 7753833719201, 56, 34123734972937, 45, 65716971323120, 38, 63603737487161, 34, 51979798012726, 31, 86047408420859, 29, 0, 27⟩, p1 := ⟨3723516061906, 23, 0, 17, 0, 14, 0, 12, 0, 11, 0, 10, 0, 9, 0, 8⟩, p2 := ⟨0, 10, 0, 8, 0, 6, 196164355087173, 5, 86169243967080, 4, 0, 4, 30057882818164, 4, 0, 3⟩, p3 := ⟨0, 25, 232035569135820, 18, 229333594823536, 14, 180008360535239, 12, 270095005311091, 11, 317267063748306, 10, 292070061390295, 9, 0, 8⟩ }

private theorem hdata_w6 : mkFastRevData win6 = data_w6 := by decide +kernel

theorem guards_w6_ok : reverseGuardsBool win6 = true := by decide +kernel

private theorem rev_w6_boxes :
    checkBoxFuel data_w6 274547196469365448 20 0 data_w6.u1d 0 data_w6.u1t 0 data_w6.u1u 0 data_w6.u1w = true := by
  decide +kernel

theorem rev_w6_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win6.ones ⟨1, by decide⟩).1) :
    reverseExpr win6 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w6 rev_w6_boxes hch hle

end Koala7014.MiddleWindowCerts
