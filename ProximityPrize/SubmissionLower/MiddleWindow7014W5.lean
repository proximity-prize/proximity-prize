import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w5 : FastRevData :=
  { B := 264571186964870133, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 40036, u1d := 76, u1t := 24, u1u := 10, u1w := 24, u9d := 26, u9t := 7, u9u := 3, u9w := 8, u9a := 398, q1d := 152, q1t := 48, q1u := 20, q1w := 48, A1 := 40036, b00 := 64965199065528, b01 := 13549273131120, b02 := 82365318244440, b03 := 266991992646912, b04 := 0, c10 := 592245386720795, c11 := 17284347978896, c12 := 1010662433973565, c13 := 2456333976923342, c14 := 734194292, m00 := 0, m01 := 166195635935, m02 := 3578801052646, m03 := 10679533360158, m04 := 1857675, m10 := 166195635935, m11 := -56753559571015, m12 := 0, m13 := 56587363935081, m14 := 46, m20 := 3578801052646, m21 := 0, m22 := -138112595643120, m23 := 67266897295238, m24 := 3135095, m30 := 10679533360158, m31 := 56587363935081, m32 := 67266897295238, m33 := -67266897295237, m34 := 8106743, m40 := 1857675, m41 := 46, m42 := 3135095, m43 := 8106743, m44 := 0, e0 := 82310093789933, e1 := 0, e2 := 77579316688042, e3 := 392910169568281, e4 := 67408020, EB := 13592518163806861, p0 := ⟨794305474783, 76, 0, 58, 38649255812825, 44, 51101432690384, 37, 57552197222736, 33, 51242817452841, 30, 78157393594481, 27, 0, 26⟩, p1 := ⟨200709213850521, 24, 0, 17, 0, 13, 0, 11, 0, 10, 0, 9, 106216999814066, 8, 0, 7⟩, p2 := ⟨159740393498334, 10, 0, 7, 0, 6, 0, 5, 169872290456596, 4, 0, 4, 0, 3, 0, 3⟩, p3 := ⟨0, 24, 63869153071662, 18, 150598356112040, 13, 164829206905687, 11, 193709016634338, 10, 280170892079651, 9, 62308647119717, 8, 1734709754555, 8⟩ }

private theorem hdata_w5 : mkFastRevData win5 = data_w5 := by decide +kernel

theorem guards_w5_ok : reverseGuardsBool win5 = true := by decide +kernel

private theorem rev_w5_boxes :
    checkBoxFuel data_w5 274547196469365448 20 0 data_w5.u1d 0 data_w5.u1t 0 data_w5.u1u 0 data_w5.u1w = true := by
  decide +kernel

theorem rev_w5_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win5.ones ⟨1, by decide⟩).1) :
    reverseExpr win5 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w5 rev_w5_boxes hch hle

end Koala7014.MiddleWindowCerts
