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
  { B := 261432495271430167, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 50732, u1d := 72, u1t := 23, u1u := 10, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 398, q1d := 145, q1t := 46, q1u := 21, q1w := 46, A1 := 11570, b00 := 64676745612160, b01 := 0, b02 := 48296656777776, b03 := 289639339045760, b04 := 0, c10 := 566217259425941, c11 := 17929895324641, c12 := 505129747236690, c13 := 2475122368805796, c14 := 1000886552, m00 := 0, m01 := 181110046889, m02 := 1978479391353, m03 := 11224063660827, m04 := 2696773, m10 := 181110046889, m11 := -53899857266241, m12 := 0, m13 := 53718747219353, m14 := 59, m20 := 1978479391353, m21 := 0, m22 := -131864101151710, m23 := 64942810880179, m24 := 2338738, m30 := 11224063660827, m31 := 53718747219353, m32 := 64942810880179, m33 := -64942810880178, m34 := 12189966, m40 := 2696773, m41 := 59, m42 := 2338738, m43 := 12189966, m44 := 0, e0 := 60899518436468, e1 := 0, e2 := 141025448900808, e3 := 253785165288860, e4 := 111818398, EB := 12391367826699229, p0 := ⟨0, 72, 0, 50, 0, 41, 23739747433145, 34, 12201789115433, 29, 25204777548997, 25, 34013756225422, 23, 189703974483081, 21⟩, p1 := ⟨48633149294771, 23, 0, 16, 1429433733350, 13, 0, 10, 0, 9, 0, 8, 0, 7, 0, 6⟩, p2 := ⟨0, 10, 125593853798200, 7, 0, 5, 20564818223774, 4, 0, 4, 0, 3, 337827706886480, 3, 98972303700785, 2⟩, p3 := ⟨0, 23, 0, 16, 0, 13, 63772469542810, 10, 74026343341514, 9, 98894396265489, 8, 28359214918783, 7, 641698875748627, 6⟩ }

private theorem hdata_w2 : mkFastRevData win2 = data_w2 := by decide +kernel

theorem guards_w2_ok : reverseGuardsBool win2 = true := by decide +kernel

private theorem rev_w2_boxes :
    checkBoxFuel data_w2 274529796612377112 20 0 data_w2.u1d 0 data_w2.u1t 0 data_w2.u1u 0 data_w2.u1w = true := by
  decide +kernel

theorem rev_w2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win2.ones ⟨1, by decide⟩).1) :
    reverseExpr win2 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w2 rev_w2_boxes hch hle

end Koala7014.MiddleWindowCerts
