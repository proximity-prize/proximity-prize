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
  { B := 266230573493029147, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 41992, u1d := 73, u1t := 22, u1u := 10, u1w := 22, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 398, q1d := 146, q1t := 45, q1u := 21, q1w := 45, A1 := 13152, b00 := 64433044052160, b01 := 0, b02 := 48114675286776, b03 := 288547979885760, b04 := 0, c10 := 581514426625052, c11 := 18076914253987, c12 := 422907335671293, c13 := 2639649034359183, c14 := 1130502376, m00 := 0, m01 := 178979340455, m02 := 1743435419079, m03 := 11929057282225, m04 := 3089630, m10 := 178979340455, m11 := -56565637956683, m12 := 0, m13 := 56386658616229, m14 := 66, m20 := 1743435419079, m21 := 0, m22 := -138374867215985, m23 := 68315715898454, m24 := 2338853, m30 := 11929057282225, m31 := 56386658616229, m32 := 68315715898454, m33 := -68315715898453, m34 := 14006614, m40 := 3089630, m41 := 66, m42 := 2338853, m43 := 14006614, m44 := 0, e0 := 64508929351905, e1 := 0, e2 := 139662210683258, e3 := 253123814175397, e4 := 121388121, EB := 12835297743998373, p0 := ⟨0, 73, 0, 49, 0, 40, 0, 32, 33253433169114, 27, 13422100991881, 25, 16473920005619, 22, 254903262145891, 20⟩, p1 := ⟨127512, 22, 1431833887024, 16, 49242298491279, 12, 0, 10, 678271569125, 8, 0, 7, 0, 7, 0, 6⟩, p2 := ⟨37185299775525, 10, 241700196047380, 7, 0, 5, 0, 4, 0, 4, 18234193847344, 3, 0, 3, 379556186618794, 2⟩, p3 := ⟨0, 22, 0, 16, 0, 12, 0, 10, 0, 8, 69793017257947, 8, 68566481263253, 7, 799567483633699, 6⟩ }

private theorem hdata_w1 : mkFastRevData win1 = data_w1 := by decide +kernel

theorem guards_w1_ok : reverseGuardsBool win1 = true := by decide +kernel

private theorem rev_w1_boxes :
    checkBoxFuel data_w1 274529796612377112 20 0 data_w1.u1d 0 data_w1.u1t 0 data_w1.u1u 0 data_w1.u1w = true := by
  decide +kernel

theorem rev_w1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win1.ones ⟨1, by decide⟩).1) :
    reverseExpr win1 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w1 rev_w1_boxes hch hle

end Koala7014.MiddleWindowCerts
