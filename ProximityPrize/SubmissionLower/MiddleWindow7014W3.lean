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
  { B := 261421797522539417, u0d := 139, u0t := 43, u0u := 20, u0w := 43, u0a := 7771, u1d := 73, u1t := 23, u1u := 10, u1w := 23, u9d := 22, u9t := 7, u9u := 3, u9w := 7, u9a := 398, q1d := 147, q1t := 46, q1u := 21, q1w := 46, A1 := 24166, b00 := 64920907172160, b01 := 0, b02 := 49749173430840, b03 := 299200702619520, b04 := 0, c10 := 575920993817313, c11 := 16570505290413, c12 := 477311388483529, c13 := 2573474993593896, c14 := 906517869, m00 := 0, m01 := 164064395417, m02 := 1668018491861, m03 := 11593194480736, m04 := 2428917, m10 := 164064395417, m11 := -55346633737722, m12 := 0, m13 := 55182569342306, m14 := 56, m20 := 1668018491861, m21 := 0, m22 := -135219546137941, m23 := 66775763823041, m24 := 1572591, m30 := 11593194480736, m31 := 55182569342306, m32 := 66775763823041, m33 := -66775763823040, m34 := 11226962, m40 := 2428917, m41 := 56, m42 := 1572591, m43 := 11226962, m44 := 0, e0 := 83914544204556, e1 := 1312739140992, e2 := 49839401506201, e3 := 356720212091961, e4 := 127096396, EB := 13240642252969320, p0 := ⟨0, 73, 0, 51, 11356188188340, 42, 21976888347711, 35, 36463404657095, 30, 41066511520699, 27, 28299424760941, 24, 150423793117271, 22⟩, p1 := ⟨820321974061, 23, 1476578481481, 16, 1148450748319, 13, 164065422457, 11, 1476578569401, 9, 492193172867, 8, 984386396470, 7, 820321720045, 7⟩, p2 := ⟨0, 10, 200993037488595, 7, 0, 5, 0, 5, 0, 4, 55146749537963, 3, 0, 3, 289042202251163, 3⟩, p3 := ⟨0, 23, 0, 16, 30915231603419, 13, 72046588894564, 11, 173381781966650, 9, 94689802895853, 8, 163943804483466, 7, 339862661448172, 7⟩ }

private theorem hdata_w3 : mkFastRevData win3 = data_w3 := by decide +kernel

theorem guards_w3_ok : reverseGuardsBool win3 = true := by decide +kernel

private theorem rev_w3_boxes :
    checkBoxFuel data_w3 274529796612377112 20 0 data_w3.u1d 0 data_w3.u1t 0 data_w3.u1u 0 data_w3.u1w = true := by
  decide +kernel

theorem rev_w3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win3.ones ⟨1, by decide⟩).1) :
    reverseExpr win3 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w3 rev_w3_boxes hch hle

end Koala7014.MiddleWindowCerts
