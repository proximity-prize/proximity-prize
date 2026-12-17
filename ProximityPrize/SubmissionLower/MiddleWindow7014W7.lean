import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w7 : FastRevData :=
  { B := 283923479111945944, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 52690, u1d := 81, u1t := 24, u1u := 10, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 398, q1d := 163, q1t := 48, q1u := 21, q1w := 51, A1 := 52690, b00 := 65550373720728, b01 := 13671318339120, b02 := 83107224640440, b03 := 269396925587712, b04 := 0, c10 := 638223089756550, c11 := 263129938814224, c12 := 1175931306778006, c13 := 2420445988084546, c14 := 644538283, m00 := 0, m01 := 747895944300, m02 := 3891475930290, m03 := 10206337768321, m04 := 1515729, m10 := 747895944300, m11 := -59784860934663, m12 := 0, m13 := 59036964990364, m14 := 208963, m20 := 3891475930290, m21 := 0, m22 := -142378081447657, m23 := 69243302758685, m24 := 2884796, m30 := 10206337768321, m31 := 59036964990364, m32 := 69243302758685, m33 := -69243302758684, m34 := 6409093, m40 := 1515729, m41 := 208963, m42 := 2884796, m43 := 6409093, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 11501237493509803, p0 := ⟨0, 81, 15381472568679, 59, 35391372748842, 47, 74242808504273, 40, 68591088298463, 35, 120087289172693, 33, 65231414428968, 31, 0, 28⟩, p1 := ⟨0, 24, 0, 17, 0, 14, 0, 12, 0, 11, 89484566566985, 10, 0, 9, 0, 9⟩, p2 := ⟨71234876929616, 10, 0, 7, 0, 6, 42740849054027, 5, 117410454031474, 4, 102614749945414, 4, 169434366256270, 4, 0, 3⟩, p3 := ⟨0, 25, 92274101830379, 18, 433137171591859, 15, 222479453684360, 12, 348112971724881, 11, 144821341593898, 10, 570706785233990, 9, 0, 9⟩ }

private theorem hdata_w7 : mkFastRevData win7 = data_w7 := by decide +kernel

theorem guards_w7_ok : reverseGuardsBool win7 = true := by decide +kernel

private theorem rev_w7_boxes :
    checkBoxFuel data_w7 274547196469365448 20 0 data_w7.u1d 0 data_w7.u1t 0 data_w7.u1u 0 data_w7.u1w = true := by
  decide +kernel

theorem rev_w7_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win7.ones ⟨1, by decide⟩).1) :
    reverseExpr win7 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w7 rev_w7_boxes hch hle

end Koala7014.MiddleWindowCerts
