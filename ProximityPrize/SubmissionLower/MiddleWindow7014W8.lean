import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win8)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w8 : FastRevData :=
  { B := 283065631088349949, u0d := 138, u0t := 43, u0u := 20, u0w := 44, u0a := 13791, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 45966, b00 := 69235895189832, b01 := 13717226367120, b02 := 66997821414144, b03 := 286690031072808, b04 := 0, c10 := 578835563969795, c11 := 15584045475650, c12 := 584187290009522, c13 := 2534077385533586, c14 := 578832812, m00 := 0, m01 := 147019281329, m02 := 2011453968469, m03 := 10761489429812, m04 := 1449981, m10 := 147019281329, m11 := -52706191497118, m12 := 0, m13 := 52559172215790, m14 := 36, m20 := 2011453968469, m21 := 0, m22 := -128652777259668, m23 := 63320661645601, m24 := 1318453, m30 := 10761489429812, m31 := 52559172215790, m32 := 63320661645601, m33 := -63320661645600, m34 := 6634247, m40 := 1449981, m41 := 36, m42 := 1318453, m43 := 6634247, m44 := 0, e0 := 58712572784517, e1 := 441199419963, e2 := 93555301982679, e3 := 175264474434732, e4 := 48499213, EB := 11103480354441168, p0 := ⟨16030691761923, 77, 46200134702738, 57, 66915469521696, 47, 74365427771874, 41, 59525849709701, 37, 99313182000356, 33, 98581383638642, 32, 0, 29⟩, p1 := ⟨1617148063363, 24, 1764224896272, 18, 1617206160211, 15, 1617206224507, 13, 1323169660449, 11, 2352299013992, 10, 1029131473691, 10, 0, 9⟩, p2 := ⟨46422686813819, 11, 109640779937060, 8, 0, 6, 46310086214618, 6, 33685608581781, 5, 506187282705430, 4, 155189899229838, 4, 0, 4⟩, p3 := ⟨0, 24, 179727088695215, 18, 325779243163360, 15, 330616233938717, 13, 290191719946429, 11, 322942150599335, 10, 330478818669983, 10, 0, 9⟩ }

private theorem hdata_w8 : mkFastRevData win8 = data_w8 := by decide +kernel

theorem guards_w8_ok : reverseGuardsBool win8 = true := by decide +kernel

private theorem rev_w8_boxes :
    checkBoxFuel data_w8 274529796612377112 20 0 data_w8.u1d 0 data_w8.u1t 0 data_w8.u1u 0 data_w8.u1w = true := by
  decide +kernel

theorem rev_w8_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win8.ones ⟨1, by decide⟩).1) :
    reverseExpr win8 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w8 rev_w8_boxes hch hle

end Koala7014.MiddleWindowCerts
