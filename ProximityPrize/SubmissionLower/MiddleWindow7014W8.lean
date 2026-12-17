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
  { B := 281901287292966770, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 57816, u1d := 78, u1t := 25, u1u := 10, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 157, q1t := 50, q1u := 21, q1w := 50, A1 := 57816, b00 := 65770490633928, b01 := 13717226367120, b02 := 83386297126440, b03 := 270301555360512, b04 := 0, c10 := 614447326073911, c11 := 23827491886115, c12 := 1029150962960428, c13 := 2523400547433743, c14 := 574457609, m00 := 0, m01 := 222659359736, m02 := 3654773215193, m03 := 10529657145187, m04 := 1405551, m10 := 222659359736, m11 := -56187412791398, m12 := 0, m13 := 55964753431663, m14 := 50858, m20 := 3654773215193, m21 := 0, m22 := -136643594368891, m23 := 66494410576850, m24 := 2534266, m30 := 10529657145187, m31 := 55964753431663, m32 := 66494410576850, m33 := -66494410576849, m34 := 5960475, m40 := 1405551, m41 := 50858, m42 := 2534266, m43 := 5960475, m44 := 0, e0 := 94971768881691, e1 := 0, e2 := 37185814398352, e3 := 281898818721022, e4 := 70747789, EB := 12207600797072476, p0 := ⟨0, 78, 21469397897422, 58, 74268485575353, 47, 82001146702149, 40, 70086302256016, 37, 129959928263563, 33, 69920207676767, 32, 0, 30⟩, p1 := ⟨2892834673082, 25, 2673890496360, 18, 1557388097358, 14, 2895565969517, 13, 2447630724956, 11, 423513584910347, 10, 0, 9, 0, 9⟩, p2 := ⟨0, 10, 0, 8, 99766477359227, 6, 207224024977324, 5, 0, 5, 310564150055439, 4, 183742585802511, 4, 0, 4⟩, p3 := ⟨0, 25, 217532337502779, 18, 185358218876938, 14, 324992242995259, 13, 473379697937747, 11, 0, 10, 670187402293418, 10, 0, 9⟩ }

private theorem hdata_w8 : mkFastRevData win8 = data_w8 := by decide +kernel

theorem guards_w8_ok : reverseGuardsBool win8 = true := by decide +kernel

private theorem rev_w8_boxes :
    checkBoxFuel data_w8 274547196469365448 20 0 data_w8.u1d 0 data_w8.u1t 0 data_w8.u1u 0 data_w8.u1w = true := by
  decide +kernel

theorem rev_w8_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win8.ones ⟨1, by decide⟩).1) :
    reverseExpr win8 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w8 rev_w8_boxes hch hle

end Koala7014.MiddleWindowCerts
