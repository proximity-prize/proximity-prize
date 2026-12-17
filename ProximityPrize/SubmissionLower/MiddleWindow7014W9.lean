import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win9)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w9 : FastRevData :=
  { B := 287031100895797411, u0d := 137, u0t := 42, u0u := 19, u0w := 43, u0a := 62565, u1d := 78, u1t := 25, u1u := 10, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 398, q1d := 157, q1t := 50, q1u := 21, q1w := 50, A1 := 68064, b00 := 65966459852328, b01 := 13758098103120, b02 := 83634754258440, b03 := 271106943674112, b04 := 0, c10 := 603459293712314, c11 := 22802076623656, c12 := 976059459610927, c13 := 2507482549245808, c14 := 536821800, m00 := 0, m01 := 213071181583, m02 := 3291834857763, m03 := 10471776186931, m04 := 1298679, m10 := 213071181583, m11 := -55770363693331, m12 := 0, m13 := 55557292511749, m14 := 50838, m20 := 3291834857763, m21 := 0, m22 := -135349972255119, m23 := 66029068698679, m24 := 2018239, m30 := 10471776186931, m31 := 55557292511749, m32 := 66029068698679, m33 := -66029068698678, m34 := 5760088, m40 := 1298679, m41 := 50838, m42 := 2018239, m43 := 5760088, m44 := 0, e0 := 22001718053122, e1 := 0, e2 := 0, e3 := 42048250471516, e4 := 0, EB := 11084219596915161, p0 := ⟨648933771002, 78, 46359336306714, 59, 82306010577838, 48, 86549477050615, 42, 113739653810128, 37, 56080732224614, 35, 126119243553400, 32, 0, 31⟩, p1 := ⟨3408976118623, 25, 1915872421885, 18, 2769959687256, 15, 1278119287134, 13, 319669314312375, 12, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨210048541059083, 10, 0, 7, 138410106425092, 6, 0, 5, 79071561784437, 5, 211107082172516, 4, 354056048574505, 4, 0, 4⟩, p3 := ⟨0, 25, 192358981849132, 18, 301707068074471, 15, 418968172548791, 13, 180408984511515, 12, 522827210353254, 11, 509307428320517, 10, 0, 9⟩ }

private theorem hdata_w9 : mkFastRevData win9 = data_w9 := by decide +kernel

theorem guards_w9_ok : reverseGuardsBool win9 = true := by decide +kernel

private theorem rev_w9_boxes :
    checkBoxFuel data_w9 274547196469365448 20 0 data_w9.u1d 0 data_w9.u1t 0 data_w9.u1u 0 data_w9.u1w = true := by
  decide +kernel

theorem rev_w9_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win9.ones ⟨1, by decide⟩).1) :
    reverseExpr win9 Xstar ≤ 274547196469365448 :=
  reverse_check_boxes_of_data hdata_w9 rev_w9_boxes hch hle

end Koala7014.MiddleWindowCerts
