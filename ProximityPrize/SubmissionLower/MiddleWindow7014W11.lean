import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win11)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w11_0 := movingWindow win11 (48, 14, 6, 14) (162, 50, 24, 51)

private def data_w11_0 : FastRevData :=
  { B := 327403142033514616, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 54810, u1d := 79, u1t := 25, u1u := 12, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 397, q1d := 159, q1t := 51, q1u := 24, q1w := 51, A1 := 258815, b00 := 71997232328000, b01 := 0, b02 := 87476637278520, b03 := 313907932950080, b04 := 0, c10 := 646110374651140, c11 := 29236763228045, c12 := 519636488010885, c13 := 2839317347546103, c14 := 696646691, m00 := 0, m01 := 270599717117, m02 := 2346764352073, m03 := 11285433054912, m04 := 1662805, m10 := 270599717117, m11 := -56424607088978, m12 := 0, m13 := 56154007371862, m14 := 46342, m20 := 2346764352073, m21 := 0, m22 := -137225645205617, m23 := 67439440426773, m24 := 1951121, m30 := 11285433054912, m31 := 56154007371862, m32 := 67439440426773, m33 := -67439440426772, m34 := 7511186, m40 := 1662805, m41 := 46342, m42 := 1951121, m43 := 7511186, m44 := 0, e0 := 223578110866100, e1 := 0, e2 := 0, e3 := 1402219900322580, e4 := 277367445, EB := 12197200680529083, p0 := ⟨0, 79, 42066002522612, 59, 97493940106133, 49, 167536115554036, 43, 219723398044074, 41, 0, 38, 0, 31, 0, 30⟩, p1 := ⟨3515020749721, 25, 3509032964796, 18, 55396389449099, 15, 0, 13, 12227554684779, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨0, 12, 47784512729538, 8, 73760587952044, 7, 0, 6, 1079414147450523, 6, 0, 5, 107960498191975, 4, 0, 4⟩, p3 := ⟨0, 25, 220146551248789, 18, 383301980241742, 15, 972901414979142, 13, 79238883678157, 13, 0, 12, 0, 10, 0, 9⟩ }

private def tight_w11_0 : FastRevData :=
  { B := 327403142033514616, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 54810, u1d := 79, u1t := 25, u1u := 12, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 397, q1d := 159, q1t := 51, q1u := 24, q1w := 51, A1 := 258815, b00 := 71997232328000, b01 := 0, b02 := 87476637278520, b03 := 313907932950080, b04 := 0, c10 := 646110374651140, c11 := 29236763228045, c12 := 519636488010885, c13 := 2839317347546103, c14 := 696646691, m00 := 0, m01 := 270599717117, m02 := 2332151954018, m03 := 10168666151295, m04 := 1463773, m10 := 270599717117, m11 := -57119075688812, m12 := 0, m13 := 56848475971696, m14 := 47104, m20 := 2332151954018, m21 := 0, m22 := -136366436199997, m23 := 67017142122990, m24 := 1934891, m30 := 10168666151295, m31 := 56848475971696, m32 := 67017142122990, m33 := -67017142122989, m34 := 7012542, m40 := 1463773, m41 := 47104, m42 := 1934891, m43 := 7012542, m44 := 0, e0 := 223578110866100, e1 := 0, e2 := 0, e3 := 1402219900322580, e4 := 277367445, EB := 12197200680529083, p0 := ⟨0, 79, 42066002522612, 59, 97493940106133, 49, 167536115554036, 43, 219723398044074, 41, 0, 38, 0, 31, 0, 30⟩, p1 := ⟨3515020749721, 25, 3509032964796, 18, 55396389449099, 15, 0, 13, 12227554684779, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨0, 12, 47784512729538, 8, 73760587952044, 7, 0, 6, 1079414147450523, 6, 0, 5, 107960498191975, 4, 0, 4⟩, p3 := ⟨0, 25, 220146551248789, 18, 383301980241742, 15, 972901414979142, 13, 79238883678157, 13, 0, 12, 0, 10, 0, 9⟩ }

private theorem hdata_w11_0 : mkFastRevData { moving_w11_0 with tight := false } = data_w11_0 := by decide +kernel

private theorem htight_w11_0 : mkFastRevData { moving_w11_0 with tight := true } = tight_w11_0 := by decide +kernel

private theorem guards_w11_0_ok : reverseGuardsBool moving_w11_0 = true := by decide +kernel

private theorem rev_w11_0_lo :
    checkBoxFuel data_w11_0 292673047699220880 23 0 data_w11_0.u1d 0 data_w11_0.u1t 0 (cutLevel moving_w11_0 - 1) 0 data_w11_0.u1w = true := by
  decide +kernel

private theorem rev_w11_0_hi :
    checkBoxFuel tight_w11_0 292673047699220880 23 0 tight_w11_0.u1d 0 tight_w11_0.u1t (cutLevel moving_w11_0) tight_w11_0.u1u 0 tight_w11_0.u1w = true := by
  decide +kernel

private theorem rev_w11_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_0 Xstar) Xstar ≤ 292673047699220880 :=
  reverse_check_cut (W := moving_w11_0) hdata_w11_0 htight_w11_0 rev_w11_0_lo rev_w11_0_hi hch hle

private def moving_w11_1 := movingWindow win11 (48, 14, 6, 14) (64, 16, 8, 16)

private def data_w11_1 : FastRevData :=
  { B := 272890359010572469, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 54810, u1d := 79, u1t := 25, u1u := 12, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 397, q1d := 159, q1t := 51, q1u := 24, q1w := 51, A1 := 258815, b00 := 71997232328000, b01 := 0, b02 := 87476637278520, b03 := 313907932950080, b04 := 0, c10 := 604212299828363, c11 := 19559894122537, c12 := 514911583942153, c13 := 2665129827928591, c14 := 555461131, m00 := 0, m01 := 181110046889, m02 := 2397901306487, m03 := 10531162977287, m04 := 1301101, m10 := 181110046889, m11 := -53241331676623, m12 := 0, m13 := 53060221629735, m14 := 35, m20 := 2397901306487, m21 := 0, m22 := -129580670520528, m23 := 63591384607021, m24 := 1625694, m30 := 10531162977287, m31 := 53060221629735, m32 := 63591384607021, m33 := -63591384607020, m34 := 6069957, m40 := 1301101, m41 := 35, m42 := 1625694, m43 := 6069957, m44 := 0, e0 := 214642719658387, e1 := 0, e2 := 0, e3 := 1344025295466372, e4 := 221313615, EB := 11726437040057774, p0 := ⟨0, 79, 33130453999923, 59, 91832374272497, 49, 160160392683298, 43, 209683202484164, 41, 0, 38, 0, 31, 0, 30⟩, p1 := ⟨2354429740052, 25, 2354422824927, 18, 50960498784246, 15, 0, 13, 9721403135595, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨0, 12, 45653993769401, 8, 70834725323490, 7, 0, 6, 1046975897292312, 6, 0, 5, 108394000421077, 4, 0, 4⟩, p3 := ⟨0, 25, 181654198543613, 18, 364299218280482, 15, 930128502272945, 13, 77790083662464, 13, 0, 12, 0, 10, 0, 9⟩ }

private def tight_w11_1 : FastRevData :=
  { B := 272890359010572469, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 54810, u1d := 79, u1t := 25, u1u := 12, u1w := 25, u9d := 30, u9t := 9, u9u := 4, u9w := 9, u9a := 397, q1d := 159, q1t := 51, q1u := 24, q1w := 51, A1 := 258815, b00 := 71997232328000, b01 := 0, b02 := 87476637278520, b03 := 313907932950080, b04 := 0, c10 := 604212299828363, c11 := 19559894122537, c12 := 514911583942153, c13 := 2665129827928591, c14 := 555461131, m00 := 0, m01 := 181110046889, m02 := 2383288908433, m03 := 9414396073671, m04 := 1145249, m10 := 181110046889, m11 := -53935800276457, m12 := 0, m13 := 53754690229569, m14 := 35, m20 := 2383288908433, m21 := 0, m22 := -128721461514909, m23 := 63169086303239, m24 := 1612171, m30 := 9414396073671, m31 := 53754690229569, m32 := 63169086303239, m33 := -63169086303238, m34 := 5656759, m40 := 1145249, m41 := 35, m42 := 1612171, m43 := 5656759, m44 := 0, e0 := 214642719658387, e1 := 0, e2 := 0, e3 := 1344025295466372, e4 := 221313615, EB := 11726437040057774, p0 := ⟨0, 79, 33130453999923, 59, 91832374272497, 49, 160160392683298, 43, 209683202484164, 41, 0, 38, 0, 31, 0, 30⟩, p1 := ⟨2354429740052, 25, 2354422824927, 18, 50960498784246, 15, 0, 13, 9721403135595, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨0, 12, 45653993769401, 8, 70834725323490, 7, 0, 6, 1046975897292312, 6, 0, 5, 108394000421077, 4, 0, 4⟩, p3 := ⟨0, 25, 181654198543613, 18, 364299218280482, 15, 930128502272945, 13, 77790083662464, 13, 0, 12, 0, 10, 0, 9⟩ }

private theorem hdata_w11_1 : mkFastRevData { moving_w11_1 with tight := false } = data_w11_1 := by decide +kernel

private theorem htight_w11_1 : mkFastRevData { moving_w11_1 with tight := true } = tight_w11_1 := by decide +kernel

private theorem guards_w11_1_ok : reverseGuardsBool moving_w11_1 = true := by decide +kernel

private theorem rev_w11_1_lo :
    checkBoxFuel data_w11_1 237854476106184671 23 0 data_w11_1.u1d 0 data_w11_1.u1t 0 (cutLevel moving_w11_1 - 1) 0 data_w11_1.u1w = true := by
  decide +kernel

private theorem rev_w11_1_hi :
    checkBoxFuel tight_w11_1 237854476106184671 23 0 tight_w11_1.u1d 0 tight_w11_1.u1t (cutLevel moving_w11_1) tight_w11_1.u1u 0 tight_w11_1.u1w = true := by
  decide +kernel

private theorem rev_w11_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_1 Xstar) Xstar ≤ 237854476106184671 :=
  reverse_check_cut (W := moving_w11_1) hdata_w11_1 htight_w11_1 rev_w11_1_lo rev_w11_1_hi hch hle

theorem price_w11 : PriceCover win11 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (48, 14, 6, 14) at h₀
  change leCap4 (addCap4 s₁ m₁) (162, 50, 24, 51) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₁.1 ≤ 97
  · refine ⟨(48, 14, 6, 14), (162, 50, 24, 51), (48, 14, 6, 14), (97, 50, 24, 51),
        292673047699220880, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_0_ok, fun hch hle => rev_w11_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 50, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases hw : s₁.2.2.2 ≤ 34
  · refine ⟨(48, 14, 6, 14), (162, 50, 24, 51), (48, 14, 6, 14), (162, 34, 17, 34),
        292673047699220880, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_0_ok, fun hch hle => rev_w11_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 50, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(48, 14, 6, 14), (64, 16, 8, 16), (48, 14, 6, 14), (162, 50, 24, 51),
        237854476106184671, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_1_ok, fun hch hle => rev_w11_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (64, 16, 8, 16)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
