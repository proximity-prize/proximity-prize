import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win9)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w9_0 := movingWindow win9 (60, 18, 8, 18) (137, 44, 20, 44)

private def data_w9_0 : FastRevData :=
  { B := 345150780327266373, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 48525, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 243, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 39682, b00 := 71686314048000, b01 := 0, b02 := 87098871568320, b03 := 312552329249280, b04 := 0, c10 := 679897092410864, c11 := 17738132769265, c12 := 665444603508464, c13 := 3039502729528554, c14 := 765376662, m00 := 0, m01 := 159802982549, m02 := 2697408140668, m03 := 12195861237001, m04 := 1852079, m10 := 159802982549, m11 := -61243506985328, m12 := 0, m13 := 61083704002780, m14 := 43, m20 := 2697408140668, m21 := 0, m22 := -149256538620228, m23 := 73279565239781, m24 := 2117312, m30 := 12195861237001, m31 := 61083704002780, m32 := 73279565239781, m33 := -73279565239780, m34 := 8369833, m40 := 1852079, m41 := 43, m42 := 2117312, m43 := 8369833, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7533584007256344, p0 := ⟨0, 80, 79567723785023, 59, 157905365082906, 48, 247138759384810, 44, 104646037236433, 41, 0, 37, 0, 33, 0, 28⟩, p1 := ⟨1917634950927, 25, 1278423201933, 18, 3036256548633, 15, 60824040711158, 14, 131608510703767, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨322189225588115, 11, 0, 8, 0, 7, 0, 6, 306230606844020, 6, 0, 5, 404598411491265, 5, 0, 3⟩, p3 := ⟨0, 25, 228075574950095, 18, 760866467070765, 15, 972731304022924, 14, 0, 14, 347236622736188, 12, 0, 10, 0, 9⟩ }

private def tight_w9_0 : FastRevData :=
  { B := 345150780327266373, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 48525, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 243, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 39682, b00 := 71686314048000, b01 := 0, b02 := 87098871568320, b03 := 312552329249280, b04 := 0, c10 := 679897092410864, c11 := 17738132769265, c12 := 665444603508464, c13 := 3039502729528554, c14 := 765376662, m00 := 0, m01 := 159802982549, m02 := 2691384629582, m03 := 11777539365166, m04 := 1779653, m10 := 159802982549, m11 := -61497003690151, m12 := 0, m13 := 61337200707603, m14 := 43, m20 := 2691384629582, m21 := 0, m22 := -148920864775116, m23 := 73114740072768, m24 := 2111397, m30 := 11777539365166, m31 := 61337200707603, m32 := 73114740072768, m33 := -73114740072767, m34 := 8193712, m40 := 1779653, m41 := 43, m42 := 2111397, m43 := 8193712, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7533584007256344, p0 := ⟨0, 80, 79567723785023, 59, 157905365082906, 48, 247138759384810, 44, 104646037236433, 41, 0, 37, 0, 33, 0, 28⟩, p1 := ⟨1917634950927, 25, 1278423201933, 18, 3036256548633, 15, 60824040711158, 14, 131608510703767, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨322189225588115, 11, 0, 8, 0, 7, 0, 6, 306230606844020, 6, 0, 5, 404598411491265, 5, 0, 3⟩, p3 := ⟨0, 25, 228075574950095, 18, 760866467070765, 15, 972731304022924, 14, 0, 14, 347236622736188, 12, 0, 10, 0, 9⟩ }

private theorem hdata_w9_0 : mkFastRevData { moving_w9_0 with tight := false } = data_w9_0 := by decide +kernel

private theorem htight_w9_0 : mkFastRevData { moving_w9_0 with tight := true } = tight_w9_0 := by decide +kernel

private theorem guards_w9_0_ok : reverseGuardsBool moving_w9_0 = true := by decide +kernel

private theorem rev_w9_0_lo :
    checkBoxFuel data_w9_0 275937134734209815 23 0 data_w9_0.u1d 0 data_w9_0.u1t 0 (cutLevel moving_w9_0 - 1) 0 data_w9_0.u1w = true := by
  decide +kernel

private theorem rev_w9_0_hi :
    checkBoxFuel tight_w9_0 275937134734209815 23 0 tight_w9_0.u1d 0 tight_w9_0.u1t (cutLevel moving_w9_0) tight_w9_0.u1u 0 tight_w9_0.u1w = true := by
  decide +kernel

private theorem rev_w9_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_0 Xstar) Xstar ≤ 275937134734209815 :=
  reverse_check_cut (W := moving_w9_0) hdata_w9_0 htight_w9_0 rev_w9_0_lo rev_w9_0_hi hch hle

private def moving_w9_1 := movingWindow win9 (41, 18, 8, 18) (137, 44, 20, 44)

private def data_w9_1 : FastRevData :=
  { B := 333541221430688821, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 48525, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 243, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 39682, b00 := 71686314048000, b01 := 0, b02 := 87098871568320, b03 := 312552329249280, b04 := 0, c10 := 677568037314941, c11 := 17738132015307, c12 := 636473669670622, c13 := 2875626554894076, c14 := 676295793, m00 := 0, m01 := 159802982549, m02 := 2688103339495, m03 := 12153566686215, m04 := 1844088, m10 := 159802982549, m11 := -54367614577389, m12 := 0, m13 := 54207811594841, m14 := 24, m20 := 2688103339495, m21 := 0, m22 := -135410859901604, m23 := 66361378281055, m24 := 1761396, m30 := 12153566686215, m31 := 54207811594841, m32 := 66361378281055, m33 := -66361378281054, m34 := 6777690, m40 := 1844088, m41 := 24, m42 := 1761396, m43 := 6777690, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7358623786913297, p0 := ⟨0, 80, 79421632901849, 59, 157326612212371, 48, 246192378689077, 44, 104242503578964, 41, 0, 37, 0, 33, 0, 28⟩, p1 := ⟨1917635321940, 25, 1278423492880, 18, 3036256601567, 15, 53966244416279, 14, 124409917166553, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨295029929135725, 11, 0, 8, 0, 7, 0, 6, 297793702841875, 6, 0, 5, 376552322860212, 5, 0, 3⟩, p3 := ⟨0, 25, 190026310061198, 18, 724202740423090, 15, 927620156573586, 14, 0, 14, 345408216016918, 12, 0, 10, 0, 9⟩ }

private def tight_w9_1 : FastRevData :=
  { B := 333541221430688821, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 48525, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 243, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 39682, b00 := 71686314048000, b01 := 0, b02 := 87098871568320, b03 := 312552329249280, b04 := 0, c10 := 677568037314941, c11 := 17738132015307, c12 := 636473669670622, c13 := 2875626554894076, c14 := 676295793, m00 := 0, m01 := 159802982549, m02 := 2682150141768, m03 := 11737243418341, m04 := 1772011, m10 := 159802982549, m11 := -54631319503513, m12 := 0, m13 := 54471516520965, m14 := 24, m20 := 2682150141768, m21 := 0, m22 := -135099670020376, m23 := 66208759939305, m24 := 1756512, m30 := 11737243418341, m31 := 54471516520965, m32 := 66208759939305, m33 := -66208759939304, m34 := 6657491, m40 := 1772011, m41 := 24, m42 := 1756512, m43 := 6657491, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7358623786913297, p0 := ⟨0, 80, 79421632901849, 59, 157326612212371, 48, 246192378689077, 44, 104242503578964, 41, 0, 37, 0, 33, 0, 28⟩, p1 := ⟨1917635321940, 25, 1278423492880, 18, 3036256601567, 15, 53966244416279, 14, 124409917166553, 13, 0, 12, 0, 10, 0, 9⟩, p2 := ⟨295029929135725, 11, 0, 8, 0, 7, 0, 6, 297793702841875, 6, 0, 5, 376552322860212, 5, 0, 3⟩, p3 := ⟨0, 25, 190026310061198, 18, 724202740423090, 15, 927620156573586, 14, 0, 14, 345408216016918, 12, 0, 10, 0, 9⟩ }

private theorem hdata_w9_1 : mkFastRevData { moving_w9_1 with tight := false } = data_w9_1 := by decide +kernel

private theorem htight_w9_1 : mkFastRevData { moving_w9_1 with tight := true } = tight_w9_1 := by decide +kernel

private theorem guards_w9_1_ok : reverseGuardsBool moving_w9_1 = true := by decide +kernel

private theorem rev_w9_1_lo :
    checkBoxFuel data_w9_1 273838156408094650 23 0 data_w9_1.u1d 0 data_w9_1.u1t 0 (cutLevel moving_w9_1 - 1) 0 data_w9_1.u1w = true := by
  decide +kernel

private theorem rev_w9_1_hi :
    checkBoxFuel tight_w9_1 273838156408094650 23 0 tight_w9_1.u1d 0 tight_w9_1.u1t (cutLevel moving_w9_1) tight_w9_1.u1u 0 tight_w9_1.u1w = true := by
  decide +kernel

private theorem rev_w9_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w9_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w9_1 Xstar) Xstar ≤ 273838156408094650 :=
  reverse_check_cut (W := moving_w9_1) hdata_w9_1 htight_w9_1 rev_w9_1_lo rev_w9_1_hi hch hle

theorem price_w9 : PriceCover win9 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (60, 18, 8, 18) at h₀
  change leCap4 (addCap4 s₁ m₁) (137, 44, 20, 44) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 18
  · refine ⟨(60, 18, 8, 18), (137, 44, 20, 44), (18, 18, 8, 18), (137, 44, 20, 44),
        275937134734209815, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_0_ok, fun hch hle => rev_w9_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (137, 44, 20, 44)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(41, 18, 8, 18), (137, 44, 20, 44), (60, 18, 8, 18), (137, 44, 20, 44),
        273838156408094650, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w9_1_ok, fun hch hle => rev_w9_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (41, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (137, 44, 20, 44)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
