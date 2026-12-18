import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win13)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w13_0 := movingWindow win13 (48, 14, 6, 14) (136, 43, 20, 43)

private def data_w13_0 : FastRevData :=
  { B := 324034839479324450, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 62566, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 30507, b00 := 72362614008000, b01 := 0, b02 := 87920576019720, b03 := 315500997074880, b04 := 0, c10 := 669159300003573, c11 := 17028606888162, c12 := 835920374039475, c13 := 2853361858558365, c14 := 625862400, m00 := 0, m01 := 153410863247, m02 := 3008459485575, m03 := 11383511759744, m04 := 1467055, m10 := 153410863247, m11 := -57882581138848, m12 := 0, m13 := 57729170275602, m14 := 35, m20 := 3008459485575, m21 := 0, m22 := -141233823556264, m23 := 69112682035345, m24 := 1965249, m30 := 11383511759744, m31 := 57729170275602, m32 := 69112682035345, m33 := -69112682035344, m34 := 6567884, m40 := 1467055, m41 := 35, m42 := 1965249, m43 := 6567884, m44 := 0, e0 := 234383854531134, e1 := 1534176530580, e2 := 0, e3 := 971219643984532, e4 := 202392784, EB := 11770018250689731, p0 := ⟨0, 81, 96173193422009, 61, 34486313548140, 51, 95366739295280, 43, 96304802377697, 39, 118789193213286, 35, 118786334603445, 33, 0, 31⟩, p1 := ⟨2301162438405, 26, 1994340857301, 19, 1687520932992, 16, 1687518888047, 13, 1534109748480, 12, 1687518574867, 11, 1840931257484, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 87208884109894, 7, 10880386695686, 6, 0, 5, 212734302521621, 5, 594392946125807, 4, 0, 4⟩, p3 := ⟨12230394373004, 26, 411118722391217, 19, 201270457982945, 16, 426711629943825, 13, 447502016011579, 12, 424289602965466, 11, 321429605280163, 10, 0, 10⟩ }

private def tight_w13_0 : FastRevData :=
  { B := 324034839479324450, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 62566, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 30507, b00 := 72362614008000, b01 := 0, b02 := 87920576019720, b03 := 315500997074880, b04 := 0, c10 := 669159300003573, c11 := 17028606888162, c12 := 835920374039475, c13 := 2853361858558365, c14 := 625862400, m00 := 0, m01 := 153410863247, m02 := 2987241897683, m03 := 10141317657450, m04 := 1292377, m10 := 153410863247, m11 := -58649827696792, m12 := 0, m13 := 58496416833546, m14 := 35, m20 := 2987241897683, m21 := 0, m22 := -140262710879672, m23 := 68637734490995, m24 := 1948853, m30 := 10141317657450, m31 := 58496416833546, m32 := 68637734490995, m33 := -68637734490994, m34 := 6133312, m40 := 1292377, m41 := 35, m42 := 1948853, m43 := 6133312, m44 := 0, e0 := 234383854531134, e1 := 1534176530580, e2 := 0, e3 := 971219643984532, e4 := 202392784, EB := 11770018250689731, p0 := ⟨0, 81, 96173193422009, 61, 34486313548140, 51, 95366739295280, 43, 96304802377697, 39, 118789193213286, 35, 118786334603445, 33, 0, 31⟩, p1 := ⟨2301162438405, 26, 1994340857301, 19, 1687520932992, 16, 1687518888047, 13, 1534109748480, 12, 1687518574867, 11, 1840931257484, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 87208884109894, 7, 10880386695686, 6, 0, 5, 212734302521621, 5, 594392946125807, 4, 0, 4⟩, p3 := ⟨12230394373004, 26, 411118722391217, 19, 201270457982945, 16, 426711629943825, 13, 447502016011579, 12, 424289602965466, 11, 321429605280163, 10, 0, 10⟩ }

private theorem hdata_w13_0 : mkFastRevData { moving_w13_0 with tight := false } = data_w13_0 := by decide +kernel

private theorem htight_w13_0 : mkFastRevData { moving_w13_0 with tight := true } = tight_w13_0 := by decide +kernel

private theorem guards_w13_0_ok : reverseGuardsBool moving_w13_0 = true := by decide +kernel

private theorem rev_w13_0_lo :
    checkBoxFuel data_w13_0 285476588534457580 23 0 data_w13_0.u1d 0 data_w13_0.u1t 0 (cutLevel moving_w13_0 - 1) 0 data_w13_0.u1w = true := by
  decide +kernel

private theorem rev_w13_0_hi :
    checkBoxFuel tight_w13_0 285476588534457580 23 0 tight_w13_0.u1d 0 tight_w13_0.u1t (cutLevel moving_w13_0) tight_w13_0.u1u 0 tight_w13_0.u1w = true := by
  decide +kernel

private theorem rev_w13_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w13_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w13_0 Xstar) Xstar ≤ 285476588534457580 :=
  reverse_check_cut (W := moving_w13_0) hdata_w13_0 htight_w13_0 rev_w13_0_lo rev_w13_0_hi hch hle

private def moving_w13_1 := movingWindow win13 (48, 14, 6, 14) (54, 13, 6, 13)

private def data_w13_1 : FastRevData :=
  { B := 293002522847943089, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 62566, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 30507, b00 := 72362614008000, b01 := 0, b02 := 87920576019720, b03 := 315500997074880, b04 := 0, c10 := 647795715358247, c11 := 17028606888162, c12 := 832759379678846, c13 := 2763832002206973, c14 := 487394106, m00 := 0, m01 := 153410863247, m02 := 3062792499641, m03 := 10948847647215, m04 := 1115984, m10 := 153410863247, m11 := -56524255787196, m12 := 0, m13 := 56370844923950, m14 := 35, m20 := 3062792499641, m21 := 0, m22 := -137702177641969, m23 := 67319692571165, m24 := 1647960, m30 := 10948847647215, m31 := 56370844923950, m32 := 67319692571165, m33 := -67319692571164, m34 := 5145843, m40 := 1115984, m41 := 35, m42 := 1647960, m43 := 5145843, m44 := 0, e0 := 230014985569139, e1 := 1534176530580, e2 := 0, e3 := 953020734890773, e4 := 158665540, EB := 11541263481533288, p0 := ⟨0, 81, 90477245721827, 61, 33224015197919, 51, 92926775205896, 43, 94283434326883, 39, 116298015940777, 35, 116222604902022, 33, 0, 31⟩, p1 := ⟨2301162438405, 26, 1994340857301, 19, 1687520932992, 16, 1687518888047, 13, 1534109748480, 12, 1687518574867, 11, 1840931257484, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 88020956054860, 7, 11646042696790, 6, 0, 5, 212405956323011, 5, 588132420852730, 4, 0, 4⟩, p3 := ⟨355301584521, 26, 398308842619221, 19, 194644543399907, 16, 416571661844278, 13, 437731346211824, 12, 415956038796631, 11, 314381518550379, 10, 0, 10⟩ }

private def tight_w13_1 : FastRevData :=
  { B := 293002522847943089, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 62566, u1d := 81, u1t := 26, u1u := 11, u1w := 26, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 52, q1u := 23, q1w := 52, A1 := 30507, b00 := 72362614008000, b01 := 0, b02 := 87920576019720, b03 := 315500997074880, b04 := 0, c10 := 647795715358247, c11 := 17028606888162, c12 := 832759379678846, c13 := 2763832002206973, c14 := 487394106, m00 := 0, m01 := 153410863247, m02 := 3041574911749, m03 := 9706653544921, m04 := 982871, m10 := 153410863247, m11 := -57291502345140, m12 := 0, m13 := 57138091481894, m14 := 35, m20 := 3041574911749, m21 := 0, m22 := -136731064965377, m23 := 66844745026815, m24 := 1634211, m30 := 9706653544921, m31 := 57138091481894, m32 := 66844745026815, m33 := -66844745026814, m34 := 4790104, m40 := 982871, m41 := 35, m42 := 1634211, m43 := 4790104, m44 := 0, e0 := 230014985569139, e1 := 1534176530580, e2 := 0, e3 := 953020734890773, e4 := 158665540, EB := 11541263481533288, p0 := ⟨0, 81, 90477245721827, 61, 33224015197919, 51, 92926775205896, 43, 94283434326883, 39, 116298015940777, 35, 116222604902022, 33, 0, 31⟩, p1 := ⟨2301162438405, 26, 1994340857301, 19, 1687520932992, 16, 1687518888047, 13, 1534109748480, 12, 1687518574867, 11, 1840931257484, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 88020956054860, 7, 11646042696790, 6, 0, 5, 212405956323011, 5, 588132420852730, 4, 0, 4⟩, p3 := ⟨355301584521, 26, 398308842619221, 19, 194644543399907, 16, 416571661844278, 13, 437731346211824, 12, 415956038796631, 11, 314381518550379, 10, 0, 10⟩ }

private theorem hdata_w13_1 : mkFastRevData { moving_w13_1 with tight := false } = data_w13_1 := by decide +kernel

private theorem htight_w13_1 : mkFastRevData { moving_w13_1 with tight := true } = tight_w13_1 := by decide +kernel

private theorem guards_w13_1_ok : reverseGuardsBool moving_w13_1 = true := by decide +kernel

private theorem rev_w13_1_lo :
    checkBoxFuel data_w13_1 252490074780589455 23 0 data_w13_1.u1d 0 data_w13_1.u1t 0 (cutLevel moving_w13_1 - 1) 0 data_w13_1.u1w = true := by
  decide +kernel

private theorem rev_w13_1_hi :
    checkBoxFuel tight_w13_1 252490074780589455 23 0 tight_w13_1.u1d 0 tight_w13_1.u1t (cutLevel moving_w13_1) tight_w13_1.u1u 0 tight_w13_1.u1w = true := by
  decide +kernel

private theorem rev_w13_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w13_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w13_1 Xstar) Xstar ≤ 252490074780589455 :=
  reverse_check_cut (W := moving_w13_1) hdata_w13_1 htight_w13_1 rev_w13_1_lo rev_w13_1_hi hch hle

theorem price_w13 : PriceCover win13 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (48, 14, 6, 14) at h₀
  change leCap4 (addCap4 s₁ m₁) (136, 43, 20, 43) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₁.1 ≤ 81
  · refine ⟨(48, 14, 6, 14), (136, 43, 20, 43), (48, 14, 6, 14), (81, 43, 20, 43),
        285476588534457580, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w13_0_ok, fun hch hle => rev_w13_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (136, 43, 20, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases hw : s₁.2.2.2 ≤ 29
  · refine ⟨(48, 14, 6, 14), (136, 43, 20, 43), (48, 14, 6, 14), (136, 29, 14, 29),
        285476588534457580, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w13_0_ok, fun hch hle => rev_w13_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (136, 43, 20, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(48, 14, 6, 14), (54, 13, 6, 13), (48, 14, 6, 14), (136, 43, 20, 43),
        252490074780589455, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w13_1_ok, fun hch hle => rev_w13_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (48, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (54, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
