import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w1_0 := movingWindow win1 (97, 30, 14, 30) (186, 59, 28, 59)

private def data_w1_0 : FastRevData :=
  { B := 334918671399810924, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 133178, u1d := 75, u1t := 23, u1u := 10, u1w := 23, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 34, q1d := 150, q1t := 47, q1u := 21, q1w := 47, A1 := 19077, b00 := 69856075808000, b01 := 0, b02 := 84176571348640, b03 := 301778247490560, b04 := 0, c10 := 592509864754593, c11 := 20190575465717, c12 := 612917981819568, c13 := 2592464462622383, c14 := 1318791505, m00 := 0, m01 := 196024991927, m02 := 2143481789843, m03 := 11451440435592, m04 := 3452958, m10 := 196024991927, m11 := -56014469474564, m12 := 0, m13 := 55818444482638, m14 := 68, m20 := 2143481789843, m21 := 0, m22 := -136683251626299, m23 := 67269884918229, m24 := 3114030, m30 := 11451440435592, m31 := 55818444482638, m32 := 67269884918229, m33 := -67269884918228, m34 := 15647874, m40 := 3452958, m41 := 68, m42 := 3114030, m43 := 15647874, m44 := 0, e0 := 0, e1 := 0, e2 := 149434488812172, e3 := 0, e4 := 0, EB := 7720412308651811, p0 := ⟨0, 75, 57396059577225, 53, 118623104850471, 43, 226003395528490, 40, 97616870391125, 40, 0, 36, 0, 23, 0, 20⟩, p1 := ⟨980124319483, 23, 51876762603262, 17, 0, 14, 13964753533074, 13, 0, 13, 0, 12, 0, 7, 0, 6⟩, p2 := ⟨334140901098822, 10, 0, 7, 0, 6, 0, 6, 0, 6, 86808208162463, 5, 0, 3, 0, 2⟩, p3 := ⟨0, 23, 220478548986897, 17, 651700166000354, 14, 849075141585238, 13, 437837129833113, 13, 0, 12, 0, 7, 0, 6⟩ }

private def tight_w1_0 : FastRevData :=
  { B := 334918671399810924, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 133178, u1d := 75, u1t := 23, u1u := 10, u1w := 23, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 34, q1d := 150, q1t := 47, q1u := 21, q1w := 47, A1 := 19077, b00 := 69856075808000, b01 := 0, b02 := 84176571348640, b03 := 301778247490560, b04 := 0, c10 := 592509864754593, c11 := 20190575465717, c12 := 612917981819568, c13 := 2592464462622383, c14 := 1318791505, m00 := 0, m01 := 196024991927, m02 := 2139523783693, m03 := 11197427464657, m04 := 3327833, m10 := 196024991927, m11 := -56162605780978, m12 := 0, m13 := 55966580789052, m14 := 68, m20 := 2139523783693, m21 := 0, m22 := -136467540291109, m23 := 67164008253709, m24 := 3105358, m30 := 11197427464657, m31 := 55966580789052, m32 := 67164008253709, m33 := -67164008253708, m34 := 15347599, m40 := 3327833, m41 := 68, m42 := 3105358, m43 := 15347599, m44 := 0, e0 := 0, e1 := 0, e2 := 149434488812172, e3 := 0, e4 := 0, EB := 7720412308651811, p0 := ⟨0, 75, 57396059577225, 53, 118623104850471, 43, 226003395528490, 40, 97616870391125, 40, 0, 36, 0, 23, 0, 20⟩, p1 := ⟨980124319483, 23, 51876762603262, 17, 0, 14, 13964753533074, 13, 0, 13, 0, 12, 0, 7, 0, 6⟩, p2 := ⟨334140901098822, 10, 0, 7, 0, 6, 0, 6, 0, 6, 86808208162463, 5, 0, 3, 0, 2⟩, p3 := ⟨0, 23, 220478548986897, 17, 651700166000354, 14, 849075141585238, 13, 437837129833113, 13, 0, 12, 0, 7, 0, 6⟩ }

private theorem hdata_w1_0 : mkFastRevData { moving_w1_0 with tight := false } = data_w1_0 := by decide +kernel

private theorem htight_w1_0 : mkFastRevData { moving_w1_0 with tight := true } = tight_w1_0 := by decide +kernel

private theorem guards_w1_0_ok : reverseGuardsBool moving_w1_0 = true := by decide +kernel

private theorem rev_w1_0_lo :
    checkBoxFuel data_w1_0 280782341630466334 23 0 data_w1_0.u1d 0 data_w1_0.u1t 0 (cutLevel moving_w1_0 - 1) 0 data_w1_0.u1w = true := by
  decide +kernel

private theorem rev_w1_0_hi :
    checkBoxFuel tight_w1_0 280782341630466334 23 0 tight_w1_0.u1d 0 tight_w1_0.u1t (cutLevel moving_w1_0) tight_w1_0.u1u 0 tight_w1_0.u1w = true := by
  decide +kernel

private theorem rev_w1_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_0 Xstar) Xstar ≤ 280782341630466334 :=
  reverse_check_cut (W := moving_w1_0) hdata_w1_0 htight_w1_0 rev_w1_0_lo rev_w1_0_hi hch hle

private def moving_w1_1 := movingWindow win1 (67, 30, 14, 30) (186, 59, 28, 59)

private def data_w1_1 : FastRevData :=
  { B := 317217544397125535, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 133178, u1d := 75, u1t := 23, u1u := 10, u1w := 23, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 34, q1d := 150, q1t := 47, q1u := 21, q1w := 47, A1 := 19077, b00 := 69856075808000, b01 := 0, b02 := 84176571348640, b03 := 301778247490560, b04 := 0, c10 := 590355083367371, c11 := 20190574893407, c12 := 560529790944975, c13 := 2373149374434134, c14 := 1131224553, m00 := 0, m01 := 196024991927, m02 := 2134215759941, m03 := 11409743301032, m04 := 3430448, m10 := 196024991927, m11 := -45820370018273, m12 := 0, m13 := 45624345026347, m14 := 38, m20 := 2134215759941, m21 := 0, m22 := -116202392414696, m23 := 57034088327378, m24 := 2385925, m30 := 11409743301032, m31 := 45624345026347, m32 := 57034088327378, m33 := -57034088327377, m34 := 12054283, m40 := 3430448, m41 := 38, m42 := 2385925, m43 := 12054283, m44 := 0, e0 := 0, e1 := 0, e2 := 144783741312126, e3 := 0, e4 := 0, EB := 7432985697854404, p0 := ⟨0, 75, 57431579514313, 53, 118147922365801, 43, 224999726774990, 40, 97151818181840, 40, 0, 36, 0, 23, 0, 20⟩, p1 := ⟨980124601903, 23, 41812781594186, 17, 0, 14, 13852277644325, 13, 0, 13, 0, 12, 0, 7, 0, 6⟩, p2 := ⟨283868599647854, 10, 0, 7, 0, 6, 0, 6, 0, 6, 76794606319901, 5, 0, 3, 0, 2⟩, p3 := ⟨0, 23, 173092589604279, 17, 588986987531908, 14, 803487695846523, 13, 395095975959612, 13, 0, 12, 0, 7, 0, 6⟩ }

private def tight_w1_1 : FastRevData :=
  { B := 317217544397125535, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 133178, u1d := 75, u1t := 23, u1u := 10, u1w := 23, u9d := 20, u9t := 6, u9u := 2, u9w := 6, u9a := 34, q1d := 150, q1t := 47, q1u := 21, q1w := 47, A1 := 19077, b00 := 69856075808000, b01 := 0, b02 := 84176571348640, b03 := 301778247490560, b04 := 0, c10 := 590355083367371, c11 := 20190574893407, c12 := 560529790944975, c13 := 2373149374434134, c14 := 1131224553, m00 := 0, m01 := 196024991927, m02 := 2130303777118, m03 := 11157474102833, m04 := 3306186, m10 := 196024991927, m11 := -45977773633015, m12 := 0, m13 := 45781748641089, m14 := 38, m20 := 2130303777118, m21 := 0, m22 := -116008749264959, m23 := 56939222743922, m24 := 2379315, m30 := 11157474102833, m31 := 45781748641089, m32 := 56939222743922, m33 := -56939222743921, m34 := 11864980, m40 := 3306186, m41 := 38, m42 := 2379315, m43 := 11864980, m44 := 0, e0 := 0, e1 := 0, e2 := 144783741312126, e3 := 0, e4 := 0, EB := 7432985697854404, p0 := ⟨0, 75, 57431579514313, 53, 118147922365801, 43, 224999726774990, 40, 97151818181840, 40, 0, 36, 0, 23, 0, 20⟩, p1 := ⟨980124601903, 23, 41812781594186, 17, 0, 14, 13852277644325, 13, 0, 13, 0, 12, 0, 7, 0, 6⟩, p2 := ⟨283868599647854, 10, 0, 7, 0, 6, 0, 6, 0, 6, 76794606319901, 5, 0, 3, 0, 2⟩, p3 := ⟨0, 23, 173092589604279, 17, 588986987531908, 14, 803487695846523, 13, 395095975959612, 13, 0, 12, 0, 7, 0, 6⟩ }

private theorem hdata_w1_1 : mkFastRevData { moving_w1_1 with tight := false } = data_w1_1 := by decide +kernel

private theorem htight_w1_1 : mkFastRevData { moving_w1_1 with tight := true } = tight_w1_1 := by decide +kernel

private theorem guards_w1_1_ok : reverseGuardsBool moving_w1_1 = true := by decide +kernel

private theorem rev_w1_1_lo :
    checkBoxFuel data_w1_1 271675336853281595 23 0 data_w1_1.u1d 0 data_w1_1.u1t 0 (cutLevel moving_w1_1 - 1) 0 data_w1_1.u1w = true := by
  decide +kernel

private theorem rev_w1_1_hi :
    checkBoxFuel tight_w1_1 271675336853281595 23 0 tight_w1_1.u1d 0 tight_w1_1.u1t (cutLevel moving_w1_1) tight_w1_1.u1u 0 tight_w1_1.u1w = true := by
  decide +kernel

private theorem rev_w1_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_1 Xstar) Xstar ≤ 271675336853281595 :=
  reverse_check_cut (W := moving_w1_1) hdata_w1_1 htight_w1_1 rev_w1_1_lo rev_w1_1_hi hch hle

theorem price_w1 : PriceCover win1 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (97, 30, 14, 30) at h₀
  change leCap4 (addCap4 s₁ m₁) (186, 59, 28, 59) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 29
  · refine ⟨(97, 30, 14, 30), (186, 59, 28, 59), (30, 30, 14, 30), (186, 59, 28, 59),
        280782341630466334, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_0_ok, fun hch hle => rev_w1_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (97, 30, 14, 30)
      simp only [leCap4]; omega
    · change leCap4 m₁ (186, 59, 28, 59)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(67, 30, 14, 30), (186, 59, 28, 59), (97, 30, 14, 30), (186, 59, 28, 59),
        271675336853281595, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_1_ok, fun hch hle => rev_w1_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (67, 30, 14, 30)
      simp only [leCap4]; omega
    · change leCap4 m₁ (186, 59, 28, 59)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
