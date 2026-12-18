import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win14)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w14_0 := movingWindow win14 (45, 13, 6, 13) (136, 43, 19, 43)

private def data_w14_0 : FastRevData :=
  { B := 327007448679044326, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 66781, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 397, q1d := 163, q1t := 52, q1u := 24, q1w := 52, A1 := 39152, b00 := 72553193448000, b01 := 0, b02 := 88152130039320, b03 := 316331923433280, b04 := 0, c10 := 665215953410228, c11 := 17265115526607, c12 := 605748506167817, c13 := 2927867341339064, c14 := 601069210, m00 := 0, m01 := 155541569681, m02 := 2382581179034, m03 := 11536362505502, m04 := 1404608, m10 := 155541569681, m11 := -57247394540646, m12 := 0, m13 := 57091852970966, m14 := 33, m20 := 2382581179034, m21 := 0, m22 := -139639012131967, m23 := 68628215476467, m24 := 1452299, m30 := 11536362505502, m31 := 57091852970966, m32 := 68628215476467, m33 := -68628215476466, m34 := 6485794, m40 := 1404608, m41 := 33, m42 := 1452299, m43 := 6485794, m44 := 0, e0 := 185020443529077, e1 := 1244372564866, e2 := 303876520353171, e3 := 523676715126125, e4 := 155972833, EB := 10967813679887791, p0 := ⟨11477233678441, 81, 46575359201843, 60, 87417958943952, 50, 102880705491278, 44, 105058638340995, 39, 127948771181317, 36, 117124882764364, 34, 0, 32⟩, p1 := ⟨1866499574910, 26, 2488665715100, 19, 2022041064137, 16, 1710957239266, 14, 1866498554154, 12, 1555414839206, 11, 1866522719460, 11, 0, 10⟩, p2 := ⟨1717036926540, 12, 0, 9, 176785365739572, 7, 43902166168873, 6, 268633216899915, 5, 0, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 26, 345265966817138, 19, 304943773753276, 16, 440819412103264, 14, 383496558638947, 12, 641191160538924, 11, 494442672823299, 11, 0, 10⟩ }

private def tight_w14_0 : FastRevData :=
  { B := 327007448679044326, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 66781, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 397, q1d := 163, q1t := 52, q1u := 24, q1w := 52, A1 := 39152, b00 := 72553193448000, b01 := 0, b02 := 88152130039320, b03 := 316331923433280, b04 := 0, c10 := 665215953410228, c11 := 17265115526607, c12 := 605748506167817, c13 := 2927867341339064, c14 := 601069210, m00 := 0, m01 := 155541569681, m02 := 2366281264439, m03 := 10293688977398, m04 := 1236824, m10 := 155541569681, m11 := -58017370545495, m12 := 0, m13 := 57861828975815, m14 := 33, m20 := 2366281264439, m21 := 0, m22 := -138677317170864, m23 := 68155517953213, m24 := 1440186, m30 := 10293688977398, m31 := 57861828975815, m32 := 68155517953213, m33 := -68155517953212, m34 := 6064059, m40 := 1236824, m41 := 33, m42 := 1440186, m43 := 6064059, m44 := 0, e0 := 185020443529077, e1 := 1244372564866, e2 := 303876520353171, e3 := 523676715126125, e4 := 155972833, EB := 10967813679887791, p0 := ⟨11477233678441, 81, 46575359201843, 60, 87417958943952, 50, 102880705491278, 44, 105058638340995, 39, 127948771181317, 36, 117124882764364, 34, 0, 32⟩, p1 := ⟨1866499574910, 26, 2488665715100, 19, 2022041064137, 16, 1710957239266, 14, 1866498554154, 12, 1555414839206, 11, 1866522719460, 11, 0, 10⟩, p2 := ⟨1717036926540, 12, 0, 9, 176785365739572, 7, 43902166168873, 6, 268633216899915, 5, 0, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 26, 345265966817138, 19, 304943773753276, 16, 440819412103264, 14, 383496558638947, 12, 641191160538924, 11, 494442672823299, 11, 0, 10⟩ }

private theorem hdata_w14_0 : mkFastRevData { moving_w14_0 with tight := false } = data_w14_0 := by decide +kernel

private theorem htight_w14_0 : mkFastRevData { moving_w14_0 with tight := true } = tight_w14_0 := by decide +kernel

private theorem guards_w14_0_ok : reverseGuardsBool moving_w14_0 = true := by decide +kernel

private theorem rev_w14_0_lo :
    checkBoxFuel data_w14_0 285409748278098220 23 0 data_w14_0.u1d 0 data_w14_0.u1t 0 (cutLevel moving_w14_0 - 1) 0 data_w14_0.u1w = true := by
  decide +kernel

private theorem rev_w14_0_hi :
    checkBoxFuel tight_w14_0 285409748278098220 23 0 tight_w14_0.u1d 0 tight_w14_0.u1t (cutLevel moving_w14_0) tight_w14_0.u1u 0 tight_w14_0.u1w = true := by
  decide +kernel

private theorem rev_w14_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_0 Xstar) Xstar ≤ 285409748278098220 :=
  reverse_check_cut (W := moving_w14_0) hdata_w14_0 htight_w14_0 rev_w14_0_lo rev_w14_0_hi hch hle

private def moving_w14_1 := movingWindow win14 (45, 13, 6, 13) (54, 13, 6, 13)

private def data_w14_1 : FastRevData :=
  { B := 294771803631039086, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 66781, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 397, q1d := 163, q1t := 52, q1u := 24, q1w := 52, A1 := 39152, b00 := 72553193448000, b01 := 0, b02 := 88152130039320, b03 := 316331923433280, b04 := 0, c10 := 641048718796227, c11 := 17265115526607, c12 := 574654358817781, c13 := 2836905128810080, c14 := 464024619, m00 := 0, m01 := 155541569681, m02 := 2216386077185, m03 := 11148573934521, m04 := 1058611, m10 := 155541569681, m11 := -55640841889437, m12 := 0, m13 := 55485300319757, m14 := 33, m20 := 2216386077185, m21 := 0, m22 := -135484134585736, m23 := 66633874254277, m24 := 1052235, m30 := 11148573934521, m31 := 55485300319757, m32 := 66633874254277, m33 := -66633874254276, m34 := 5119534, m40 := 1058611, m41 := 33, m42 := 1052235, m43 := 5119534, m44 := 0, e0 := 180919379520351, e1 := 1244372564866, e2 := 294357101454146, e3 := 512699683994647, e4 := 121027998, EB := 10721615683383427, p0 := ⟨8259046703765, 81, 44132793073281, 60, 84751974983466, 50, 100054224148042, 44, 102401012956451, 39, 124964693319399, 36, 114583058201440, 34, 0, 32⟩, p1 := ⟨1866499574910, 26, 2488665715100, 19, 2022041064137, 16, 1710957239266, 14, 1866498554154, 12, 1555414839206, 11, 1866522719460, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 166018060639193, 7, 41574795009429, 6, 261984889183909, 5, 0, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 26, 322400480285078, 19, 295888000092967, 16, 430566453038974, 14, 374861066509103, 12, 629364382975433, 11, 484737948103745, 11, 0, 10⟩ }

private def tight_w14_1 : FastRevData :=
  { B := 294771803631039086, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 66781, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 397, q1d := 163, q1t := 52, q1u := 24, q1w := 52, A1 := 39152, b00 := 72553193448000, b01 := 0, b02 := 88152130039320, b03 := 316331923433280, b04 := 0, c10 := 641048718796227, c11 := 17265115526607, c12 := 574654358817781, c13 := 2836905128810080, c14 := 464024619, m00 := 0, m01 := 155541569681, m02 := 2200086162590, m03 := 9905900406417, m04 := 932313, m10 := 155541569681, m11 := -56410817894286, m12 := 0, m13 := 56255276324606, m14 := 33, m20 := 2200086162590, m21 := 0, m22 := -134522439624633, m23 := 66161176731022, m24 := 1043459, m30 := 9905900406417, m31 := 56255276324606, m32 := 66161176731022, m33 := -66161176731021, m34 := 4776101, m40 := 932313, m41 := 33, m42 := 1043459, m43 := 4776101, m44 := 0, e0 := 180919379520351, e1 := 1244372564866, e2 := 294357101454146, e3 := 512699683994647, e4 := 121027998, EB := 10721615683383427, p0 := ⟨8259046703765, 81, 44132793073281, 60, 84751974983466, 50, 100054224148042, 44, 102401012956451, 39, 124964693319399, 36, 114583058201440, 34, 0, 32⟩, p1 := ⟨1866499574910, 26, 2488665715100, 19, 2022041064137, 16, 1710957239266, 14, 1866498554154, 12, 1555414839206, 11, 1866522719460, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 166018060639193, 7, 41574795009429, 6, 261984889183909, 5, 0, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 26, 322400480285078, 19, 295888000092967, 16, 430566453038974, 14, 374861066509103, 12, 629364382975433, 11, 484737948103745, 11, 0, 10⟩ }

private theorem hdata_w14_1 : mkFastRevData { moving_w14_1 with tight := false } = data_w14_1 := by decide +kernel

private theorem htight_w14_1 : mkFastRevData { moving_w14_1 with tight := true } = tight_w14_1 := by decide +kernel

private theorem guards_w14_1_ok : reverseGuardsBool moving_w14_1 = true := by decide +kernel

private theorem rev_w14_1_lo :
    checkBoxFuel data_w14_1 252631505277452559 23 0 data_w14_1.u1d 0 data_w14_1.u1t 0 (cutLevel moving_w14_1 - 1) 0 data_w14_1.u1w = true := by
  decide +kernel

private theorem rev_w14_1_hi :
    checkBoxFuel tight_w14_1 252631505277452559 23 0 tight_w14_1.u1d 0 tight_w14_1.u1t (cutLevel moving_w14_1) tight_w14_1.u1u 0 tight_w14_1.u1w = true := by
  decide +kernel

private theorem rev_w14_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_1 Xstar) Xstar ≤ 252631505277452559 :=
  reverse_check_cut (W := moving_w14_1) hdata_w14_1 htight_w14_1 rev_w14_1_lo rev_w14_1_hi hch hle

theorem price_w14 : PriceCover win14 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (45, 13, 6, 13) at h₀
  change leCap4 (addCap4 s₁ m₁) (136, 43, 19, 43) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₁.1 ≤ 81
  · refine ⟨(45, 13, 6, 13), (136, 43, 19, 43), (45, 13, 6, 13), (81, 43, 19, 43),
        285409748278098220, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_0_ok, fun hch hle => rev_w14_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (45, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (136, 43, 19, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases hw : s₁.2.2.2 ≤ 29
  · refine ⟨(45, 13, 6, 13), (136, 43, 19, 43), (45, 13, 6, 13), (136, 29, 14, 29),
        285409748278098220, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_0_ok, fun hch hle => rev_w14_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (45, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (136, 43, 19, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(45, 13, 6, 13), (54, 13, 6, 13), (45, 13, 6, 13), (136, 43, 19, 43),
        252631505277452559, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_1_ok, fun hch hle => rev_w14_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (45, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (54, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
