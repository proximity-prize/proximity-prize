import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w7_0 := movingWindow win7 (63, 19, 9, 19) (158, 51, 24, 51)

private def data_w7_0 : FastRevData :=
  { B := 340603821490324249, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 665449694925858, c11 := 18684166832205, c12 := 553383822900033, c13 := 2993081835799993, c14 := 850600565, m00 := 0, m01 := 168325808285, m02 := 1950496610231, m03 := 12241492094775, m04 := 2074250, m10 := 168325808285, m11 := -58962669443876, m12 := 0, m13 := 58794343635592, m14 := 45, m20 := 1950496610231, m21 := 0, m22 := -144022168070963, m23 := 71035835730367, m24 := 1532565, m30 := 12241492094775, m31 := 58794343635592, m32 := 71035835730367, m33 := -71035835730366, m34 := 9627902, m40 := 2074250, m41 := 45, m42 := 1532565, m43 := 9627902, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8493275506884622, p0 := ⟨0, 80, 24801298131431, 57, 335860818301403, 47, 113596970692500, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨1009954110720, 25, 2019908568345, 18, 58634727583626, 15, 5320514163295, 15, 3483759587845, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨39143449670232, 11, 84391352125768, 8, 0, 6, 913315768489523, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 9460230650007, 18, 1236203362547185, 15, 189978528636274, 15, 297317393185986, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_0 : FastRevData :=
  { B := 340603821490324249, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 665449694925858, c11 := 18684166832205, c12 := 553383822900033, c13 := 2993081835799993, c14 := 850600565, m00 := 0, m01 := 168325808285, m02 := 1946061115094, m03 := 11863663847540, m04 := 1994931, m10 := 168325808285, m11 := -59190676522039, m12 := 0, m13 := 59022350713755, m14 := 45, m20 := 1946061115094, m21 := 0, m22 := -143718090237681, m23 := 70886014561294, m24 := 1528288, m30 := 11863663847540, m31 := 59022350713755, m32 := 70886014561294, m33 := -70886014561293, m34 := 9435061, m40 := 1994931, m41 := 45, m42 := 1528288, m43 := 9435061, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8493275506884622, p0 := ⟨0, 80, 24801298131431, 57, 335860818301403, 47, 113596970692500, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨1009954110720, 25, 2019908568345, 18, 58634727583626, 15, 5320514163295, 15, 3483759587845, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨39143449670232, 11, 84391352125768, 8, 0, 6, 913315768489523, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 9460230650007, 18, 1236203362547185, 15, 189978528636274, 15, 297317393185986, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_0 : mkFastRevData { moving_w7_0 with tight := false } = data_w7_0 := by decide +kernel

private theorem htight_w7_0 : mkFastRevData { moving_w7_0 with tight := true } = tight_w7_0 := by decide +kernel

private theorem guards_w7_0_ok : reverseGuardsBool moving_w7_0 = true := by decide +kernel

private theorem rev_w7_0_lo :
    checkBoxFuel data_w7_0 292758832323878743 23 0 data_w7_0.u1d 0 data_w7_0.u1t 0 (cutLevel moving_w7_0 - 1) 0 data_w7_0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_hi :
    checkBoxFuel tight_w7_0 292758832323878743 23 0 tight_w7_0.u1d 0 tight_w7_0.u1t (cutLevel moving_w7_0) tight_w7_0.u1u 0 tight_w7_0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w7_0 Xstar) Xstar ≤ 292758832323878743 :=
  reverse_check_cut (W := moving_w7_0) hdata_w7_0 htight_w7_0 rev_w7_0_lo rev_w7_0_hi hch hle

private def moving_w7_1 := movingWindow (reuseWindow win7) (65, 15, 7, 15) (65, 15, 7, 15)

private def data_w7_1 : FastRevData :=
  { B := 300434439224546893, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 631688036370906, c11 := 37841348661975, c12 := 570993870944466, c13 := 2996613002932548, c14 := 148464834, m00 := 0, m01 := 340913029439, m02 := 1954950346101, m03 := 11393274466913, m04 := 315333, m10 := 340913029439, m11 := -64246541265067, m12 := 0, m13 := 63905628235629, m14 := 51, m20 := 1954950346101, m21 := 0, m22 := -152552755751183, m23 := 75298902702542, m24 := 321910, m30 := 11393274466913, m31 := 63905628235629, m32 := 75298902702542, m33 := -75298902702541, m34 := 1805798, m40 := 315333, m41 := 51, m42 := 321910, m43 := 1805798, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8213480054986358, p0 := ⟨0, 80, 18849320188090, 57, 322455707714655, 47, 109233466785651, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨2045477339112, 25, 4090955071383, 18, 68061250774905, 15, 7912193836635, 15, 5549294296580, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨43505953040575, 11, 88754199715595, 8, 0, 6, 942909218446241, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 13199109364874, 18, 1252396573827400, 15, 172592783197572, 15, 291374372595790, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_1 : FastRevData :=
  { B := 300434439224546893, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 631688036370906, c11 := 37841348661975, c12 := 570993870944466, c13 := 2996613002932548, c14 := 148464834, m00 := 0, m01 := 340913029439, m02 := 1950532111696, m03 := 11017191439530, m04 := 302852, m10 := 340913029439, m11 := -64471422492803, m12 := 0, m13 := 64130509463365, m14 := 51, m20 := 1950532111696, m21 := 0, m22 := -152245933917485, m23 := 75147700902895, m24 := 321014, m30 := 11017191439530, m31 := 64130509463365, m32 := 75147700902895, m33 := -75147700902894, m34 := 1762092, m40 := 302852, m41 := 51, m42 := 321014, m43 := 1762092, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8213480054986358, p0 := ⟨0, 80, 18849320188090, 57, 322455707714655, 47, 109233466785651, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨2045477339112, 25, 4090955071383, 18, 68061250774905, 15, 7912193836635, 15, 5549294296580, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨43505953040575, 11, 88754199715595, 8, 0, 6, 942909218446241, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 13199109364874, 18, 1252396573827400, 15, 172592783197572, 15, 291374372595790, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_1 : mkFastRevData { moving_w7_1 with tight := false } = data_w7_1 := by decide +kernel

private theorem htight_w7_1 : mkFastRevData { moving_w7_1 with tight := true } = tight_w7_1 := by decide +kernel

private theorem guards_w7_1_ok : reverseGuardsBool moving_w7_1 = true := by decide +kernel

private theorem rev_w7_1_lo :
    checkBoxFuel data_w7_1 255200996688117746 23 0 data_w7_1.u1d 0 data_w7_1.u1t 0 (cutLevel moving_w7_1 - 1) 0 data_w7_1.u1w = true := by
  decide +kernel

private theorem rev_w7_1_hi :
    checkBoxFuel tight_w7_1 255200996688117746 23 0 tight_w7_1.u1d 0 tight_w7_1.u1t (cutLevel moving_w7_1) tight_w7_1.u1u 0 tight_w7_1.u1w = true := by
  decide +kernel

private theorem rev_w7_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w7_1 Xstar) Xstar ≤ 255200996688117746 :=
  reverse_check_cut (W := moving_w7_1) hdata_w7_1 htight_w7_1 rev_w7_1_lo rev_w7_1_hi hch hle

private def moving_w7_2 := movingWindow (reuseWindow win7) (52, 13, 6, 13) (52, 13, 6, 13)

private def data_w7_2 : FastRevData :=
  { B := 280958625913892075, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 602531490163856, c11 := 37841348145569, c12 := 543093218630347, c13 := 2776922726305303, c14 := 120490928, m00 := 0, m01 := 340913029439, m02 := 1948478323047, m03 := 10813166128603, m04 := 266921, m10 := 340913029439, m11 := -58075330736093, m12 := 0, m13 := 57734417706655, m14 := 40, m20 := 1948478323047, m21 := 0, m22 := -139043645993561, m23 := 68547583835258, m24 := 274246, m30 := 10813166128603, m31 := 57734417706655, m32 := 68547583835258, m33 := -68547583835257, m34 := 1424144, m40 := 266921, m41 := 40, m42 := 274246, m43 := 1424144, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7854864531604496, p0 := ⟨0, 80, 13730482035199, 57, 310883074847261, 47, 105465463937373, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨2045477519754, 25, 4090955347868, 18, 61922958439581, 15, 7884510837680, 15, 5549236761381, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨37144411788643, 11, 82050424680073, 8, 1238616642267, 6, 892450575229392, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1154546225607353, 15, 169441409399502, 15, 277672981474804, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_2 : FastRevData :=
  { B := 280958625913892075, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 49724, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 183, q1d := 161, q1t := 50, q1u := 23, q1w := 50, A1 := 46946, b00 := 74821493510400, b01 := 0, b02 := 68978291160064, b03 := 324725281835136, b04 := 0, c10 := 602531490163856, c11 := 37841348145569, c12 := 543093218630347, c13 := 2776922726305303, c14 := 120490928, m00 := 0, m01 := 340913029439, m02 := 1944077347370, m03 := 10439102372413, m04 := 256162, m10 := 340913029439, m11 := -58304651292236, m12 := 0, m13 := 57963738262798, m14 := 40, m20 := 1944077347370, m21 := 0, m22 := -138749758617789, m23 := 68402840635211, m24 := 273482, m30 := 10439102372413, m31 := 57963738262798, m32 := 68402840635211, m33 := -68402840635210, m34 := 1390132, m40 := 256162, m41 := 40, m42 := 273482, m43 := 1390132, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7854864531604496, p0 := ⟨0, 80, 13730482035199, 57, 310883074847261, 47, 105465463937373, 46, 0, 42, 0, 37, 0, 28, 0, 26⟩, p1 := ⟨2045477519754, 25, 4090955347868, 18, 61922958439581, 15, 7884510837680, 15, 5549236761381, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨37144411788643, 11, 82050424680073, 8, 1238616642267, 6, 892450575229392, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1154546225607353, 15, 169441409399502, 15, 277672981474804, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_2 : mkFastRevData { moving_w7_2 with tight := false } = data_w7_2 := by decide +kernel

private theorem htight_w7_2 : mkFastRevData { moving_w7_2 with tight := true } = tight_w7_2 := by decide +kernel

private theorem guards_w7_2_ok : reverseGuardsBool moving_w7_2 = true := by decide +kernel

private theorem rev_w7_2_lo :
    checkBoxFuel data_w7_2 239397832183761135 23 0 data_w7_2.u1d 0 data_w7_2.u1t 0 (cutLevel moving_w7_2 - 1) 0 data_w7_2.u1w = true := by
  decide +kernel

private theorem rev_w7_2_hi :
    checkBoxFuel tight_w7_2 239397832183761135 23 0 tight_w7_2.u1d 0 tight_w7_2.u1t (cutLevel moving_w7_2) tight_w7_2.u1u 0 tight_w7_2.u1w = true := by
  decide +kernel

private theorem rev_w7_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w7_2 Xstar) Xstar ≤ 239397832183761135 :=
  reverse_check_cut (W := moving_w7_2) hdata_w7_2 htight_w7_2 rev_w7_2_lo rev_w7_2_hi hch hle

theorem price_w7 : AdaptiveCover win7 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (63, 19, 9, 19) at h₀
  change leCap4 (addCap4 s₁ m₁) (158, 51, 24, 51) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 92
  · left
    refine ⟨(63, 19, 9, 19), (158, 51, 24, 51), (63, 19, 9, 19), (92, 51, 24, 51),
      292758832323878743, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w7_0_ok, fun hch hle => rev_w7_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (63, 19, 9, 19)
      simp only [leCap4]; omega
    · change leCap4 m₁ (158, 51, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 35
  · left
    refine ⟨(63, 19, 9, 19), (158, 51, 24, 51), (63, 19, 9, 19), (158, 35, 17, 35),
      292758832323878743, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w7_0_ok, fun hch hle => rev_w7_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (63, 19, 9, 19)
      simp only [leCap4]; omega
    · change leCap4 m₁ (158, 51, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 105
  · right
    refine ⟨(65, 15, 7, 15), (65, 15, 7, 15), (0, 0, 0, 0), (105, 51, 24, 51),
      255200996688117746, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w7_1_ok, fun hch hle => rev_w7_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (65, 15, 7, 15)
      simp only [leCap4]; omega
    · change leCap4 m₁ (65, 15, 7, 15)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 37
  · right
    refine ⟨(65, 15, 7, 15), (65, 15, 7, 15), (0, 0, 0, 0), (158, 37, 18, 37),
      255200996688117746, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w7_1_ok, fun hch hle => rev_w7_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (65, 15, 7, 15)
      simp only [leCap4]; omega
    · change leCap4 m₁ (65, 15, 7, 15)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(52, 13, 6, 13), (52, 13, 6, 13), (0, 0, 0, 0), (158, 51, 24, 51),
    239397832183761135, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w7_2_ok, fun hch hle => rev_w7_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (52, 13, 6, 13)
    simp only [leCap4]; omega
  · change leCap4 m₁ (52, 13, 6, 13)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
