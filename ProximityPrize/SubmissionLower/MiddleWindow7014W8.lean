import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win8)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w8_0 := movingWindow win8 (65, 20, 9, 20) (156, 50, 22, 50)

private def data_w8_0 : FastRevData :=
  { B := 339090051553488857, u0d := 144, u0t := 44, u0u := 21, u0w := 45, u0a := 127394, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 136, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 17449, b00 := 71746623143496, b01 := 14249577585600, b02 := 51939710299512, b03 := 313490706883200, b04 := 0, c10 := 662596012566177, c11 := 17842593068328, c12 := 566112357116491, c13 := 2906508737348922, c14 := 853366379, m00 := 0, m01 := 168326342129, m02 := 2133201240064, m03 := 12101583399992, m04 := 2114559, m10 := 168326342129, m11 := -58656945873251, m12 := 0, m13 := 58488619531123, m14 := 46, m20 := 2133201240064, m21 := 0, m22 := -143313607102290, m23 := 70590202931114, m24 := 2050574, m30 := 12101583399992, m31 := 58488619531123, m32 := 70590202931114, m33 := -70590202931113, m34 := 9526594, m40 := 2114559, m41 := 46, m42 := 2050574, m43 := 9526594, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6951441281560604, p0 := ⟨0, 78, 37246043308276, 56, 166494012937023, 45, 54854365472181, 41, 277875642479954, 39, 85129454530395, 37, 0, 33, 0, 26⟩, p1 := ⟨1514875301207, 25, 1346606355006, 18, 2356561109174, 15, 4039819364708, 14, 2356561295290, 12, 504977434285, 12, 0, 11, 44219091103703, 8⟩, p2 := ⟨97329546653046, 11, 0, 8, 0, 7, 0, 6, 0, 6, 361091387717906, 6, 0, 5, 492245483996036, 3⟩, p3 := ⟨0, 25, 73834667123317, 18, 709842786666336, 15, 584696664716952, 14, 943688624375922, 12, 59960540050320, 12, 0, 11, 0, 8⟩ }

private def tight_w8_0 : FastRevData :=
  { B := 339090051553488857, u0d := 144, u0t := 44, u0u := 21, u0w := 45, u0a := 127394, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 136, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 17449, b00 := 71746623143496, b01 := 14249577585600, b02 := 51939710299512, b03 := 313490706883200, b04 := 0, c10 := 662596012566177, c11 := 17842593068328, c12 := 566112357116491, c13 := 2906508737348922, c14 := 853366379, m00 := 0, m01 := 168326342129, m02 := 2129273918818, m03 := 11724315102856, m04 := 2032801, m10 := 168326342129, m11 := -58885957793373, m12 := 0, m13 := 58717631451245, m14 := 46, m20 := 2129273918818, m21 := 0, m22 := -143013167027017, m23 := 70441946554101, m24 := 2044867, m30 := 11724315102856, m31 := 58717631451245, m32 := 70441946554101, m33 := -70441946554100, m34 := 9331884, m40 := 2032801, m41 := 46, m42 := 2044867, m43 := 9331884, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6951441281560604, p0 := ⟨0, 78, 37246043308276, 56, 166494012937023, 45, 54854365472181, 41, 277875642479954, 39, 85129454530395, 37, 0, 33, 0, 26⟩, p1 := ⟨1514875301207, 25, 1346606355006, 18, 2356561109174, 15, 4039819364708, 14, 2356561295290, 12, 504977434285, 12, 0, 11, 44219091103703, 8⟩, p2 := ⟨97329546653046, 11, 0, 8, 0, 7, 0, 6, 0, 6, 361091387717906, 6, 0, 5, 492245483996036, 3⟩, p3 := ⟨0, 25, 73834667123317, 18, 709842786666336, 15, 584696664716952, 14, 943688624375922, 12, 59960540050320, 12, 0, 11, 0, 8⟩ }

private theorem hdata_w8_0 : mkFastRevData { moving_w8_0 with tight := false } = data_w8_0 := by decide +kernel

private theorem htight_w8_0 : mkFastRevData { moving_w8_0 with tight := true } = tight_w8_0 := by decide +kernel

private theorem guards_w8_0_ok : reverseGuardsBool moving_w8_0 = true := by decide +kernel

private theorem rev_w8_0_lo :
    checkBoxFuel data_w8_0 276396395009720570 23 0 data_w8_0.u1d 0 data_w8_0.u1t 0 (cutLevel moving_w8_0 - 1) 0 data_w8_0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_hi :
    checkBoxFuel tight_w8_0 276396395009720570 23 0 tight_w8_0.u1d 0 tight_w8_0.u1t (cutLevel moving_w8_0) tight_w8_0.u1u 0 tight_w8_0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w8_0 Xstar) Xstar ≤ 276396395009720570 :=
  reverse_check_cut (W := moving_w8_0) hdata_w8_0 htight_w8_0 rev_w8_0_lo rev_w8_0_hi hch hle

private def moving_w8_1 := movingWindow win8 (45, 20, 9, 20) (156, 50, 22, 50)

private def data_w8_1 : FastRevData :=
  { B := 327209504462128364, u0d := 144, u0t := 44, u0u := 21, u0w := 45, u0a := 127394, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 136, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 17449, b00 := 71746623143496, b01 := 14249577585600, b02 := 51939710299512, b03 := 313490706883200, b04 := 0, c10 := 660390962831023, c11 := 17842592719348, c12 := 536710646020013, c13 := 2737928142266018, c14 := 752238828, m00 := 0, m01 := 168326342129, m02 := 2126865366336, m03 := 12060400220761, m04 := 2105064, m10 := 168326342129, m11 := -51559740879971, m12 := 0, m13 := 51391414537843, m14 := 26, m20 := 2126865366336, m21 := 0, m22 := -129030494883540, m23 := 63451814758603, m24 := 1736104, m30 := 12060400220761, m31 := 51391414537843, m32 := 63451814758603, m33 := -63451814758602, m34 := 7678344, m40 := 2105064, m41 := 26, m42 := 1736104, m43 := 7678344, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6806804672989985, p0 := ⟨0, 78, 37270672172958, 56, 165899210792641, 45, 54647688488382, 41, 276813178299841, 39, 84785999358416, 37, 0, 33, 0, 26⟩, p1 := ⟨1514875468987, 25, 1346606403386, 18, 2356561199094, 15, 4039819379548, 14, 2356561304290, 12, 504977430185, 12, 0, 11, 37238443953604, 8⟩, p2 := ⟨90490627437463, 11, 0, 8, 0, 7, 0, 6, 0, 6, 345536178601166, 6, 0, 5, 443471224768061, 3⟩, p3 := ⟨0, 25, 42018668237832, 18, 665559786573555, 15, 568045902902587, 14, 896891597441820, 12, 59148599463595, 12, 0, 11, 0, 8⟩ }

private def tight_w8_1 : FastRevData :=
  { B := 327209504462128364, u0d := 144, u0t := 44, u0u := 21, u0w := 45, u0a := 127394, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 136, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 17449, b00 := 71746623143496, b01 := 14249577585600, b02 := 51939710299512, b03 := 313490706883200, b04 := 0, c10 := 660390962831023, c11 := 17842592719348, c12 := 536710646020013, c13 := 2737928142266018, c14 := 752238828, m00 := 0, m01 := 168326342129, m02 := 2122968727287, m03 := 11684907655790, m04 := 2023692, m10 := 168326342129, m11 := -51797876918494, m12 := 0, m13 := 51629550576366, m14 := 26, m20 := 2122968727287, m21 := 0, m22 := -128751885191596, m23 := 63314458232155, m24 := 1731288, m30 := 11684907655790, m31 := 51629550576366, m32 := 63314458232155, m33 := -63314458232154, m34 := 7545845, m40 := 2023692, m41 := 26, m42 := 1731288, m43 := 7545845, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6806804672989985, p0 := ⟨0, 78, 37270672172958, 56, 165899210792641, 45, 54647688488382, 41, 276813178299841, 39, 84785999358416, 37, 0, 33, 0, 26⟩, p1 := ⟨1514875468987, 25, 1346606403386, 18, 2356561199094, 15, 4039819379548, 14, 2356561304290, 12, 504977430185, 12, 0, 11, 37238443953604, 8⟩, p2 := ⟨90490627437463, 11, 0, 8, 0, 7, 0, 6, 0, 6, 345536178601166, 6, 0, 5, 443471224768061, 3⟩, p3 := ⟨0, 25, 42018668237832, 18, 665559786573555, 15, 568045902902587, 14, 896891597441820, 12, 59148599463595, 12, 0, 11, 0, 8⟩ }

private theorem hdata_w8_1 : mkFastRevData { moving_w8_1 with tight := false } = data_w8_1 := by decide +kernel

private theorem htight_w8_1 : mkFastRevData { moving_w8_1 with tight := true } = tight_w8_1 := by decide +kernel

private theorem guards_w8_1_ok : reverseGuardsBool moving_w8_1 = true := by decide +kernel

private theorem rev_w8_1_lo :
    checkBoxFuel data_w8_1 273645510518609115 23 0 data_w8_1.u1d 0 data_w8_1.u1t 0 (cutLevel moving_w8_1 - 1) 0 data_w8_1.u1w = true := by
  decide +kernel

private theorem rev_w8_1_hi :
    checkBoxFuel tight_w8_1 273645510518609115 23 0 tight_w8_1.u1d 0 tight_w8_1.u1t (cutLevel moving_w8_1) tight_w8_1.u1u 0 tight_w8_1.u1w = true := by
  decide +kernel

private theorem rev_w8_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w8_1 Xstar) Xstar ≤ 273645510518609115 :=
  reverse_check_cut (W := moving_w8_1) hdata_w8_1 htight_w8_1 rev_w8_1_lo rev_w8_1_hi hch hle

theorem price_w8 : PriceCover win8 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (65, 20, 9, 20) at h₀
  change leCap4 (addCap4 s₁ m₁) (156, 50, 22, 50) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 19
  · refine ⟨(65, 20, 9, 20), (156, 50, 22, 50), (20, 20, 9, 20), (156, 50, 22, 50),
        276396395009720570, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w8_0_ok, fun hch hle => rev_w8_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (65, 20, 9, 20)
      simp only [leCap4]; omega
    · change leCap4 m₁ (156, 50, 22, 50)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(45, 20, 9, 20), (156, 50, 22, 50), (65, 20, 9, 20), (156, 50, 22, 50),
        273645510518609115, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w8_1_ok, fun hch hle => rev_w8_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (45, 20, 9, 20)
      simp only [leCap4]; omega
    · change leCap4 m₁ (156, 50, 22, 50)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
