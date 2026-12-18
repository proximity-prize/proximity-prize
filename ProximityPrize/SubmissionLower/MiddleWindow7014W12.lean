import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win12)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w12_0 := movingWindow win12 (49, 14, 6, 14) (137, 43, 19, 43)

private def data_w12_0 : FastRevData :=
  { B := 324427526033530463, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 58406, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 51, q1u := 23, q1w := 51, A1 := 46198, b00 := 72169061448000, b01 := 0, b02 := 87685409659320, b03 := 314657107913280, b04 := 0, c10 := 661660881051704, c11 := 18136574829224, c12 := 768004887484389, c13 := 2908567476837951, c14 := 642412376, m00 := 0, m01 := 161933688983, m02 := 2964524346534, m03 := 11473504874798, m04 := 1503406, m10 := 161933688983, m11 := -59263171410196, m12 := 0, m13 := 59101237721214, m14 := 36, m20 := 2964524346534, m21 := 0, m22 := -144114009538556, m23 := 70574742596012, m24 := 2116239, m30 := 11473504874798, m31 := 59101237721214, m32 := 70574742596012, m33 := -70574742596011, m34 := 6836901, m40 := 1503406, m41 := 36, m42 := 2116239, m43 := 6836901, m44 := 0, e0 := 283952537005699, e1 := 2429075916093, e2 := 0, e3 := 1192422055900211, e4 := 262162926, EB := 12755939841336969, p0 := ⟨0, 81, 97984975414973, 61, 134756451785500, 50, 108248247326074, 46, 0, 40, 58378806186311, 35, 135490149727928, 33, 0, 30⟩, p1 := ⟨2267070821002, 25, 1619336243522, 19, 3400607380551, 16, 1295469519316, 14, 323869120978, 13, 2267070987862, 11, 1133536059329, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 23266901101022, 7, 36609883896447, 6, 66108830557655, 6, 171018261970264, 5, 682060464240346, 4, 0, 4⟩, p3 := ⟨4804893695659, 25, 363429346439125, 19, 683735344530700, 16, 422528693448673, 14, 0, 13, 319653196896900, 11, 220056946892105, 10, 0, 10⟩ }

private def tight_w12_0 : FastRevData :=
  { B := 324427526033530463, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 58406, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 51, q1u := 23, q1w := 51, A1 := 46198, b00 := 72169061448000, b01 := 0, b02 := 87685409659320, b03 := 314657107913280, b04 := 0, c10 := 661660881051704, c11 := 18136574829224, c12 := 768004887484389, c13 := 2908567476837951, c14 := 642412376, m00 := 0, m01 := 161933688983, m02 := 2944990016490, m03 := 10232358999123, m04 := 1322737, m10 := 161933688983, m11 := -60027354060620, m12 := 0, m13 := 59865420371638, m14 := 36, m20 := 2944990016490, m21 := 0, m22 := -143140548758009, m23 := 70097779370761, m24 := 2098616, m30 := 10232358999123, m31 := 59865420371638, m32 := 70097779370761, m33 := -70097779370760, m34 := 6376876, m40 := 1322737, m41 := 36, m42 := 2098616, m43 := 6376876, m44 := 0, e0 := 283952537005699, e1 := 2429075916093, e2 := 0, e3 := 1192422055900211, e4 := 262162926, EB := 12755939841336969, p0 := ⟨0, 81, 97984975414973, 61, 134756451785500, 50, 108248247326074, 46, 0, 40, 58378806186311, 35, 135490149727928, 33, 0, 30⟩, p1 := ⟨2267070821002, 25, 1619336243522, 19, 3400607380551, 16, 1295469519316, 14, 323869120978, 13, 2267070987862, 11, 1133536059329, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 23266901101022, 7, 36609883896447, 6, 66108830557655, 6, 171018261970264, 5, 682060464240346, 4, 0, 4⟩, p3 := ⟨4804893695659, 25, 363429346439125, 19, 683735344530700, 16, 422528693448673, 14, 0, 13, 319653196896900, 11, 220056946892105, 10, 0, 10⟩ }

private theorem hdata_w12_0 : mkFastRevData { moving_w12_0 with tight := false } = data_w12_0 := by decide +kernel

private theorem htight_w12_0 : mkFastRevData { moving_w12_0 with tight := true } = tight_w12_0 := by decide +kernel

private theorem guards_w12_0_ok : reverseGuardsBool moving_w12_0 = true := by decide +kernel

private theorem rev_w12_0_lo :
    checkBoxFuel data_w12_0 285351944159336270 23 0 data_w12_0.u1d 0 data_w12_0.u1t 0 (cutLevel moving_w12_0 - 1) 0 data_w12_0.u1w = true := by
  decide +kernel

private theorem rev_w12_0_hi :
    checkBoxFuel tight_w12_0 285351944159336270 23 0 tight_w12_0.u1d 0 tight_w12_0.u1t (cutLevel moving_w12_0) tight_w12_0.u1u 0 tight_w12_0.u1w = true := by
  decide +kernel

private theorem rev_w12_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_0 Xstar) Xstar ≤ 285351944159336270 :=
  reverse_check_cut (W := moving_w12_0) hdata_w12_0 htight_w12_0 rev_w12_0_lo rev_w12_0_hi hch hle

private def moving_w12_1 := movingWindow win12 (49, 14, 6, 14) (54, 13, 6, 13)

private def data_w12_1 : FastRevData :=
  { B := 293080408280006638, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 58406, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 51, q1u := 23, q1w := 51, A1 := 46198, b00 := 72169061448000, b01 := 0, b02 := 87685409659320, b03 := 314657107913280, b04 := 0, c10 := 639379133444503, c11 := 18136574829224, c12 := 750699531296599, c13 := 2820788466113690, c14 := 506759424, m00 := 0, m01 := 161933688983, m02 := 2905929919600, m03 := 11063343886260, m04 := 1159985, m10 := 161933688983, m11 := -57856905163778, m12 := 0, m13 := 57694971474796, m14 := 36, m20 := 2905929919600, m21 := 0, m22 := -140422560641709, m23 := 68758315361055, m24 := 1683315, m30 := 11063343886260, m31 := 57694971474796, m32 := 68758315361055, m33 := -68758315361054, m34 := 5469881, m40 := 1159985, m41 := 36, m42 := 1683315, m43 := 5469881, m44 := 0, e0 := 278249910481417, e1 := 2429075916093, e2 := 0, e3 := 1170563083494312, e4 := 207519328, EB := 12499333049136696, p0 := ⟨0, 81, 91846823729582, 61, 131241467611946, 50, 105611387829180, 46, 0, 40, 56669404193820, 35, 132557461638507, 33, 0, 30⟩, p1 := ⟨2267070821002, 25, 1619336243522, 19, 3400607380551, 16, 1295469519316, 14, 323869120978, 13, 2267070987862, 11, 1133536059329, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 20004559202904, 7, 35965243232546, 6, 64157347565457, 6, 168211575989281, 5, 672210082124524, 4, 0, 4⟩, p3 := ⟨0, 25, 345732227455372, 19, 667858900187079, 16, 413797703833815, 14, 0, 13, 311233537124349, 11, 215359543827368, 10, 0, 10⟩ }

private def tight_w12_1 : FastRevData :=
  { B := 293080408280006638, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 58406, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 163, q1t := 51, q1u := 23, q1w := 51, A1 := 46198, b00 := 72169061448000, b01 := 0, b02 := 87685409659320, b03 := 314657107913280, b04 := 0, c10 := 639379133444503, c11 := 18136574829224, c12 := 750699531296599, c13 := 2820788466113690, c14 := 506759424, m00 := 0, m01 := 161933688983, m02 := 2886395589556, m03 := 9822198010584, m04 := 1020585, m10 := 161933688983, m11 := -58621087814202, m12 := 0, m13 := 58459154125220, m14 := 36, m20 := 2886395589556, m21 := 0, m22 := -139449099861163, m23 := 68281352135804, m24 := 1669297, m30 := 9822198010584, m31 := 58459154125220, m32 := 68281352135804, m33 := -68281352135803, m34 := 5089096, m40 := 1020585, m41 := 36, m42 := 1669297, m43 := 5089096, m44 := 0, e0 := 278249910481417, e1 := 2429075916093, e2 := 0, e3 := 1170563083494312, e4 := 207519328, EB := 12499333049136696, p0 := ⟨0, 81, 91846823729582, 61, 131241467611946, 50, 105611387829180, 46, 0, 40, 56669404193820, 35, 132557461638507, 33, 0, 30⟩, p1 := ⟨2267070821002, 25, 1619336243522, 19, 3400607380551, 16, 1295469519316, 14, 323869120978, 13, 2267070987862, 11, 1133536059329, 10, 0, 10⟩, p2 := ⟨0, 11, 0, 8, 20004559202904, 7, 35965243232546, 6, 64157347565457, 6, 168211575989281, 5, 672210082124524, 4, 0, 4⟩, p3 := ⟨0, 25, 345732227455372, 19, 667858900187079, 16, 413797703833815, 14, 0, 13, 311233537124349, 11, 215359543827368, 10, 0, 10⟩ }

private theorem hdata_w12_1 : mkFastRevData { moving_w12_1 with tight := false } = data_w12_1 := by decide +kernel

private theorem htight_w12_1 : mkFastRevData { moving_w12_1 with tight := true } = tight_w12_1 := by decide +kernel

private theorem guards_w12_1_ok : reverseGuardsBool moving_w12_1 = true := by decide +kernel

private theorem rev_w12_1_lo :
    checkBoxFuel data_w12_1 252549790304874216 23 0 data_w12_1.u1d 0 data_w12_1.u1t 0 (cutLevel moving_w12_1 - 1) 0 data_w12_1.u1w = true := by
  decide +kernel

private theorem rev_w12_1_hi :
    checkBoxFuel tight_w12_1 252549790304874216 23 0 tight_w12_1.u1d 0 tight_w12_1.u1t (cutLevel moving_w12_1) tight_w12_1.u1u 0 tight_w12_1.u1w = true := by
  decide +kernel

private theorem rev_w12_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_1 Xstar) Xstar ≤ 252549790304874216 :=
  reverse_check_cut (W := moving_w12_1) hdata_w12_1 htight_w12_1 rev_w12_1_lo rev_w12_1_hi hch hle

theorem price_w12 : PriceCover win12 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (49, 14, 6, 14) at h₀
  change leCap4 (addCap4 s₁ m₁) (137, 43, 19, 43) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₁.1 ≤ 82
  · refine ⟨(49, 14, 6, 14), (137, 43, 19, 43), (49, 14, 6, 14), (82, 43, 19, 43),
        285351944159336270, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_0_ok, fun hch hle => rev_w12_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (49, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (137, 43, 19, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases hw : s₁.2.2.2 ≤ 29
  · refine ⟨(49, 14, 6, 14), (137, 43, 19, 43), (49, 14, 6, 14), (137, 29, 14, 29),
        285351944159336270, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_0_ok, fun hch hle => rev_w12_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (49, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (137, 43, 19, 43)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(49, 14, 6, 14), (54, 13, 6, 13), (49, 14, 6, 14), (137, 43, 19, 43),
        252549790304874216, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_1_ok, fun hch hle => rev_w12_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (49, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (54, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
