import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win6)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w6_0 := movingWindow win6 (72, 22, 10, 22) (158, 50, 23, 50)

private def data_w6_0 : FastRevData :=
  { B := 354556525718189602, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 687023585845392, c11 := 18347515487978, c12 := 811213688675782, c13 := 2957027244611494, c14 := 957774928, m00 := 0, m01 := 168325808285, m02 := 2719663947824, m03 := 12373287370843, m04 := 2359131, m10 := 168325808285, m11 := -60878912339868, m12 := 0, m13 := 60710586531584, m14 := 51, m20 := 2719663947824, m21 := 0, m22 := -148887411752675, m23 := 73083873902426, m24 := 2490953, m30 := 12373287370843, m31 := 60710586531584, m32 := 73083873902426, m33 := -73083873902425, m34 := 10557393, m40 := 2359131, m41 := 51, m42 := 2490953, m43 := 10557393, m44 := 0, e0 := 0, e1 := 0, e2 := 77869672190402, e3 := 0, e4 := 0, EB := 9383819888762684, p0 := ⟨0, 79, 318186385379291, 56, 55332719574312, 54, 98310035209105, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨1009954942938, 25, 60804373526466, 18, 6099970140992, 18, 0, 15, 4113825098204, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 492927629032856, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨83411678845408, 25, 1080212160636095, 18, 199404676886378, 18, 505320792094399, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private def tight_w6_0 : FastRevData :=
  { B := 354556525718189602, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 687023585845392, c11 := 18347515487978, c12 := 811213688675782, c13 := 2957027244611494, c14 := 957774928, m00 := 0, m01 := 168325808285, m02 := 2713749954308, m03 := 11994446611099, m04 := 2270704, m10 := 168325808285, m11 := -61105960599367, m12 := 0, m13 := 60937634791083, m14 := 51, m20 := 2713749954308, m21 := 0, m22 := -148577912758670, m23 := 72932081402182, m24 := 2484022, m30 := 11994446611099, m31 := 60937634791083, m32 := 72932081402182, m33 := -72932081402181, m34 := 10344157, m40 := 2270704, m41 := 51, m42 := 2484022, m43 := 10344157, m44 := 0, e0 := 0, e1 := 0, e2 := 77869672190402, e3 := 0, e4 := 0, EB := 9383819888762684, p0 := ⟨0, 79, 318186385379291, 56, 55332719574312, 54, 98310035209105, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨1009954942938, 25, 60804373526466, 18, 6099970140992, 18, 0, 15, 4113825098204, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 492927629032856, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨83411678845408, 25, 1080212160636095, 18, 199404676886378, 18, 505320792094399, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private theorem hdata_w6_0 : mkFastRevData { moving_w6_0 with tight := false } = data_w6_0 := by decide +kernel

private theorem htight_w6_0 : mkFastRevData { moving_w6_0 with tight := true } = tight_w6_0 := by decide +kernel

private theorem guards_w6_0_ok : reverseGuardsBool moving_w6_0 = true := by decide +kernel

private theorem rev_w6_0_lo :
    checkBoxFuel data_w6_0 293271166979407099 23 0 data_w6_0.u1d 0 data_w6_0.u1t 0 (cutLevel moving_w6_0 - 1) 0 data_w6_0.u1w = true := by
  decide +kernel

private theorem rev_w6_0_hi :
    checkBoxFuel tight_w6_0 293271166979407099 23 0 tight_w6_0.u1d 0 tight_w6_0.u1t (cutLevel moving_w6_0) tight_w6_0.u1u 0 tight_w6_0.u1w = true := by
  decide +kernel

private theorem rev_w6_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w6_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w6_0 Xstar) Xstar ≤ 293271166979407099 :=
  reverse_check_cut (W := moving_w6_0) hdata_w6_0 htight_w6_0 rev_w6_0_lo rev_w6_0_hi hch hle

private def moving_w6_1 := movingWindow (reuseWindow win6) (72, 16, 8, 16) (72, 16, 8, 16)

private def data_w6_1 : FastRevData :=
  { B := 314475864796645728, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 644527735259801, c11 := 37159522874342, c12 := 713701598039249, c13 := 3013686766628330, c14 := 162635659, m00 := 0, m01 := 340913029439, m02 := 1764783790515, m03 := 11772817190168, m04 := 341743, m10 := 340913029439, m11 := -67220528648076, m12 := 0, m13 := 66879615618638, m14 := 57, m20 := 1764783790515, m21 := 0, m22 := -159069649408123, m23 := 78652432808805, m24 := 248528, m30 := 11772817190168, m31 := 66879615618638, m32 := 78652432808805, m33 := -78652432808804, m34 := 2056565, m40 := 341743, m41 := 57, m42 := 248528, m43 := 2056565, m44 := 0, e0 := 0, e1 := 0, e2 := 77687002983074, e3 := 0, e4 := 0, EB := 8982769991555852, p0 := ⟨0, 79, 295460254425368, 56, 54687282919215, 54, 92331874328372, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨2045478280830, 25, 71986884928997, 18, 9201161679922, 18, 0, 15, 6870448917320, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 450503167960584, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨109532295556346, 25, 1101104711470159, 18, 182648060476558, 18, 529791542780687, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private def tight_w6_1 : FastRevData :=
  { B := 314475864796645728, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 644527735259801, c11 := 37159522874342, c12 := 713701598039249, c13 := 3013686766628330, c14 := 162635659, m00 := 0, m01 := 340913029439, m02 := 1759874641176, m03 := 11396296941672, m04 := 328400, m10 := 340913029439, m11 := -67443883437190, m12 := 0, m13 := 67102970407752, m14 := 57, m20 := 1759874641176, m21 := 0, m22 := -158758409340020, m23 := 78499267349423, m24 := 247837, m30 := 11396296941672, m31 := 67102970407752, m32 := 78499267349423, m33 := -78499267349422, m34 := 2007472, m40 := 328400, m41 := 57, m42 := 247837, m43 := 2007472, m44 := 0, e0 := 0, e1 := 0, e2 := 77687002983074, e3 := 0, e4 := 0, EB := 8982769991555852, p0 := ⟨0, 79, 295460254425368, 56, 54687282919215, 54, 92331874328372, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨2045478280830, 25, 71986884928997, 18, 9201161679922, 18, 0, 15, 6870448917320, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 450503167960584, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨109532295556346, 25, 1101104711470159, 18, 182648060476558, 18, 529791542780687, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private theorem hdata_w6_1 : mkFastRevData { moving_w6_1 with tight := false } = data_w6_1 := by decide +kernel

private theorem htight_w6_1 : mkFastRevData { moving_w6_1 with tight := true } = tight_w6_1 := by decide +kernel

private theorem guards_w6_1_ok : reverseGuardsBool moving_w6_1 = true := by decide +kernel

private theorem rev_w6_1_lo :
    checkBoxFuel data_w6_1 256261476535401164 23 0 data_w6_1.u1d 0 data_w6_1.u1t 0 (cutLevel moving_w6_1 - 1) 0 data_w6_1.u1w = true := by
  decide +kernel

private theorem rev_w6_1_hi :
    checkBoxFuel tight_w6_1 256261476535401164 23 0 tight_w6_1.u1d 0 tight_w6_1.u1t (cutLevel moving_w6_1) tight_w6_1.u1u 0 tight_w6_1.u1w = true := by
  decide +kernel

private theorem rev_w6_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w6_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w6_1 Xstar) Xstar ≤ 256261476535401164 :=
  reverse_check_cut (W := moving_w6_1) hdata_w6_1 htight_w6_1 rev_w6_1_lo rev_w6_1_hi hch hle

private def moving_w6_2 := movingWindow (reuseWindow win6) (50, 11, 5, 11) (50, 11, 5, 11)

private def data_w6_2 : FastRevData :=
  { B := 273593463471991210, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 571176692987695, c11 := 37159522079371, c12 := 718477246203328, c13 := 2579644826186176, c14 := 105154215, m00 := 0, m01 := 340913029439, m02 := 2294707582651, m03 := 10072743364546, m04 := 220398, m10 := 340913029439, m11 := -57616190956009, m12 := 0, m13 := 57275277926571, m14 := 40, m20 := 2294707582651, m21 := 0, m22 := -136990750164880, m23 := 67348021291116, m24 := 303224, m30 := 10072743364546, m31 := 57275277926571, m32 := 67348021291116, m33 := -67348021291115, m34 := 1268761, m40 := 220398, m41 := 40, m42 := 303224, m43 := 1268761, m44 := 0, e0 := 0, e1 := 0, e2 := 64948948414796, e3 := 0, e4 := 0, EB := 8209610677566630, p0 := ⟨0, 79, 260413118955868, 56, 48688053461794, 54, 85652191284085, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨2045478249754, 25, 62447998893192, 18, 9158406064111, 18, 0, 15, 6858958434292, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 441211050914583, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨49219522542243, 25, 969285456499861, 18, 161742179677791, 18, 463565964841639, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private def tight_w6_2 : FastRevData :=
  { B := 273593463471991210, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 45002, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 137, q1d := 159, q1t := 50, q1u := 22, q1w := 50, A1 := 46763, b00 := 74586235004400, b01 := 0, b02 := 68761405223104, b03 := 323704259919096, b04 := 0, c10 := 571176692987695, c11 := 37159522079371, c12 := 718477246203328, c13 := 2579644826186176, c14 := 105154215, m00 := 0, m01 := 340913029439, m02 := 2289370800381, m03 := 9700712303004, m04 := 211335, m10 := 340913029439, m11 := -57846554706386, m12 := 0, m13 := 57505641676948, m14 := 40, m20 := 2289370800381, m21 := 0, m22 := -136702078760282, m23 := 67206353979952, m24 := 302384, m30 := 9700712303004, m31 := 57505641676948, m32 := 67206353979952, m33 := -67206353979951, m34 := 1235276, m40 := 211335, m41 := 40, m42 := 302384, m43 := 1235276, m44 := 0, e0 := 0, e1 := 0, e2 := 64948948414796, e3 := 0, e4 := 0, EB := 8209610677566630, p0 := ⟨0, 79, 260413118955868, 56, 48688053461794, 54, 85652191284085, 47, 0, 41, 0, 36, 0, 27, 0, 26⟩, p1 := ⟨2045478249754, 25, 62447998893192, 18, 9158406064111, 18, 0, 15, 6858958434292, 13, 0, 11, 0, 8, 0, 8⟩, p2 := ⟨0, 11, 0, 9, 441211050914583, 8, 0, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨49219522542243, 25, 969285456499861, 18, 161742179677791, 18, 463565964841639, 15, 0, 13, 0, 11, 0, 8, 0, 8⟩ }

private theorem hdata_w6_2 : mkFastRevData { moving_w6_2 with tight := false } = data_w6_2 := by decide +kernel

private theorem htight_w6_2 : mkFastRevData { moving_w6_2 with tight := true } = tight_w6_2 := by decide +kernel

private theorem guards_w6_2_ok : reverseGuardsBool moving_w6_2 = true := by decide +kernel

private theorem rev_w6_2_lo :
    checkBoxFuel data_w6_2 240409546369015575 23 0 data_w6_2.u1d 0 data_w6_2.u1t 0 (cutLevel moving_w6_2 - 1) 0 data_w6_2.u1w = true := by
  decide +kernel

private theorem rev_w6_2_hi :
    checkBoxFuel tight_w6_2 240409546369015575 23 0 tight_w6_2.u1d 0 tight_w6_2.u1t (cutLevel moving_w6_2) tight_w6_2.u1u 0 tight_w6_2.u1w = true := by
  decide +kernel

private theorem rev_w6_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w6_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w6_2 Xstar) Xstar ≤ 240409546369015575 :=
  reverse_check_cut (W := moving_w6_2) hdata_w6_2 htight_w6_2 rev_w6_2_lo rev_w6_2_hi hch hle

theorem price_w6 : AdaptiveCover win6 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (72, 22, 10, 22) at h₀
  change leCap4 (addCap4 s₁ m₁) (158, 50, 23, 50) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 85
  · left
    refine ⟨(72, 22, 10, 22), (158, 50, 23, 50), (72, 22, 10, 22), (85, 50, 23, 50),
      293271166979407099, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w6_0_ok, fun hch hle => rev_w6_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (72, 22, 10, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (158, 50, 23, 50)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 33
  · left
    refine ⟨(72, 22, 10, 22), (158, 50, 23, 50), (72, 22, 10, 22), (158, 33, 16, 33),
      293271166979407099, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w6_0_ok, fun hch hle => rev_w6_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (72, 22, 10, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (158, 50, 23, 50)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 107
  · right
    refine ⟨(72, 16, 8, 16), (72, 16, 8, 16), (0, 0, 0, 0), (107, 50, 23, 50),
      256261476535401164, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w6_1_ok, fun hch hle => rev_w6_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (72, 16, 8, 16)
      simp only [leCap4]; omega
    · change leCap4 m₁ (72, 16, 8, 16)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 38
  · right
    refine ⟨(72, 16, 8, 16), (72, 16, 8, 16), (0, 0, 0, 0), (158, 38, 19, 38),
      256261476535401164, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w6_1_ok, fun hch hle => rev_w6_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (72, 16, 8, 16)
      simp only [leCap4]; omega
    · change leCap4 m₁ (72, 16, 8, 16)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(50, 11, 5, 11), (50, 11, 5, 11), (0, 0, 0, 0), (158, 50, 23, 50),
    240409546369015575, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w6_2_ok, fun hch hle => rev_w6_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (50, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (50, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
