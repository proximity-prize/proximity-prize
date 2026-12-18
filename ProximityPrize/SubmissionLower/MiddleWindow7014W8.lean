import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win8)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w8_0 := movingWindow win8 (60, 18, 8, 18) (162, 51, 24, 51)

private def data_w8_0 : FastRevData :=
  { B := 338794766680411560, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 667506389968792, c11 := 17650773527478, c12 := 684663157613879, c13 := 2885296992561933, c14 := 798286244, m00 := 0, m01 := 161933688983, m02 := 2462579068772, m03 := 11814596407872, m04 := 1927822, m10 := 161933688983, m11 := -57791592249298, m12 := 0, m13 := 57629658560316, m14 := 43, m20 := 2462579068772, m21 := 0, m22 := -141351089005144, m23 := 69444254968187, m24 := 2063713, m30 := 11814596407872, m31 := 57629658560316, m32 := 69444254968187, m33 := -69444254968186, m34 := 8673867, m40 := 1927822, m41 := 43, m42 := 2063713, m43 := 8673867, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8759807843535481, p0 := ⟨0, 80, 60286764480082, 58, 301318009986178, 50, 38311003565350, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨1781269872796, 25, 3238673167813, 18, 142554502782635, 15, 4863961355794, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨50226104586322, 11, 0, 8, 0, 7, 1037920854245073, 7, 0, 5, 104585478207619, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 389669149556543, 18, 1140513673123288, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_0 : FastRevData :=
  { B := 338794766680411560, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 667506389968792, c11 := 17650773527478, c12 := 684663157613879, c13 := 2885296992561933, c14 := 798286244, m00 := 0, m01 := 161933688983, m02 := 2457179002316, m03 := 11437519892402, m04 := 1853773, m10 := 161933688983, m11 := -58021885140202, m12 := 0, m13 := 57859951451220, m14 := 43, m20 := 2457179002316, m21 := 0, m22 := -141052121689557, m23 := 69297471343622, m24 := 2057974, m30 := 11437519892402, m31 := 57859951451220, m32 := 69297471343622, m33 := -69297471343621, m34 := 8492576, m40 := 1853773, m41 := 43, m42 := 2057974, m43 := 8492576, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8759807843535481, p0 := ⟨0, 80, 60286764480082, 58, 301318009986178, 50, 38311003565350, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨1781269872796, 25, 3238673167813, 18, 142554502782635, 15, 4863961355794, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨50226104586322, 11, 0, 8, 0, 7, 1037920854245073, 7, 0, 5, 104585478207619, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 389669149556543, 18, 1140513673123288, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_0 : mkFastRevData { moving_w8_0 with tight := false } = data_w8_0 := by decide +kernel

private theorem htight_w8_0 : mkFastRevData { moving_w8_0 with tight := true } = tight_w8_0 := by decide +kernel

private theorem guards_w8_0_ok : reverseGuardsBool moving_w8_0 = true := by decide +kernel

private theorem rev_w8_0_lo :
    checkBoxFuel data_w8_0 292396837124019307 23 0 data_w8_0.u1d 0 data_w8_0.u1t 0 (cutLevel moving_w8_0 - 1) 0 data_w8_0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_hi :
    checkBoxFuel tight_w8_0 292396837124019307 23 0 tight_w8_0.u1d 0 tight_w8_0.u1t (cutLevel moving_w8_0) tight_w8_0.u1u 0 tight_w8_0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w8_0 Xstar) Xstar ≤ 292396837124019307 :=
  reverse_check_cut (W := moving_w8_0) hdata_w8_0 htight_w8_0 rev_w8_0_lo rev_w8_0_hi hch hle

private def moving_w8_1 := movingWindow (reuseWindow win8) (64, 14, 7, 14) (64, 14, 7, 14)

private def data_w8_1 : FastRevData :=
  { B := 299578878046067599, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 634933883486159, c11 := 37159521902918, c12 := 592061553567502, c13 := 2965669598233024, c14 := 143746199, m00 := 0, m01 := 340913029439, m02 := 1586320877504, m03 := 11393178601890, m04 := 295936, m10 := 340913029439, m11 := -63893531317979, m12 := 0, m13 := 63552618288541, m14 := 51, m20 := 1586320877504, m21 := 0, m22 := -151477914658363, m23 := 74945796890430, m24 := 198962, m30 := 11393178601890, m31 := 63552618288541, m32 := 74945796890430, m33 := -74945796890429, m34 := 1800348, m40 := 295936, m41 := 51, m42 := 198962, m43 := 1800348, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8494939382938256, p0 := ⟨0, 80, 52720961330993, 58, 287722797506588, 50, 41838234966178, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨3750042486460, 25, 6818259863101, 18, 158108790952643, 15, 6300037205021, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨44495965237480, 11, 0, 8, 0, 7, 1029334795514075, 7, 0, 5, 95099012716787, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 410222956959771, 18, 1175273979843428, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_1 : FastRevData :=
  { B := 299578878046067599, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 634933883486159, c11 := 37159521902918, c12 := 592061553567502, c13 := 2965669598233024, c14 := 143746199, m00 := 0, m01 := 340913029439, m02 := 1581902643099, m03 := 11017099409780, m04 := 284283, m10 := 340913029439, m11 := -64119390540310, m12 := 0, m13 := 63778477510872, m14 := 51, m20 := 1581902643099, m21 := 0, m22 := -151173056484400, m23 := 74795576920652, m24 := 198408, m30 := 11017099409780, m31 := 63778477510872, m32 := 74795576920652, m33 := -74795576920651, m34 := 1756658, m40 := 284283, m41 := 51, m42 := 198408, m43 := 1756658, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8494939382938256, p0 := ⟨0, 80, 52720961330993, 58, 287722797506588, 50, 41838234966178, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨3750042486460, 25, 6818259863101, 18, 158108790952643, 15, 6300037205021, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨44495965237480, 11, 0, 8, 0, 7, 1029334795514075, 7, 0, 5, 95099012716787, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 410222956959771, 18, 1175273979843428, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_1 : mkFastRevData { moving_w8_1 with tight := false } = data_w8_1 := by decide +kernel

private theorem htight_w8_1 : mkFastRevData { moving_w8_1 with tight := true } = tight_w8_1 := by decide +kernel

private theorem guards_w8_1_ok : reverseGuardsBool moving_w8_1 = true := by decide +kernel

private theorem rev_w8_1_lo :
    checkBoxFuel data_w8_1 253387550486266959 23 0 data_w8_1.u1d 0 data_w8_1.u1t 0 (cutLevel moving_w8_1 - 1) 0 data_w8_1.u1w = true := by
  decide +kernel

private theorem rev_w8_1_hi :
    checkBoxFuel tight_w8_1 253387550486266959 23 0 tight_w8_1.u1d 0 tight_w8_1.u1t (cutLevel moving_w8_1) tight_w8_1.u1u 0 tight_w8_1.u1w = true := by
  decide +kernel

private theorem rev_w8_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w8_1 Xstar) Xstar ≤ 253387550486266959 :=
  reverse_check_cut (W := moving_w8_1) hdata_w8_1 htight_w8_1 rev_w8_1_lo rev_w8_1_hi hch hle

private def moving_w8_2 := movingWindow (reuseWindow win8) (51, 11, 5, 11) (51, 11, 5, 11)

private def data_w8_2 : FastRevData :=
  { B := 275432145695621777, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 589678511929181, c11 := 37159521570748, c12 := 631677773747810, c13 := 2686597501716928, c14 := 109137731, m00 := 0, m01 := 340913029439, m02 := 2122944891433, m03 := 10263858883923, m04 := 223135, m10 := 340913029439, m11 := -58241985226076, m12 := 0, m13 := 57901072196638, m14 := 41, m20 := 2122944891433, m21 := 0, m22 := -138452807052554, m23 := 68164931080561, m24 := 291063, m30 := 10263858883923, m31 := 57901072196638, m32 := 68164931080561, m33 := -68164931080560, m34 := 1308623, m40 := 223135, m41 := 41, m42 := 291063, m43 := 1308623, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8002193722518502, p0 := ⟨0, 80, 43199410266746, 58, 273330556542075, 50, 35624487374301, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨3750042650650, 25, 6818260005391, 18, 146716049458390, 15, 6270341632193, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨45228614102642, 11, 0, 8, 0, 7, 1002254711331624, 7, 0, 5, 100607065973727, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 338601524739861, 18, 1094338705581588, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_2 : FastRevData :=
  { B := 275432145695621777, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 54293, u1d := 80, u1t := 25, u1u := 11, u1w := 25, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 276, q1d := 160, q1t := 51, q1u := 23, q1w := 51, A1 := 33217, b00 := 75045893630400, b01 := 0, b02 := 69185166699264, b03 := 325699178355936, b04 := 0, c10 := 589678511929181, c11 := 37159521570748, c12 := 631677773747810, c13 := 2686597501716928, c14 := 109137731, m00 := 0, m01 := 340913029439, m02 := 2118074094823, m03 := 9890587111592, m04 := 214046, m10 := 340913029439, m11 := -58472055578075, m12 := 0, m13 := 58131142548637, m14 := 41, m20 := 2118074094823, m21 := 0, m22 := -138161533415278, m23 := 68021729660228, m24 := 290255, m30 := 9890587111592, m31 := 58131142548637, m32 := 68021729660228, m33 := -68021729660227, m34 := 1274194, m40 := 214046, m41 := 41, m42 := 290255, m43 := 1274194, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8002193722518502, p0 := ⟨0, 80, 43199410266746, 58, 273330556542075, 50, 35624487374301, 47, 0, 41, 0, 32, 0, 32, 0, 28⟩, p1 := ⟨3750042650650, 25, 6818260005391, 18, 146716049458390, 15, 6270341632193, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨45228614102642, 11, 0, 8, 0, 7, 1002254711331624, 7, 0, 5, 100607065973727, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 338601524739861, 18, 1094338705581588, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_2 : mkFastRevData { moving_w8_2 with tight := false } = data_w8_2 := by decide +kernel

private theorem htight_w8_2 : mkFastRevData { moving_w8_2 with tight := true } = tight_w8_2 := by decide +kernel

private theorem guards_w8_2_ok : reverseGuardsBool moving_w8_2 = true := by decide +kernel

private theorem rev_w8_2_lo :
    checkBoxFuel data_w8_2 237712811830077613 23 0 data_w8_2.u1d 0 data_w8_2.u1t 0 (cutLevel moving_w8_2 - 1) 0 data_w8_2.u1w = true := by
  decide +kernel

private theorem rev_w8_2_hi :
    checkBoxFuel tight_w8_2 237712811830077613 23 0 tight_w8_2.u1d 0 tight_w8_2.u1t (cutLevel moving_w8_2) tight_w8_2.u1u 0 tight_w8_2.u1w = true := by
  decide +kernel

private theorem rev_w8_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w8_2 Xstar) Xstar ≤ 237712811830077613 :=
  reverse_check_cut (W := moving_w8_2) hdata_w8_2 htight_w8_2 rev_w8_2_lo rev_w8_2_hi hch hle

theorem price_w8 : AdaptiveCover win8 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (60, 18, 8, 18) at h₀
  change leCap4 (addCap4 s₁ m₁) (162, 51, 24, 51) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 97
  · left
    refine ⟨(60, 18, 8, 18), (162, 51, 24, 51), (60, 18, 8, 18), (97, 51, 24, 51),
      292396837124019307, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w8_0_ok, fun hch hle => rev_w8_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 51, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 36
  · left
    refine ⟨(60, 18, 8, 18), (162, 51, 24, 51), (60, 18, 8, 18), (162, 36, 18, 36),
      292396837124019307, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w8_0_ok, fun hch hle => rev_w8_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 51, 24, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 110
  · right
    refine ⟨(64, 14, 7, 14), (64, 14, 7, 14), (0, 0, 0, 0), (110, 51, 24, 51),
      253387550486266959, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w8_1_ok, fun hch hle => rev_w8_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (64, 14, 7, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (64, 14, 7, 14)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 39
  · right
    refine ⟨(64, 14, 7, 14), (64, 14, 7, 14), (0, 0, 0, 0), (162, 39, 19, 39),
      253387550486266959, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w8_1_ok, fun hch hle => rev_w8_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (64, 14, 7, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (64, 14, 7, 14)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(51, 11, 5, 11), (51, 11, 5, 11), (0, 0, 0, 0), (162, 51, 24, 51),
    237712811830077613, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w8_2_ok, fun hch hle => rev_w8_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (51, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (51, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
