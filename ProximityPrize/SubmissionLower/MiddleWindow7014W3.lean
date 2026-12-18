import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win3)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w3_0 := movingWindow win3 (90, 28, 12, 28) (178, 57, 26, 57)

private def data_w3_0 : FastRevData :=
  { B := 351276663068395563, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 188683, u1d := 75, u1t := 24, u1u := 10, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 40, q1d := 151, q1t := 48, q1u := 21, q1w := 48, A1 := 12992, b00 := 70110037088000, b01 := 0, b02 := 84482594691040, b03 := 302875360220160, b04 := 0, c10 := 617177083950849, c11 := 18873798410765, c12 := 818413522601792, c13 := 2587679022731255, c14 := 1182612313, m00 := 0, m01 := 183240753323, m02 := 3163884588302, m03 := 11289587228946, m04 := 3060688, m10 := 183240753323, m11 := -56735622529213, m12 := 0, m13 := 56552381775891, m14 := 63, m20 := 3163884588302, m21 := 0, m22 := -138847822597972, m23 := 67841969004836, m24 := 4365155, m30 := 11289587228946, m31 := 56552381775891, m32 := 67841969004836, m33 := -67841969004835, m34 := 13099527, m40 := 3060688, m41 := 63, m42 := 4365155, m43 := 13099527, m44 := 0, e0 := 0, e1 := 0, e2 := 274514398880953, e3 := 0, e4 := 0, EB := 5324030981635893, p0 := ⟨0, 75, 43196504635275, 52, 160340561816399, 45, 93274440184592, 42, 239819445459356, 38, 184074376578183, 37, 0, 35, 0, 22⟩, p1 := ⟨732963404207, 24, 53583327811685, 16, 77636102718262, 14, 0, 13, 0, 12, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 6, 237512135683538, 6, 0, 5, 0, 5, 165599660141032, 5, 0, 2⟩, p3 := ⟨0, 24, 195264122787449, 16, 727125673863550, 14, 277830749194442, 13, 1304800694456926, 12, 517981302449186, 12, 0, 11, 0, 7⟩ }

private def tight_w3_0 : FastRevData :=
  { B := 351276663068395563, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 188683, u1d := 75, u1t := 24, u1u := 10, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 40, q1d := 151, q1t := 48, q1u := 21, q1w := 48, A1 := 12992, b00 := 70110037088000, b01 := 0, b02 := 84482594691040, b03 := 302875360220160, b04 := 0, c10 := 617177083950849, c11 := 18873798410765, c12 := 818413522601792, c13 := 2587679022731255, c14 := 1182612313, m00 := 0, m01 := 183240753323, m02 := 3158112498022, m03 := 10994378369798, m04 := 2947814, m10 := 183240753323, m11 := -56910002298504, m12 := 0, m13 := 56726761545182, m14 := 63, m20 := 3158112498022, m21 := 0, m22 := -138600392327977, m23 := 67721139914979, m24 := 4352983, m30 := 10994378369798, m31 := 56726761545182, m32 := 67721139914979, m33 := -67721139914978, m34 := 12833568, m40 := 2947814, m41 := 63, m42 := 4352983, m43 := 12833568, m44 := 0, e0 := 0, e1 := 0, e2 := 274514398880953, e3 := 0, e4 := 0, EB := 5324030981635893, p0 := ⟨0, 75, 43196504635275, 52, 160340561816399, 45, 93274440184592, 42, 239819445459356, 38, 184074376578183, 37, 0, 35, 0, 22⟩, p1 := ⟨732963404207, 24, 53583327811685, 16, 77636102718262, 14, 0, 13, 0, 12, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 6, 237512135683538, 6, 0, 5, 0, 5, 165599660141032, 5, 0, 2⟩, p3 := ⟨0, 24, 195264122787449, 16, 727125673863550, 14, 277830749194442, 13, 1304800694456926, 12, 517981302449186, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w3_0 : mkFastRevData { moving_w3_0 with tight := false } = data_w3_0 := by decide +kernel

private theorem htight_w3_0 : mkFastRevData { moving_w3_0 with tight := true } = tight_w3_0 := by decide +kernel

private theorem guards_w3_0_ok : reverseGuardsBool moving_w3_0 = true := by decide +kernel

private theorem rev_w3_0_lo :
    checkBoxFuel data_w3_0 279499480304485647 23 0 data_w3_0.u1d 0 data_w3_0.u1t 0 (cutLevel moving_w3_0 - 1) 0 data_w3_0.u1w = true := by
  decide +kernel

private theorem rev_w3_0_hi :
    checkBoxFuel tight_w3_0 279499480304485647 23 0 tight_w3_0.u1d 0 tight_w3_0.u1t (cutLevel moving_w3_0) tight_w3_0.u1u 0 tight_w3_0.u1w = true := by
  decide +kernel

private theorem rev_w3_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_0 Xstar) Xstar ≤ 279499480304485647 :=
  reverse_check_cut (W := moving_w3_0) hdata_w3_0 htight_w3_0 rev_w3_0_lo rev_w3_0_hi hch hle

private def moving_w3_1 := movingWindow win3 (62, 28, 12, 28) (178, 57, 26, 57)

private def data_w3_1 : FastRevData :=
  { B := 334857002208443320, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 188683, u1d := 75, u1t := 24, u1u := 10, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 40, q1d := 151, q1t := 48, q1u := 21, q1w := 48, A1 := 12992, b00 := 70110037088000, b01 := 0, b02 := 84482594691040, b03 := 302875360220160, b04 := 0, c10 := 614803831472181, c11 := 18873798046989, c12 := 761149860966260, c13 := 2388497419685170, c14 := 1019417413, m00 := 0, m01 := 183240753323, m02 := 3151221785595, m03 := 11245689512896, m04 := 3041964, m10 := 183240753323, m11 := -47511821302327, m12 := 0, m13 := 47328580549005, m14 := 35, m20 := 3151221785595, m21 := 0, m22 := -120299761909392, m23 := 58574270061900, m24 := 3495110, m30 := 11245689512896, m31 := 47328580549005, m32 := 58574270061900, m33 := -58574270061899, m34 := 10139206, m40 := 3041964, m41 := 35, m42 := 3495110, m43 := 10139206, m44 := 0, e0 := 0, e1 := 0, e2 := 259742178066314, e3 := 0, e4 := 0, EB := 5167248137250025, p0 := ⟨0, 75, 43270683258686, 52, 159662677306961, 45, 92848585514995, 42, 238688097918455, 38, 183167253806000, 37, 0, 35, 0, 22⟩, p1 := ⟨732963230467, 24, 44494579101169, 16, 68336546196133, 14, 0, 13, 0, 12, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 6, 219111639883537, 6, 0, 5, 0, 5, 138642842011571, 5, 0, 2⟩, p3 := ⟨0, 24, 161768629873527, 16, 669579887499064, 14, 266732896759719, 13, 1206786446387002, 12, 486676405952641, 12, 0, 11, 0, 7⟩ }

private def tight_w3_1 : FastRevData :=
  { B := 334857002208443320, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 188683, u1d := 75, u1t := 24, u1u := 10, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 40, q1d := 151, q1t := 48, q1u := 21, q1w := 48, A1 := 12992, b00 := 70110037088000, b01 := 0, b02 := 84482594691040, b03 := 302875360220160, b04 := 0, c10 := 614803831472181, c11 := 18873798046989, c12 := 761149860966260, c13 := 2388497419685170, c14 := 1019417413, m00 := 0, m01 := 183240753323, m02 := 3145516812644, m03 := 10952392751871, m04 := 2929827, m10 := 183240753323, m11 := -47696343245753, m12 := 0, m13 := 47513102492431, m14 := 35, m20 := 3145516812644, m21 := 0, m22 := -120076507301244, m23 := 58465495244301, m24 := 3485418, m30 := 10952392751871, m31 := 47513102492431, m32 := 58465495244301, m33 := -58465495244300, m34 := 9969324, m40 := 2929827, m41 := 35, m42 := 3485418, m43 := 9969324, m44 := 0, e0 := 0, e1 := 0, e2 := 259742178066314, e3 := 0, e4 := 0, EB := 5167248137250025, p0 := ⟨0, 75, 43270683258686, 52, 159662677306961, 45, 92848585514995, 42, 238688097918455, 38, 183167253806000, 37, 0, 35, 0, 22⟩, p1 := ⟨732963230467, 24, 44494579101169, 16, 68336546196133, 14, 0, 13, 0, 12, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 6, 219111639883537, 6, 0, 5, 0, 5, 138642842011571, 5, 0, 2⟩, p3 := ⟨0, 24, 161768629873527, 16, 669579887499064, 14, 266732896759719, 13, 1206786446387002, 12, 486676405952641, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w3_1 : mkFastRevData { moving_w3_1 with tight := false } = data_w3_1 := by decide +kernel

private theorem htight_w3_1 : mkFastRevData { moving_w3_1 with tight := true } = tight_w3_1 := by decide +kernel

private theorem guards_w3_1_ok : reverseGuardsBool moving_w3_1 = true := by decide +kernel

private theorem rev_w3_1_lo :
    checkBoxFuel data_w3_1 272230464863486947 23 0 data_w3_1.u1d 0 data_w3_1.u1t 0 (cutLevel moving_w3_1 - 1) 0 data_w3_1.u1w = true := by
  decide +kernel

private theorem rev_w3_1_hi :
    checkBoxFuel tight_w3_1 272230464863486947 23 0 tight_w3_1.u1d 0 tight_w3_1.u1t (cutLevel moving_w3_1) tight_w3_1.u1u 0 tight_w3_1.u1w = true := by
  decide +kernel

private theorem rev_w3_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w3_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w3_1 Xstar) Xstar ≤ 272230464863486947 :=
  reverse_check_cut (W := moving_w3_1) hdata_w3_1 htight_w3_1 rev_w3_1_lo rev_w3_1_hi hch hle

theorem price_w3 : PriceCover win3 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (90, 28, 12, 28) at h₀
  change leCap4 (addCap4 s₁ m₁) (178, 57, 26, 57) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 27
  · refine ⟨(90, 28, 12, 28), (178, 57, 26, 57), (28, 28, 12, 28), (178, 57, 26, 57),
        279499480304485647, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_0_ok, fun hch hle => rev_w3_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (90, 28, 12, 28)
      simp only [leCap4]; omega
    · change leCap4 m₁ (178, 57, 26, 57)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(62, 28, 12, 28), (178, 57, 26, 57), (90, 28, 12, 28), (178, 57, 26, 57),
        272230464863486947, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w3_1_ok, fun hch hle => rev_w3_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (62, 28, 12, 28)
      simp only [leCap4]; omega
    · change leCap4 m₁ (178, 57, 26, 57)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
