import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w5_0 := movingWindow win5 (84, 25, 12, 26) (166, 53, 24, 53)

private def data_w5_0 : FastRevData :=
  { B := 344484706598193796, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 280865, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 55, q1d := 151, q1t := 48, q1u := 23, q1w := 48, A1 := 43883, b00 := 70406907648000, b01 := 0, b02 := 84840323715840, b03 := 304157841039360, b04 := 0, c10 := 639626848183036, c11 := 35679486774444, c12 := 391154542294915, c13 := 2871033767134980, c14 := 1068612192, m00 := 0, m01 := 346239795525, m02 := 1947774631916, m03 := 12043499197418, m04 := 2747306, m10 := 346239795525, m11 := -59173160782715, m12 := 0, m13 := 58826920987191, m14 := 382559, m20 := 1947774631916, m21 := 0, m22 := -143688615001131, m23 := 70870420184608, m24 := 2245723, m30 := 12043499197418, m31 := 58826920987191, m32 := 70870420184608, m33 := -70870420184607, m34 := 12161556, m40 := 2747306, m41 := 382559, m42 := 2245723, m43 := 12161556, m44 := 0, e0 := 0, e1 := 0, e2 := 63150732046731, e3 := 0, e4 := 0, EB := 5728954961818341, p0 := ⟨0, 75, 0, 53, 124206293087376, 43, 102825519041900, 40, 162695001440834, 36, 365941016398167, 34, 0, 34, 0, 23⟩, p1 := ⟨71700725300528, 24, 0, 16, 14563131597938, 13, 0, 12, 102456895224376, 11, 0, 11, 0, 11, 0, 7⟩, p2 := ⟨16643305031047, 11, 0, 8, 0, 6, 0, 6, 101820873462374, 5, 408242272649132, 5, 183772579908705, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 618397696656766, 13, 538594171899875, 12, 401305514661657, 11, 1335551725583247, 11, 0, 11, 0, 7⟩ }

private def tight_w5_0 : FastRevData :=
  { B := 344484706598193796, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 280865, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 55, q1d := 151, q1t := 48, q1u := 23, q1w := 48, A1 := 43883, b00 := 70406907648000, b01 := 0, b02 := 84840323715840, b03 := 304157841039360, b04 := 0, c10 := 639626848183036, c11 := 35679486774444, c12 := 391154542294915, c13 := 2871033767134980, c14 := 1068612192, m00 := 0, m01 := 346239795525, m02 := 1944270042686, m03 := 11706097255645, m04 := 2644669, m10 := 346239795525, m11 := -59373445670844, m12 := 0, m13 := 59027205875320, m14 := 384439, m20 := 1944270042686, m21 := 0, m22 := -143410876304613, m23 := 70733303130965, m24 := 2239470, m30 := 11706097255645, m31 := 59027205875320, m32 := 70733303130965, m33 := -70733303130964, m34 := 11914671, m40 := 2644669, m41 := 384439, m42 := 2239470, m43 := 11914671, m44 := 0, e0 := 0, e1 := 0, e2 := 63150732046731, e3 := 0, e4 := 0, EB := 5728954961818341, p0 := ⟨0, 75, 0, 53, 124206293087376, 43, 102825519041900, 40, 162695001440834, 36, 365941016398167, 34, 0, 34, 0, 23⟩, p1 := ⟨71700725300528, 24, 0, 16, 14563131597938, 13, 0, 12, 102456895224376, 11, 0, 11, 0, 11, 0, 7⟩, p2 := ⟨16643305031047, 11, 0, 8, 0, 6, 0, 6, 101820873462374, 5, 408242272649132, 5, 183772579908705, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 618397696656766, 13, 538594171899875, 12, 401305514661657, 11, 1335551725583247, 11, 0, 11, 0, 7⟩ }

private theorem hdata_w5_0 : mkFastRevData { moving_w5_0 with tight := false } = data_w5_0 := by decide +kernel

private theorem htight_w5_0 : mkFastRevData { moving_w5_0 with tight := true } = tight_w5_0 := by decide +kernel

private theorem guards_w5_0_ok : reverseGuardsBool moving_w5_0 = true := by decide +kernel

private theorem rev_w5_0_lo :
    checkBoxFuel data_w5_0 278666718084779820 23 0 data_w5_0.u1d 0 data_w5_0.u1t 0 (cutLevel moving_w5_0 - 1) 0 data_w5_0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_hi :
    checkBoxFuel tight_w5_0 278666718084779820 23 0 tight_w5_0.u1d 0 tight_w5_0.u1t (cutLevel moving_w5_0) tight_w5_0.u1u 0 tight_w5_0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_0 Xstar) Xstar ≤ 278666718084779820 :=
  reverse_check_cut (W := moving_w5_0) hdata_w5_0 htight_w5_0 rev_w5_0_lo rev_w5_0_hi hch hle

private def moving_w5_1 := movingWindow win5 (58, 25, 12, 26) (166, 53, 24, 53)

private def data_w5_1 : FastRevData :=
  { B := 329209264730025287, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 280865, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 55, q1d := 151, q1t := 48, q1u := 23, q1w := 48, A1 := 43883, b00 := 70406907648000, b01 := 0, b02 := 84840323715840, b03 := 304157841039360, b04 := 0, c10 := 637132460481232, c11 := 35677714626893, c12 := 372324439195401, c13 := 2660163480159143, c14 := 927075265, m00 := 0, m01 := 346239795525, m02 := 1940588178514, m03 := 11994990636950, m04 := 2731619, m10 := 346239795525, m11 := -50275703389693, m12 := 0, m13 := 49929463594169, m14 := 342176, m20 := 1940588178514, m21 := 0, m22 := -125789496640750, m23 := 61924454231119, m24 := 1828588, m30 := 11994990636950, m31 := 49929463594169, m32 := 61924454231119, m33 := -61924454231118, m34 := 9502478, m40 := 2731619, m41 := 342176, m42 := 1828588, m43 := 9502478, m44 := 0, e0 := 0, e1 := 0, e2 := 60367452690904, e3 := 0, e4 := 0, EB := 5552935457320337, p0 := ⟨0, 75, 0, 53, 123930593694164, 43, 102375756557505, 40, 161945937173722, 36, 364189225842407, 34, 0, 34, 0, 23⟩, p1 := ⟨62844225050859, 24, 0, 16, 14524987652916, 13, 0, 12, 93328822750698, 11, 0, 11, 0, 11, 0, 7⟩, p2 := ⟨8356392274488, 11, 0, 8, 0, 6, 0, 6, 101290426349407, 5, 379982083339597, 5, 149545369658435, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 550159156438332, 13, 500938627930573, 12, 389577940028895, 11, 1256521145512002, 11, 0, 11, 0, 7⟩ }

private def tight_w5_1 : FastRevData :=
  { B := 329209264730025287, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 280865, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 55, q1d := 151, q1t := 48, q1u := 23, q1w := 48, A1 := 43883, b00 := 70406907648000, b01 := 0, b02 := 84840323715840, b03 := 304157841039360, b04 := 0, c10 := 637132460481232, c11 := 35677714626893, c12 := 372324439195401, c13 := 2660163480159143, c14 := 927075265, m00 := 0, m01 := 346239795525, m02 := 1937110862351, m03 := 11659562583470, m04 := 2629584, m10 := 346239795525, m11 := -50486382725842, m12 := 0, m13 := 50140142930318, m14 := 344154, m20 := 1937110862351, m21 := 0, m22 := -125536521889924, m23 := 61799705513787, m24 := 1823506, m30 := 11659562583470, m31 := 50140142930318, m32 := 61799705513787, m33 := -61799705513786, m34 := 9340401, m40 := 2629584, m41 := 344154, m42 := 1823506, m43 := 9340401, m44 := 0, e0 := 0, e1 := 0, e2 := 60367452690904, e3 := 0, e4 := 0, EB := 5552935457320337, p0 := ⟨0, 75, 0, 53, 123930593694164, 43, 102375756557505, 40, 161945937173722, 36, 364189225842407, 34, 0, 34, 0, 23⟩, p1 := ⟨62844225050859, 24, 0, 16, 14524987652916, 13, 0, 12, 93328822750698, 11, 0, 11, 0, 11, 0, 7⟩, p2 := ⟨8356392274488, 11, 0, 8, 0, 6, 0, 6, 101290426349407, 5, 379982083339597, 5, 149545369658435, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 550159156438332, 13, 500938627930573, 12, 389577940028895, 11, 1256521145512002, 11, 0, 11, 0, 7⟩ }

private theorem hdata_w5_1 : mkFastRevData { moving_w5_1 with tight := false } = data_w5_1 := by decide +kernel

private theorem htight_w5_1 : mkFastRevData { moving_w5_1 with tight := true } = tight_w5_1 := by decide +kernel

private theorem guards_w5_1_ok : reverseGuardsBool moving_w5_1 = true := by decide +kernel

private theorem rev_w5_1_lo :
    checkBoxFuel data_w5_1 272652202054167055 23 0 data_w5_1.u1d 0 data_w5_1.u1t 0 (cutLevel moving_w5_1 - 1) 0 data_w5_1.u1w = true := by
  decide +kernel

private theorem rev_w5_1_hi :
    checkBoxFuel tight_w5_1 272652202054167055 23 0 tight_w5_1.u1d 0 tight_w5_1.u1t (cutLevel moving_w5_1) tight_w5_1.u1u 0 tight_w5_1.u1w = true := by
  decide +kernel

private theorem rev_w5_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w5_1 Xstar) Xstar ≤ 272652202054167055 :=
  reverse_check_cut (W := moving_w5_1) hdata_w5_1 htight_w5_1 rev_w5_1_lo rev_w5_1_hi hch hle

theorem price_w5 : PriceCover win5 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (84, 25, 12, 26) at h₀
  change leCap4 (addCap4 s₁ m₁) (166, 53, 24, 53) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 25
  · refine ⟨(84, 25, 12, 26), (166, 53, 24, 53), (25, 25, 12, 26), (166, 53, 24, 53),
        278666718084779820, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_0_ok, fun hch hle => rev_w5_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (84, 25, 12, 26)
      simp only [leCap4]; omega
    · change leCap4 m₁ (166, 53, 24, 53)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(58, 25, 12, 26), (166, 53, 24, 53), (84, 25, 12, 26), (166, 53, 24, 53),
        272652202054167055, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_1_ok, fun hch hle => rev_w5_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (58, 25, 12, 26)
      simp only [leCap4]; omega
    · change leCap4 m₁ (166, 53, 24, 53)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
