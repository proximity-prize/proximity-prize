import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win4)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w4_0 := movingWindow win4 (84, 26, 12, 26) (162, 52, 24, 52)

private def data_w4_0 : FastRevData :=
  { B := 352133432004876098, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 220493, u1d := 76, u1t := 24, u1u := 10, u1w := 24, u9d := 21, u9t := 7, u9u := 3, u9w := 7, u9a := 43, q1d := 152, q1t := 48, q1u := 21, q1w := 48, A1 := 20298, b00 := 70226590008000, b01 := 0, b02 := 84623040959640, b03 := 303378868834560, b04 := 0, c10 := 646099516745529, c11 := 19057039543174, c12 := 784071683571013, c13 := 2765254857621439, c14 := 1110131625, m00 := 0, m01 := 183240753323, m02 := 2697906919135, m03 := 12095620014147, m04 := 2865042, m10 := 183240753323, m11 := -59851966049067, m12 := 0, m13 := 59668725295745, m14 := 59, m20 := 2697906919135, m21 := 0, m22 := -146226597538917, m23 := 71764345309892, m24 := 2946365, m30 := 12095620014147, m31 := 59668725295745, m32 := 71764345309892, m33 := -71764345309891, m34 := 12766019, m40 := 2865042, m41 := 59, m42 := 2946365, m43 := 12766019, m44 := 0, e0 := 0, e1 := 0, e2 := 385535015305625, e3 := 0, e4 := 0, EB := 6001097827433822, p0 := ⟨0, 76, 29620876112075, 54, 122634786432600, 44, 275448987000628, 37, 162162137998036, 37, 166004614799747, 37, 0, 35, 0, 21⟩, p1 := ⟨1465925454048, 24, 1832406960576, 16, 57466, 14, 146604781577965, 13, 0, 13, 22027351217042, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 7, 17552125740141, 6, 0, 6, 0, 6, 0, 5, 0, 3⟩, p3 := ⟨61580964270541, 24, 303826230400583, 16, 119489374517169, 14, 1148722893521709, 13, 1031962137652205, 13, 579616752629044, 12, 0, 11, 0, 7⟩ }

private def tight_w4_0 : FastRevData :=
  { B := 352133432004876098, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 220493, u1d := 76, u1t := 24, u1u := 10, u1w := 24, u9d := 21, u9t := 7, u9u := 3, u9w := 7, u9a := 43, q1d := 152, q1t := 48, q1u := 21, q1w := 48, A1 := 20298, b00 := 70226590008000, b01 := 0, b02 := 84623040959640, b03 := 303378868834560, b04 := 0, c10 := 646099516745529, c11 := 19057039543174, c12 := 784071683571013, c13 := 2765254857621439, c14 := 1110131625, m00 := 0, m01 := 183240753323, m02 := 2692211961195, m03 := 11758961237405, m04 := 2758558, m10 := 183240753323, m11 := -60052383908923, m12 := 0, m13 := 59869143155601, m14 := 59, m20 := 2692211961195, m21 := 0, m22 := -145948420747204, m23 := 71628104393006, m24 := 2938164, m30 := 11758961237405, m31 := 59869143155601, m32 := 71628104393006, m33 := -71628104393005, m34 := 12512821, m40 := 2758558, m41 := 59, m42 := 2938164, m43 := 12512821, m44 := 0, e0 := 0, e1 := 0, e2 := 385535015305625, e3 := 0, e4 := 0, EB := 6001097827433822, p0 := ⟨0, 76, 29620876112075, 54, 122634786432600, 44, 275448987000628, 37, 162162137998036, 37, 166004614799747, 37, 0, 35, 0, 21⟩, p1 := ⟨1465925454048, 24, 1832406960576, 16, 57466, 14, 146604781577965, 13, 0, 13, 22027351217042, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 7, 17552125740141, 6, 0, 6, 0, 6, 0, 5, 0, 3⟩, p3 := ⟨61580964270541, 24, 303826230400583, 16, 119489374517169, 14, 1148722893521709, 13, 1031962137652205, 13, 579616752629044, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w4_0 : mkFastRevData { moving_w4_0 with tight := false } = data_w4_0 := by decide +kernel

private theorem htight_w4_0 : mkFastRevData { moving_w4_0 with tight := true } = tight_w4_0 := by decide +kernel

private theorem guards_w4_0_ok : reverseGuardsBool moving_w4_0 = true := by decide +kernel

private theorem rev_w4_0_lo :
    checkBoxFuel data_w4_0 278597667824069367 23 0 data_w4_0.u1d 0 data_w4_0.u1t 0 (cutLevel moving_w4_0 - 1) 0 data_w4_0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_hi :
    checkBoxFuel tight_w4_0 278597667824069367 23 0 tight_w4_0.u1d 0 tight_w4_0.u1t (cutLevel moving_w4_0) tight_w4_0.u1u 0 tight_w4_0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w4_0 Xstar) Xstar ≤ 278597667824069367 :=
  reverse_check_cut (W := moving_w4_0) hdata_w4_0 htight_w4_0 rev_w4_0_lo rev_w4_0_hi hch hle

private def moving_w4_1 := movingWindow win4 (58, 26, 12, 26) (162, 52, 24, 52)

private def data_w4_1 : FastRevData :=
  { B := 335833720267146593, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 220493, u1d := 76, u1t := 24, u1u := 10, u1w := 24, u9d := 21, u9t := 7, u9u := 3, u9w := 7, u9a := 43, q1d := 152, q1t := 48, q1u := 21, q1w := 48, A1 := 20298, b00 := 70226590008000, b01 := 0, b02 := 84623040959640, b03 := 303378868834560, b04 := 0, c10 := 643616494032927, c11 := 19057039015426, c12 := 725880652083332, c13 := 2562071058775379, c14 := 962405142, m00 := 0, m01 := 183240753323, m02 := 2686251090821, m03 := 12048996700891, m04 := 2848721, m10 := 183240753323, m11 := -50456722457229, m12 := 0, m13 := 50273481703907, m14 := 33, m20 := 2686251090821, m21 := 0, m22 := -127331207900413, m23 := 62322478404797, m24 := 2310019, m30 := 12048996700891, m31 := 50273481703907, m32 := 62322478404797, m33 := -62322478404796, m34 := 10018494, m40 := 2848721, m41 := 33, m42 := 2310019, m43 := 10018494, m44 := 0, e0 := 0, e1 := 0, e2 := 345230032557868, e3 := 0, e4 := 0, EB := 5780145263477303, p0 := ⟨0, 76, 29734898965758, 54, 122131599370734, 44, 274223568368820, 37, 161385639006895, 37, 165233734544088, 37, 0, 35, 0, 21⟩, p1 := ⟨1465925706352, 24, 1832407212932, 16, 32142, 14, 127744633849360, 13, 0, 13, 21777534378594, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 7, 17869527553059, 6, 0, 6, 0, 6, 0, 5, 0, 3⟩, p3 := ⟨27853851298925, 24, 275732988031433, 16, 100556429055626, 14, 1095851718621931, 13, 961359921586720, 13, 557080238559311, 12, 0, 11, 0, 7⟩ }

private def tight_w4_1 : FastRevData :=
  { B := 335833720267146593, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 220493, u1d := 76, u1t := 24, u1u := 10, u1w := 24, u9d := 21, u9t := 7, u9u := 3, u9w := 7, u9a := 43, q1d := 152, q1t := 48, q1u := 21, q1w := 48, A1 := 20298, b00 := 70226590008000, b01 := 0, b02 := 84623040959640, b03 := 303378868834560, b04 := 0, c10 := 643616494032927, c11 := 19057039015426, c12 := 725880652083332, c13 := 2562071058775379, c14 := 962405142, m00 := 0, m01 := 183240753323, m02 := 2680622610989, m03 := 11714386813536, m04 := 2742890, m10 := 183240753323, m11 := -50667938748259, m12 := 0, m13 := 50484697994937, m14 := 33, m20 := 2680622610989, m21 := 0, m22 := -127078792227932, m23 := 62199084808473, m24 := 2303628, m30 := 11714386813536, m31 := 50484697994937, m32 := 62199084808473, m33 := -62199084808472, m34 := 9854322, m40 := 2742890, m41 := 33, m42 := 2303628, m43 := 9854322, m44 := 0, e0 := 0, e1 := 0, e2 := 345230032557868, e3 := 0, e4 := 0, EB := 5780145263477303, p0 := ⟨0, 76, 29734898965758, 54, 122131599370734, 44, 274223568368820, 37, 161385639006895, 37, 165233734544088, 37, 0, 35, 0, 21⟩, p1 := ⟨1465925706352, 24, 1832407212932, 16, 32142, 14, 127744633849360, 13, 0, 13, 21777534378594, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 10, 0, 8, 0, 7, 17869527553059, 6, 0, 6, 0, 6, 0, 5, 0, 3⟩, p3 := ⟨27853851298925, 24, 275732988031433, 16, 100556429055626, 14, 1095851718621931, 13, 961359921586720, 13, 557080238559311, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w4_1 : mkFastRevData { moving_w4_1 with tight := false } = data_w4_1 := by decide +kernel

private theorem htight_w4_1 : mkFastRevData { moving_w4_1 with tight := true } = tight_w4_1 := by decide +kernel

private theorem guards_w4_1_ok : reverseGuardsBool moving_w4_1 = true := by decide +kernel

private theorem rev_w4_1_lo :
    checkBoxFuel data_w4_1 272651436080079631 23 0 data_w4_1.u1d 0 data_w4_1.u1t 0 (cutLevel moving_w4_1 - 1) 0 data_w4_1.u1w = true := by
  decide +kernel

private theorem rev_w4_1_hi :
    checkBoxFuel tight_w4_1 272651436080079631 23 0 tight_w4_1.u1d 0 tight_w4_1.u1t (cutLevel moving_w4_1) tight_w4_1.u1u 0 tight_w4_1.u1w = true := by
  decide +kernel

private theorem rev_w4_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w4_1 Xstar) Xstar ≤ 272651436080079631 :=
  reverse_check_cut (W := moving_w4_1) hdata_w4_1 htight_w4_1 rev_w4_1_lo rev_w4_1_hi hch hle

theorem price_w4 : PriceCover win4 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (84, 26, 12, 26) at h₀
  change leCap4 (addCap4 s₁ m₁) (162, 52, 24, 52) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 25
  · refine ⟨(84, 26, 12, 26), (162, 52, 24, 52), (26, 26, 12, 26), (162, 52, 24, 52),
        278597667824069367, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w4_0_ok, fun hch hle => rev_w4_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (84, 26, 12, 26)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 52, 24, 52)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(58, 26, 12, 26), (162, 52, 24, 52), (84, 26, 12, 26), (162, 52, 24, 52),
        272651436080079631, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w4_1_ok, fun hch hle => rev_w4_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (58, 26, 12, 26)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 52, 24, 52)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
