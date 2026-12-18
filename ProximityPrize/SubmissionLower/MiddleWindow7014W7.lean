import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w7_0 := movingWindow win7 (72, 22, 10, 22) (152, 49, 23, 49)

private def data_w7_0 : FastRevData :=
  { B := 353260229587788154, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 33534, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 90, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 19556, b00 := 70885335048000, b01 := 0, b02 := 86125682083320, b03 := 309060060809280, b04 := 0, c10 := 664532096856501, c11 := 18068391557570, c12 := 714193738454000, c13 := 2882517846243135, c14 := 925256619, m00 := 0, m01 := 170456514719, m02 := 2653830793355, m03 := 12198979047327, m04 := 2325469, m10 := 170456514719, m11 := -60208838816601, m12 := 0, m13 := 60038382301883, m14 := 51, m20 := 2653830793355, m21 := 0, m22 := -147128553491772, m23 := 72237361349210, m24 := 2425660, m30 := 12198979047327, m31 := 60038382301883, m32 := 72237361349210, m33 := -72237361349209, m34 := 10437592, m40 := 2325469, m41 := 51, m42 := 2425660, m43 := 10437592, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6608092261136851, p0 := ⟨0, 77, 46072157690115, 55, 184651932687522, 47, 281508432024847, 44, 129797922050941, 41, 66610248871349, 38, 0, 35, 0, 24⟩, p1 := ⟨1193195179835, 24, 2556847244037, 17, 59576857116278, 15, 0, 14, 101991637291768, 14, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 11, 183592094761845, 8, 236604032306431, 6, 0, 6, 0, 6, 460278511422661, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 112742288047003, 17, 704791754618307, 15, 1238575296884008, 14, 474562733305625, 14, 101378745699585, 12, 0, 11, 0, 7⟩ }

private def tight_w7_0 : FastRevData :=
  { B := 353260229587788154, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 33534, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 90, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 19556, b00 := 70885335048000, b01 := 0, b02 := 86125682083320, b03 := 309060060809280, b04 := 0, c10 := 664532096856501, c11 := 18068391557570, c12 := 714193738454000, c13 := 2882517846243135, c14 := 925256619, m00 := 0, m01 := 170456514719, m02 := 2647916799743, m03 := 11821482545208, m04 := 2236896, m10 := 170456514719, m11 := -60436021314409, m12 := 0, m13 := 60265564799691, m14 := 51, m20 := 2647916799743, m21 := 0, m22 := -146822011489538, m23 := 72087047344899, m24 := 2418894, m30 := 11821482545208, m31 := 60265564799691, m32 := 72087047344899, m33 := -72087047344898, m34 := 10225166, m40 := 2236896, m41 := 51, m42 := 2418894, m43 := 10225166, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6608092261136851, p0 := ⟨0, 77, 46072157690115, 55, 184651932687522, 47, 281508432024847, 44, 129797922050941, 41, 66610248871349, 38, 0, 35, 0, 24⟩, p1 := ⟨1193195179835, 24, 2556847244037, 17, 59576857116278, 15, 0, 14, 101991637291768, 14, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 11, 183592094761845, 8, 236604032306431, 6, 0, 6, 0, 6, 460278511422661, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 112742288047003, 17, 704791754618307, 15, 1238575296884008, 14, 474562733305625, 14, 101378745699585, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w7_0 : mkFastRevData { moving_w7_0 with tight := false } = data_w7_0 := by decide +kernel

private theorem htight_w7_0 : mkFastRevData { moving_w7_0 with tight := true } = tight_w7_0 := by decide +kernel

private theorem guards_w7_0_ok : reverseGuardsBool moving_w7_0 = true := by decide +kernel

private theorem rev_w7_0_lo :
    checkBoxFuel data_w7_0 277043811540981255 23 0 data_w7_0.u1d 0 data_w7_0.u1t 0 (cutLevel moving_w7_0 - 1) 0 data_w7_0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_hi :
    checkBoxFuel tight_w7_0 277043811540981255 23 0 tight_w7_0.u1d 0 tight_w7_0.u1t (cutLevel moving_w7_0) tight_w7_0.u1u 0 tight_w7_0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w7_0 Xstar) Xstar ≤ 277043811540981255 :=
  reverse_check_cut (W := moving_w7_0) hdata_w7_0 htight_w7_0 rev_w7_0_lo rev_w7_0_hi hch hle

private def moving_w7_1 := movingWindow win7 (50, 22, 10, 22) (152, 49, 23, 49)

private def data_w7_1 : FastRevData :=
  { B := 340035725918134777, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 33534, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 90, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 19556, b00 := 70885335048000, b01 := 0, b02 := 86125682083320, b03 := 309060060809280, b04 := 0, c10 := 662136982491961, c11 := 18068391127338, c12 := 673507638942297, c13 := 2704899631725020, c14 := 811881770, m00 := 0, m01 := 170456514719, m02 := 2643429528325, m03 := 12154773670949, m04 := 2314061, m10 := 170456514719, m11 := -52394317496031, m12 := 0, m13 := 52223860981313, m14 := 29, m20 := 2643429528325, m21 := 0, m22 := -131400698832847, m23 := 64378634652262, m24 := 1960443, m30 := 12154773670949, m31 := 52223860981313, m32 := 64378634652262, m33 := -64378634652261, m34 := 8368801, m40 := 2314061, m41 := 29, m42 := 1960443, m43 := 8368801, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6407491513429993, p0 := ⟨0, 77, 46082012543542, 55, 183927355220897, 47, 280336406251243, 44, 129243144310498, 41, 66322153488392, 38, 0, 35, 0, 24⟩, p1 := ⟨1193195362391, 24, 2556847449693, 17, 51832387112598, 15, 0, 14, 93891576081019, 14, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 11, 161001379379922, 8, 227735753459640, 6, 0, 6, 0, 6, 434606129477742, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 84949373270348, 17, 670810175692713, 15, 1156038025239327, 14, 463905014195092, 14, 107783422020140, 12, 0, 11, 0, 7⟩ }

private def tight_w7_1 : FastRevData :=
  { B := 340035725918134777, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 33534, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 24, u9t := 7, u9u := 3, u9w := 7, u9a := 90, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 19556, b00 := 70885335048000, b01 := 0, b02 := 86125682083320, b03 := 309060060809280, b04 := 0, c10 := 662136982491961, c11 := 18068391127338, c12 := 673507638942297, c13 := 2704899631725020, c14 := 811881770, m00 := 0, m01 := 170456514719, m02 := 2637584569657, m03 := 11779292605693, m04 := 2225965, m10 := 170456514719, m11 := -52631954952716, m12 := 0, m13 := 52461498437998, m14 := 29, m20 := 2637584569657, m21 := 0, m22 := -131119166657036, m23 := 64240791043691, m24 := 1955012, m30 := 11779292605693, m31 := 52461498437998, m32 := 64240791043691, m33 := -64240791043690, m34 := 8225954, m40 := 2225965, m41 := 29, m42 := 1955012, m43 := 8225954, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6407491513429993, p0 := ⟨0, 77, 46082012543542, 55, 183927355220897, 47, 280336406251243, 44, 129243144310498, 41, 66322153488392, 38, 0, 35, 0, 24⟩, p1 := ⟨1193195362391, 24, 2556847449693, 17, 51832387112598, 15, 0, 14, 93891576081019, 14, 0, 12, 0, 11, 0, 7⟩, p2 := ⟨0, 11, 161001379379922, 8, 227735753459640, 6, 0, 6, 0, 6, 434606129477742, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 84949373270348, 17, 670810175692713, 15, 1156038025239327, 14, 463905014195092, 14, 107783422020140, 12, 0, 11, 0, 7⟩ }

private theorem hdata_w7_1 : mkFastRevData { moving_w7_1 with tight := false } = data_w7_1 := by decide +kernel

private theorem htight_w7_1 : mkFastRevData { moving_w7_1 with tight := true } = tight_w7_1 := by decide +kernel

private theorem guards_w7_1_ok : reverseGuardsBool moving_w7_1 = true := by decide +kernel

private theorem rev_w7_1_lo :
    checkBoxFuel data_w7_1 273369111435802015 23 0 data_w7_1.u1d 0 data_w7_1.u1t 0 (cutLevel moving_w7_1 - 1) 0 data_w7_1.u1w = true := by
  decide +kernel

private theorem rev_w7_1_hi :
    checkBoxFuel tight_w7_1 273369111435802015 23 0 tight_w7_1.u1d 0 tight_w7_1.u1t (cutLevel moving_w7_1) tight_w7_1.u1u 0 tight_w7_1.u1w = true := by
  decide +kernel

private theorem rev_w7_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w7_1 Xstar) Xstar ≤ 273369111435802015 :=
  reverse_check_cut (W := moving_w7_1) hdata_w7_1 htight_w7_1 rev_w7_1_lo rev_w7_1_hi hch hle

theorem price_w7 : PriceCover win7 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (72, 22, 10, 22) at h₀
  change leCap4 (addCap4 s₁ m₁) (152, 49, 23, 49) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 21
  · refine ⟨(72, 22, 10, 22), (152, 49, 23, 49), (22, 22, 10, 22), (152, 49, 23, 49),
        277043811540981255, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w7_0_ok, fun hch hle => rev_w7_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (72, 22, 10, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (152, 49, 23, 49)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(50, 22, 10, 22), (152, 49, 23, 49), (72, 22, 10, 22), (152, 49, 23, 49),
        273369111435802015, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w7_1_ok, fun hch hle => rev_w7_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (50, 22, 10, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (152, 49, 23, 49)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
