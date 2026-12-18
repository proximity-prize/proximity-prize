import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win4)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w4_0 := movingWindow win4 (77, 24, 12, 24) (171, 55, 26, 55)

private def data_w4_0 : FastRevData :=
  { B := 376205716043091115, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 690877663230958, c11 := 21701247698325, c12 := 590031173868171, c13 := 3005393321105675, c14 := 1183459447, m00 := 0, m01 := 206678524097, m02 := 1671425458510, m03 := 13139382552664, m04 := 3021866, m10 := 206678524097, m11 := -60933907918148, m12 := 0, m13 := 60727229394052, m14 := 54, m20 := 1671425458510, m21 := 0, m22 := -149404649351939, m23 := 73866611946715, m24 := 1415779, m30 := 13139382552664, m31 := 60727229394052, m32 := 73866611946715, m33 := -73866611946714, m34 := 14019232, m40 := 3021866, m41 := 54, m42 := 1415779, m43 := 14019232, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8123373905399440, p0 := ⟨0, 77, 300231253595916, 54, 153735714410585, 54, 114556510501229, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨55401865003535, 24, 9572018600409, 17, 0, 17, 0, 16, 0, 14, 87011047130946, 8, 0, 8, 0, 7⟩, p2 := ⟨77959024088134, 11, 0, 7, 1039393454704608, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 1128791998321409, 17, 212663914776228, 17, 772100832387898, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private def tight_w4_0 : FastRevData :=
  { B := 376205716043091115, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 690877663230958, c11 := 21701247698325, c12 := 590031173868171, c13 := 3005393321105675, c14 := 1183459447, m00 := 0, m01 := 206678524097, m02 := 1667482794442, m03 := 12801994146115, m04 := 2910356, m10 := 206678524097, m11 := -61135931525022, m12 := 0, m13 := 60929253000926, m14 := 54, m20 := 1667482794442, m21 := 0, m22 := -149129977088521, m23 := 73731247147040, m24 := 1411836, m30 := 12801994146115, m31 := 60929253000926, m32 := 73731247147040, m33 := -73731247147039, m34 := 13754427, m40 := 2910356, m41 := 54, m42 := 1411836, m43 := 13754427, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8123373905399440, p0 := ⟨0, 77, 300231253595916, 54, 153735714410585, 54, 114556510501229, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨55401865003535, 24, 9572018600409, 17, 0, 17, 0, 16, 0, 14, 87011047130946, 8, 0, 8, 0, 7⟩, p2 := ⟨77959024088134, 11, 0, 7, 1039393454704608, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 1128791998321409, 17, 212663914776228, 17, 772100832387898, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private theorem hdata_w4_0 : mkFastRevData { moving_w4_0 with tight := false } = data_w4_0 := by decide +kernel

private theorem htight_w4_0 : mkFastRevData { moving_w4_0 with tight := true } = tight_w4_0 := by decide +kernel

private theorem guards_w4_0_ok : reverseGuardsBool moving_w4_0 = true := by decide +kernel

private theorem rev_w4_0_lo :
    checkBoxFuel data_w4_0 302821673613993422 23 0 data_w4_0.u1d 0 data_w4_0.u1t 0 (cutLevel moving_w4_0 - 1) 0 data_w4_0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_hi :
    checkBoxFuel tight_w4_0 302821673613993422 23 0 tight_w4_0.u1d 0 tight_w4_0.u1t (cutLevel moving_w4_0) tight_w4_0.u1u 0 tight_w4_0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w4_0 Xstar) Xstar ≤ 302821673613993422 :=
  reverse_check_cut (W := moving_w4_0) hdata_w4_0 htight_w4_0 rev_w4_0_lo rev_w4_0_hi hch hle

private def moving_w4_1 := movingWindow (reuseWindow win4) (88, 22, 11, 22) (88, 22, 11, 22)

private def data_w4_1 : FastRevData :=
  { B := 327257425763440791, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 648010112648766, c11 := 34229802172575, c12 := 576913819620976, c13 := 3002675460779338, c14 := 193717419, m00 := 0, m01 := 325998084401, m02 := 1417534317490, m03 := 12261808454794, m04 := 441960, m10 := 325998084401, m11 := -66021655094268, m12 := 0, m13 := 65695657009868, m14 := 67, m20 := 1417534317490, m21 := 0, m22 := -157332465246810, m23 := 77957465464661, m24 := 242105, m30 := 12261808454794, m31 := 65695657009868, m32 := 77957465464661, m33 := -77957465464660, m34 := 2455633, m40 := 441960, m41 := 67, m42 := 242105, m43 := 2455633, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7716034666652150, p0 := ⟨0, 77, 279047958891754, 54, 147988124806477, 54, 109473975188842, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨61148398296684, 24, 13422452713153, 17, 0, 17, 0, 16, 0, 14, 94454139422695, 8, 0, 8, 0, 7⟩, p2 := ⟨83460531577988, 11, 0, 7, 1056896120991129, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 1139476852289910, 17, 202586100960367, 17, 779011960355374, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private def tight_w4_1 : FastRevData :=
  { B := 327257425763440791, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 648010112648766, c11 := 34229802172575, c12 := 576913819620976, c13 := 3002675460779338, c14 := 193717419, m00 := 0, m01 := 325998084401, m02 := 1413576315885, m03 := 11924372624646, m04 := 425398, m10 := 325998084401, m11 := -66217922200526, m12 := 0, m13 := 65891924116126, m14 := 67, m20 := 1413576315885, m21 := 0, m22 := -157046169797426, m23 := 77816296740771, m24 := 241429, m30 := 11924372624646, m31 := 65891924116126, m32 := 77816296740771, m33 := -77816296740770, m34 := 2402790, m40 := 425398, m41 := 67, m42 := 241429, m43 := 2402790, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7716034666652150, p0 := ⟨0, 77, 279047958891754, 54, 147988124806477, 54, 109473975188842, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨61148398296684, 24, 13422452713153, 17, 0, 17, 0, 16, 0, 14, 94454139422695, 8, 0, 8, 0, 7⟩, p2 := ⟨83460531577988, 11, 0, 7, 1056896120991129, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 1139476852289910, 17, 202586100960367, 17, 779011960355374, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private theorem hdata_w4_1 : mkFastRevData { moving_w4_1 with tight := false } = data_w4_1 := by decide +kernel

private theorem htight_w4_1 : mkFastRevData { moving_w4_1 with tight := true } = tight_w4_1 := by decide +kernel

private theorem guards_w4_1_ok : reverseGuardsBool moving_w4_1 = true := by decide +kernel

private theorem rev_w4_1_lo :
    checkBoxFuel data_w4_1 257978236329079083 23 0 data_w4_1.u1d 0 data_w4_1.u1t 0 (cutLevel moving_w4_1 - 1) 0 data_w4_1.u1w = true := by
  decide +kernel

private theorem rev_w4_1_hi :
    checkBoxFuel tight_w4_1 257978236329079083 23 0 tight_w4_1.u1d 0 tight_w4_1.u1t (cutLevel moving_w4_1) tight_w4_1.u1u 0 tight_w4_1.u1w = true := by
  decide +kernel

private theorem rev_w4_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w4_1 Xstar) Xstar ≤ 257978236329079083 :=
  reverse_check_cut (W := moving_w4_1) hdata_w4_1 htight_w4_1 rev_w4_1_lo rev_w4_1_hi hch hle

private def moving_w4_2 := movingWindow (reuseWindow win4) (66, 17, 8, 17) (66, 17, 8, 17)

private def data_w4_2 : FastRevData :=
  { B := 286671394179799360, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 580574557620042, c11 := 34229801332605, c12 := 589890915994117, c13 := 2600562368082699, c14 := 138887030, m00 := 0, m01 := 325998084401, m02 := 1918644132928, m03 := 10660705118716, m04 := 322400, m10 := 325998084401, m11 := -56988253136940, m12 := 0, m13 := 56662255052540, m14 := 50, m20 := 1918644132928, m21 := 0, m22 := -136564564475437, m23 := 67322960171255, m24 := 305396, m30 := 10660705118716, m31 := 56662255052540, m32 := 67322960171255, m33 := -67322960171254, m34 := 1684009, m40 := 322400, m41 := 50, m42 := 305396, m43 := 1684009, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7058375895877914, p0 := ⟨0, 77, 247260406562319, 54, 133985617292241, 54, 103461933683171, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨52234357252939, 24, 13360483654949, 17, 0, 17, 0, 16, 0, 14, 85332778654283, 8, 0, 8, 0, 7⟩, p2 := ⟨67421104128860, 11, 0, 7, 1000658577634592, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 963398857152983, 17, 181125733266955, 17, 697556453675573, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private def tight_w4_2 : FastRevData :=
  { B := 286671394179799360, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 32141, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 76, q1d := 154, q1t := 49, q1u := 22, q1w := 49, A1 := 49410, b00 := 73927253030400, b01 := 0, b02 := 68153886603264, b03 := 320844278151936, b04 := 0, c10 := 580574557620042, c11 := 34229801332605, c12 := 589890915994117, c13 := 2600562368082699, c14 := 138887030, m00 := 0, m01 := 325998084401, m02 := 1914314535997, m03 := 10327360246299, m04 := 309753, m10 := 325998084401, m11 := -57191277141716, m12 := 0, m13 := 56865279057316, m14 := 50, m20 := 1914314535997, m21 := 0, m22 := -136299593143224, m23 := 67192639303615, m24 := 304550, m30 := 10327360246299, m31 := 56865279057316, m32 := 67192639303615, m33 := -67192639303614, m34 := 1645466, m40 := 309753, m41 := 50, m42 := 304550, m43 := 1645466, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7058375895877914, p0 := ⟨0, 77, 247260406562319, 54, 133985617292241, 54, 103461933683171, 47, 0, 43, 0, 27, 0, 27, 0, 23⟩, p1 := ⟨52234357252939, 24, 13360483654949, 17, 0, 17, 0, 16, 0, 14, 85332778654283, 8, 0, 8, 0, 7⟩, p2 := ⟨67421104128860, 11, 0, 7, 1000658577634592, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 24, 963398857152983, 17, 181125733266955, 17, 697556453675573, 16, 0, 14, 0, 8, 0, 8, 0, 7⟩ }

private theorem hdata_w4_2 : mkFastRevData { moving_w4_2 with tight := false } = data_w4_2 := by decide +kernel

private theorem htight_w4_2 : mkFastRevData { moving_w4_2 with tight := true } = tight_w4_2 := by decide +kernel

private theorem guards_w4_2_ok : reverseGuardsBool moving_w4_2 = true := by decide +kernel

private theorem rev_w4_2_lo :
    checkBoxFuel data_w4_2 232263365835571492 23 0 data_w4_2.u1d 0 data_w4_2.u1t 0 (cutLevel moving_w4_2 - 1) 0 data_w4_2.u1w = true := by
  decide +kernel

private theorem rev_w4_2_hi :
    checkBoxFuel tight_w4_2 232263365835571492 23 0 tight_w4_2.u1d 0 tight_w4_2.u1t (cutLevel moving_w4_2) tight_w4_2.u1u 0 tight_w4_2.u1w = true := by
  decide +kernel

private theorem rev_w4_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w4_2 Xstar) Xstar ≤ 232263365835571492 :=
  reverse_check_cut (W := moving_w4_2) hdata_w4_2 htight_w4_2 rev_w4_2_lo rev_w4_2_hi hch hle

theorem price_w4 : AdaptiveCover win4 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (77, 24, 12, 24) at h₀
  change leCap4 (addCap4 s₁ m₁) (171, 55, 26, 55) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 82
  · left
    refine ⟨(77, 24, 12, 24), (171, 55, 26, 55), (77, 24, 12, 24), (82, 55, 26, 55),
      302821673613993422, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w4_0_ok, fun hch hle => rev_w4_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (77, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (171, 55, 26, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 32
  · left
    refine ⟨(77, 24, 12, 24), (171, 55, 26, 55), (77, 24, 12, 24), (171, 32, 16, 32),
      302821673613993422, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w4_0_ok, fun hch hle => rev_w4_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (77, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (171, 55, 26, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 104
  · right
    refine ⟨(88, 22, 11, 22), (88, 22, 11, 22), (0, 0, 0, 0), (104, 55, 26, 55),
      257978236329079083, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w4_1_ok, fun hch hle => rev_w4_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (88, 22, 11, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (88, 22, 11, 22)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 37
  · right
    refine ⟨(88, 22, 11, 22), (88, 22, 11, 22), (0, 0, 0, 0), (171, 37, 18, 37),
      257978236329079083, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w4_1_ok, fun hch hle => rev_w4_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (88, 22, 11, 22)
      simp only [leCap4]; omega
    · change leCap4 m₁ (88, 22, 11, 22)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(66, 17, 8, 17), (66, 17, 8, 17), (0, 0, 0, 0), (171, 55, 26, 55),
    232263365835571492, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w4_2_ok, fun hch hle => rev_w4_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (66, 17, 8, 17)
    simp only [leCap4]; omega
  · change leCap4 m₁ (66, 17, 8, 17)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
