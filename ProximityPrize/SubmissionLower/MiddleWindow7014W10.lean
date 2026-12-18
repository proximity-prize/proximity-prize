import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win10)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w10_0 := movingWindow win10 (50, 15, 7, 15) (160, 50, 25, 51)

private def data_w10_0 : FastRevData :=
  { B := 333000372937272534, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 51523, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 245, q1d := 159, q1t := 51, q1u := 23, q1w := 51, A1 := 42887, b00 := 71836328528000, b01 := 0, b02 := 87281139161520, b03 := 313206392382080, b04 := 0, c10 := 648713989824980, c11 := 28191243332507, c12 := 636821672278178, c13 := 2791394727724136, c14 := 712252618, m00 := 0, m01 := 261011538164, m02 := 2199944675404, m03 := 11465286815110, m04 := 1726544, m10 := 261011538164, m11 := -56309025725617, m12 := 0, m13 := 56048014187454, m14 := 46570, m20 := 2199944675404, m21 := 0, m22 := -137226546680530, m23 := 67513301002564, m24 := 1461782, m30 := 11465286815110, m31 := 56048014187454, m32 := 67513301002564, m33 := -67513301002563, m34 := 7877181, m40 := 1726544, m41 := 46570, m42 := 1461782, m43 := 7877181, m44 := 0, e0 := 199289241503688, e1 := 0, e2 := 0, e3 := 738972862572765, e4 := 205419305, EB := 10698945983909338, p0 := ⟨0, 79, 40750293736660, 59, 56803579352956, 49, 89904334786229, 40, 343571775731050, 36, 60913527223079, 36, 0, 35, 0, 31⟩, p1 := ⟨3392070967365, 25, 53495561104660, 18, 0, 15, 0, 13, 16226578066428, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨24643344414187, 11, 0, 8, 0, 7, 199757145970324, 6, 560674427977440, 5, 0, 5, 0, 5, 83665618558746, 4⟩, p3 := ⟨0, 25, 275897953164684, 18, 221126406129265, 15, 206423498424073, 13, 1107327123490454, 12, 649642920036660, 12, 0, 11, 0, 10⟩ }

private def tight_w10_0 : FastRevData :=
  { B := 333000372937272534, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 51523, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 245, q1d := 159, q1t := 51, q1u := 23, q1w := 51, A1 := 42887, b00 := 71836328528000, b01 := 0, b02 := 87281139161520, b03 := 313206392382080, b04 := 0, c10 := 648713989824980, c11 := 28191243332507, c12 := 636821672278178, c13 := 2791394727724136, c14 := 712252618, m00 := 0, m01 := 261011538164, m02 := 2183871038369, m03 := 10347760584372, m04 := 1522712, m10 := 261011538164, m11 := -57002792434512, m12 := 0, m13 := 56741780896349, m14 := 47332, m20 := 2183871038369, m21 := 0, m22 := -136362953999807, m23 := 67089541480720, m24 := 1449631, m30 := 10347760584372, m31 := 56741780896349, m32 := 67089541480720, m33 := -67089541480719, m34 := 7379921, m40 := 1522712, m41 := 47332, m42 := 1449631, m43 := 7379921, m44 := 0, e0 := 199289241503688, e1 := 0, e2 := 0, e3 := 738972862572765, e4 := 205419305, EB := 10698945983909338, p0 := ⟨0, 79, 40750293736660, 59, 56803579352956, 49, 89904334786229, 40, 343571775731050, 36, 60913527223079, 36, 0, 35, 0, 31⟩, p1 := ⟨3392070967365, 25, 53495561104660, 18, 0, 15, 0, 13, 16226578066428, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨24643344414187, 11, 0, 8, 0, 7, 199757145970324, 6, 560674427977440, 5, 0, 5, 0, 5, 83665618558746, 4⟩, p3 := ⟨0, 25, 275897953164684, 18, 221126406129265, 15, 206423498424073, 13, 1107327123490454, 12, 649642920036660, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w10_0 : mkFastRevData { moving_w10_0 with tight := false } = data_w10_0 := by decide +kernel

private theorem htight_w10_0 : mkFastRevData { moving_w10_0 with tight := true } = tight_w10_0 := by decide +kernel

private theorem guards_w10_0_ok : reverseGuardsBool moving_w10_0 = true := by decide +kernel

private theorem rev_w10_0_lo :
    checkBoxFuel data_w10_0 292408501366252099 23 0 data_w10_0.u1d 0 data_w10_0.u1t 0 (cutLevel moving_w10_0 - 1) 0 data_w10_0.u1w = true := by
  decide +kernel

private theorem rev_w10_0_hi :
    checkBoxFuel tight_w10_0 292408501366252099 23 0 tight_w10_0.u1d 0 tight_w10_0.u1t (cutLevel moving_w10_0) tight_w10_0.u1u 0 tight_w10_0.u1w = true := by
  decide +kernel

private theorem rev_w10_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_0 Xstar) Xstar ≤ 292408501366252099 :=
  reverse_check_cut (W := moving_w10_0) hdata_w10_0 htight_w10_0 rev_w10_0_lo rev_w10_0_hi hch hle

private def moving_w10_1 := movingWindow win10 (50, 15, 7, 15) (63, 16, 8, 16)

private def data_w10_1 : FastRevData :=
  { B := 281105640015819700, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 51523, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 245, q1d := 159, q1t := 51, q1u := 23, q1w := 51, A1 := 42887, b00 := 71836328528000, b01 := 0, b02 := 87281139161520, b03 := 313206392382080, b04 := 0, c10 := 612148104577989, c11 := 18869537723328, c12 := 626648516290166, c13 := 2644171383516131, c14 := 570228112, m00 := 0, m01 := 174717927587, m02 := 2247885570167, m03 := 10813290646316, m04 := 1359368, m10 := 174717927587, m11 := -53538042008238, m12 := 0, m13 := 53363324080652, m14 := 36, m20 := 2247885570167, m21 := 0, m22 := -130601115024101, m23 := 64176614726968, m24 := 1235925, m30 := 10813290646316, m31 := 53363324080652, m32 := 64176614726968, m33 := -64176614726967, m34 := 6385502, m40 := 1359368, m41 := 36, m42 := 1235925, m43 := 6385502, m44 := 0, e0 := 192035701386312, e1 := 0, e2 := 0, e3 := 713061449893534, e4 := 165055738, EB := 10345513257461787, p0 := ⟨0, 79, 33016789711107, 59, 53830252968107, 49, 85541622341590, 40, 330705531942078, 36, 59457336646679, 36, 0, 35, 0, 31⟩, p1 := ⟨2271332348999, 25, 49603416055823, 18, 0, 15, 0, 13, 12601139003218, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨22078786916978, 11, 0, 8, 0, 7, 194854387640674, 6, 549149063686814, 5, 0, 5, 0, 5, 75897552052564, 4⟩, p3 := ⟨0, 25, 241666178857191, 18, 209037801294464, 15, 195995170834811, 13, 1069056862564659, 12, 627938726933792, 12, 0, 11, 0, 10⟩ }

private def tight_w10_1 : FastRevData :=
  { B := 281105640015819700, u0d := 144, u0t := 45, u0u := 20, u0w := 45, u0a := 51523, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 245, q1d := 159, q1t := 51, q1u := 23, q1w := 51, A1 := 42887, b00 := 71836328528000, b01 := 0, b02 := 87281139161520, b03 := 313206392382080, b04 := 0, c10 := 612148104577989, c11 := 18869537723328, c12 := 626648516290166, c13 := 2644171383516131, c14 := 570228112, m00 := 0, m01 := 174717927587, m02 := 2231811933132, m03 := 9695764415578, m04 := 1198789, m10 := 174717927587, m11 := -54231808717133, m12 := 0, m13 := 54057090789547, m14 := 36, m20 := 2231811933132, m21 := 0, m22 := -129737522343378, m23 := 63752855205124, m24 := 1225652, m30 := 9695764415578, m31 := 54057090789547, m32 := 63752855205124, m33 := -63752855205123, m34 := 5973003, m40 := 1198789, m41 := 36, m42 := 1225652, m43 := 5973003, m44 := 0, e0 := 192035701386312, e1 := 0, e2 := 0, e3 := 713061449893534, e4 := 165055738, EB := 10345513257461787, p0 := ⟨0, 79, 33016789711107, 59, 53830252968107, 49, 85541622341590, 40, 330705531942078, 36, 59457336646679, 36, 0, 35, 0, 31⟩, p1 := ⟨2271332348999, 25, 49603416055823, 18, 0, 15, 0, 13, 12601139003218, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨22078786916978, 11, 0, 8, 0, 7, 194854387640674, 6, 549149063686814, 5, 0, 5, 0, 5, 75897552052564, 4⟩, p3 := ⟨0, 25, 241666178857191, 18, 209037801294464, 15, 195995170834811, 13, 1069056862564659, 12, 627938726933792, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w10_1 : mkFastRevData { moving_w10_1 with tight := false } = data_w10_1 := by decide +kernel

private theorem htight_w10_1 : mkFastRevData { moving_w10_1 with tight := true } = tight_w10_1 := by decide +kernel

private theorem guards_w10_1_ok : reverseGuardsBool moving_w10_1 = true := by decide +kernel

private theorem rev_w10_1_lo :
    checkBoxFuel data_w10_1 238350995297476522 23 0 data_w10_1.u1d 0 data_w10_1.u1t 0 (cutLevel moving_w10_1 - 1) 0 data_w10_1.u1w = true := by
  decide +kernel

private theorem rev_w10_1_hi :
    checkBoxFuel tight_w10_1 238350995297476522 23 0 tight_w10_1.u1d 0 tight_w10_1.u1t (cutLevel moving_w10_1) tight_w10_1.u1u 0 tight_w10_1.u1w = true := by
  decide +kernel

private theorem rev_w10_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_1 Xstar) Xstar ≤ 238350995297476522 :=
  reverse_check_cut (W := moving_w10_1) hdata_w10_1 htight_w10_1 rev_w10_1_lo rev_w10_1_hi hch hle

theorem price_w10 : PriceCover win10 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (50, 15, 7, 15) at h₀
  change leCap4 (addCap4 s₁ m₁) (160, 50, 25, 51) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₁.1 ≤ 96
  · refine ⟨(50, 15, 7, 15), (160, 50, 25, 51), (50, 15, 7, 15), (96, 50, 25, 51),
        292408501366252099, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_0_ok, fun hch hle => rev_w10_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (50, 15, 7, 15)
      simp only [leCap4]; omega
    · change leCap4 m₁ (160, 50, 25, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases hw : s₁.2.2.2 ≤ 34
  · refine ⟨(50, 15, 7, 15), (160, 50, 25, 51), (50, 15, 7, 15), (160, 34, 17, 34),
        292408501366252099, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_0_ok, fun hch hle => rev_w10_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (50, 15, 7, 15)
      simp only [leCap4]; omega
    · change leCap4 m₁ (160, 50, 25, 51)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(50, 15, 7, 15), (63, 16, 8, 16), (50, 15, 7, 15), (160, 50, 25, 51),
        238350995297476522, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_1_ok, fun hch hle => rev_w10_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (50, 15, 7, 15)
      simp only [leCap4]; omega
    · change leCap4 m₁ (63, 16, 8, 16)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
