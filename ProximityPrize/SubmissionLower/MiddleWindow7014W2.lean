import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win2)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w2_0 := movingWindow win2 (93, 29, 14, 29) (173, 55, 26, 55)

private def data_w2_0 : FastRevData :=
  { B := 352961472054059417, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 158884, u1d := 75, u1t := 23, u1u := 11, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 37, q1d := 150, q1t := 47, q1u := 22, q1w := 47, A1 := 33755, b00 := 69982998848000, b01 := 0, b02 := 84329513611840, b03 := 302326555023360, b04 := 0, c10 := 623367081132711, c11 := 19312725311748, c12 := 413762962586047, c13 := 2820721438433694, c14 := 1234465873, m00 := 0, m01 := 187502166191, m02 := 1580844899986, m03 := 12333329352187, m04 := 3241356, m10 := 187502166191, m11 := -58303380681235, m12 := 0, m13 := 58115878515045, m14 := 65, m20 := 1580844899986, m21 := 0, m22 := -142479260634449, m23 := 70449207867232, m24 := 1990573, m30 := 12333329352187, m31 := 58115878515045, m32 := 70449207867232, m33 := -70449207867231, m34 := 14988656, m40 := 3241356, m41 := 65, m42 := 1990573, m43 := 14988656, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8050438377154519, p0 := ⟨63417652843381, 75, 250114673542335, 55, 91953621964196, 52, 82418575758953, 45, 100235668438330, 40, 0, 37, 0, 32, 0, 21⟩, p1 := ⟨1500016448193, 23, 59325418119896, 18, 0, 17, 0, 15, 95784590934930, 13, 0, 12, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 8037663779895, 9, 359368994833379, 8, 328810798060479, 7, 231898980872074, 6, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨199305193759014, 23, 892595132589158, 18, 346380510623594, 18, 263556064886818, 15, 277937709427859, 13, 8582053615996, 12, 0, 10, 0, 6⟩ }

private def tight_w2_0 : FastRevData :=
  { B := 352961472054059417, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 158884, u1d := 75, u1t := 23, u1u := 11, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 37, q1d := 150, q1t := 47, q1u := 22, q1w := 47, A1 := 33755, b00 := 69982998848000, b01 := 0, b02 := 84329513611840, b03 := 302326555023360, b04 := 0, c10 := 623367081132711, c11 := 19312725311748, c12 := 413762962586047, c13 := 2820721438433694, c14 := 1234465873, m00 := 0, m01 := 187502166191, m02 := 1577381645630, m03 := 12036921313964, m04 := 3123373, m10 := 187502166191, m11 := -58477035592826, m12 := 0, m13 := 58289533426636, m14 := 65, m20 := 1577381645630, m21 := 0, m22 := -142230291126828, m23 := 70326454740600, m24 := 1985023, m30 := 12036921313964, m31 := 58289533426636, m32 := 70326454740600, m33 := -70326454740599, m34 := 14707472, m40 := 3123373, m41 := 65, m42 := 1985023, m43 := 14707472, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8050438377154519, p0 := ⟨63417652843381, 75, 250114673542335, 55, 91953621964196, 52, 82418575758953, 45, 100235668438330, 40, 0, 37, 0, 32, 0, 21⟩, p1 := ⟨1500016448193, 23, 59325418119896, 18, 0, 17, 0, 15, 95784590934930, 13, 0, 12, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 8037663779895, 9, 359368994833379, 8, 328810798060479, 7, 231898980872074, 6, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨199305193759014, 23, 892595132589158, 18, 346380510623594, 18, 263556064886818, 15, 277937709427859, 13, 8582053615996, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w2_0 : mkFastRevData { moving_w2_0 with tight := false } = data_w2_0 := by decide +kernel

private theorem htight_w2_0 : mkFastRevData { moving_w2_0 with tight := true } = tight_w2_0 := by decide +kernel

private theorem guards_w2_0_ok : reverseGuardsBool moving_w2_0 = true := by decide +kernel

private theorem rev_w2_0_lo :
    checkBoxFuel data_w2_0 280135370331544515 23 0 data_w2_0.u1d 0 data_w2_0.u1t 0 (cutLevel moving_w2_0 - 1) 0 data_w2_0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_hi :
    checkBoxFuel tight_w2_0 280135370331544515 23 0 tight_w2_0.u1d 0 tight_w2_0.u1t (cutLevel moving_w2_0) tight_w2_0.u1u 0 tight_w2_0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_0 Xstar) Xstar ≤ 280135370331544515 :=
  reverse_check_cut (W := moving_w2_0) hdata_w2_0 htight_w2_0 rev_w2_0_lo rev_w2_0_hi hch hle

private def moving_w2_1 := movingWindow win2 (65, 29, 14, 29) (173, 55, 26, 55)

private def data_w2_1 : FastRevData :=
  { B := 335034444200014170, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 158884, u1d := 75, u1t := 23, u1u := 11, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 37, q1d := 150, q1t := 47, q1u := 22, q1w := 47, A1 := 33755, b00 := 69982998848000, b01 := 0, b02 := 84329513611840, b03 := 302326555023360, b04 := 0, c10 := 621021191829872, c11 := 19312724366608, c12 := 382022865654473, c13 := 2590311760305730, c14 := 1068007729, m00 := 0, m01 := 187502166191, m02 := 1573260641415, m03 := 12286981105363, m04 := 3221566, m10 := 187502166191, m11 := -48098556817801, m12 := 0, m13 := 47911054651611, m14 := 37, m20 := 1573260641415, m21 := 0, m22 := -121969332155361, m23 := 60198035756974, m24 := 1522628, m30 := 12286981105363, m31 := 47911054651611, m32 := 60198035756974, m33 := -60198035756973, m34 := 11729220, m40 := 3221566, m41 := 37, m42 := 1522628, m43 := 11729220, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7716187116025518, p0 := ⟨63349443557656, 75, 249066143940395, 55, 91530893761733, 52, 82055236810561, 45, 99793500701260, 40, 0, 37, 0, 32, 0, 21⟩, p1 := ⟨1500016827845, 23, 49176164981101, 18, 0, 17, 0, 15, 85310855729063, 13, 0, 12, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 0, 9, 326082766951456, 8, 297231252818334, 7, 210639596469640, 6, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨151341057334861, 23, 828087114219742, 18, 324143591218548, 18, 251884638973053, 15, 276035959159683, 13, 0, 12, 0, 10, 0, 6⟩ }

private def tight_w2_1 : FastRevData :=
  { B := 335034444200014170, u0d := 143, u0t := 45, u0u := 20, u0w := 45, u0a := 158884, u1d := 75, u1t := 23, u1u := 11, u1w := 23, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 37, q1d := 150, q1t := 47, q1u := 22, q1w := 47, A1 := 33755, b00 := 69982998848000, b01 := 0, b02 := 84329513611840, b03 := 302326555023360, b04 := 0, c10 := 621021191829872, c11 := 19312724366608, c12 := 382022865654473, c13 := 2590311760305730, c14 := 1068007729, m00 := 0, m01 := 187502166191, m02 := 1569837657458, m03 := 11992495605842, m04 := 3104352, m10 := 187502166191, m11 := -48282365836049, m12 := 0, m13 := 48094863669859, m14 := 37, m20 := 1569837657458, m21 := 0, m22 := -121744556208858, m23 := 60087359275701, m24 := 1518406, m30 := 11992495605842, m31 := 48094863669859, m32 := 60087359275701, m33 := -60087359275700, m34 := 11547097, m40 := 3104352, m41 := 37, m42 := 1518406, m43 := 11547097, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7716187116025518, p0 := ⟨63349443557656, 75, 249066143940395, 55, 91530893761733, 52, 82055236810561, 45, 99793500701260, 40, 0, 37, 0, 32, 0, 21⟩, p1 := ⟨1500016827845, 23, 49176164981101, 18, 0, 17, 0, 15, 85310855729063, 13, 0, 12, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 0, 9, 326082766951456, 8, 297231252818334, 7, 210639596469640, 6, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨151341057334861, 23, 828087114219742, 18, 324143591218548, 18, 251884638973053, 15, 276035959159683, 13, 0, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w2_1 : mkFastRevData { moving_w2_1 with tight := false } = data_w2_1 := by decide +kernel

private theorem htight_w2_1 : mkFastRevData { moving_w2_1 with tight := true } = tight_w2_1 := by decide +kernel

private theorem guards_w2_1_ok : reverseGuardsBool moving_w2_1 = true := by decide +kernel

private theorem rev_w2_1_lo :
    checkBoxFuel data_w2_1 272022933921781195 23 0 data_w2_1.u1d 0 data_w2_1.u1t 0 (cutLevel moving_w2_1 - 1) 0 data_w2_1.u1w = true := by
  decide +kernel

private theorem rev_w2_1_hi :
    checkBoxFuel tight_w2_1 272022933921781195 23 0 tight_w2_1.u1d 0 tight_w2_1.u1t (cutLevel moving_w2_1) tight_w2_1.u1u 0 tight_w2_1.u1w = true := by
  decide +kernel

private theorem rev_w2_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_1 Xstar) Xstar ≤ 272022933921781195 :=
  reverse_check_cut (W := moving_w2_1) hdata_w2_1 htight_w2_1 rev_w2_1_lo rev_w2_1_hi hch hle

theorem price_w2 : PriceCover win2 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (93, 29, 14, 29) at h₀
  change leCap4 (addCap4 s₁ m₁) (173, 55, 26, 55) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 27
  · refine ⟨(93, 29, 14, 29), (173, 55, 26, 55), (29, 29, 14, 29), (173, 55, 26, 55),
        280135370331544515, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_0_ok, fun hch hle => rev_w2_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (93, 29, 14, 29)
      simp only [leCap4]; omega
    · change leCap4 m₁ (173, 55, 26, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(65, 29, 14, 29), (173, 55, 26, 55), (93, 29, 14, 29), (173, 55, 26, 55),
        272022933921781195, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_1_ok, fun hch hle => rev_w2_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (65, 29, 14, 29)
      simp only [leCap4]; omega
    · change leCap4 m₁ (173, 55, 26, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
