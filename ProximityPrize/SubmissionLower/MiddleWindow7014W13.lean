import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win13)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w13_0 := movingWindow win13 (53, 16, 7, 16) (139, 45, 21, 45)

private def data_w13_0 : FastRevData :=
  { B := 343958573132086743, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 681623054165079, c11 := 16792101158439, c12 := 519391222363447, c13 := 3048702627525305, c14 := 686303501, m00 := 0, m01 := 151280156813, m02 := 2224635453914, m03 := 12163789976102, m04 := 1653061, m10 := 151280156813, m11 := -58728764536664, m12 := 0, m13 := 58577484379852, m14 := 38, m20 := 2224635453914, m21 := 0, m22 := -143707184165820, m23 := 70741274355954, m24 := 1698433, m30 := 12163789976102, m31 := 58577484379852, m32 := 70741274355954, m33 := -70741274355953, m34 := 7406734, m40 := 1653061, m41 := 38, m42 := 1698433, m43 := 7406734, m44 := 0, e0 := 125053557442062, e1 := 1210317092320, e2 := 0, e3 := 632796747295507, e4 := 138753920, EB := 9974650168332400, p0 := ⟨0, 81, 16021150984204, 60, 86814187516340, 49, 164974165487202, 42, 154651776982060, 39, 101430006223132, 37, 173526258161700, 35, 0, 32⟩, p1 := ⟨1966650565769, 25, 1664074017859, 18, 1512797424230, 15, 2723042503890, 13, 2269202332549, 12, 2874323064453, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 155260293264482, 7, 0, 6, 651844362578788, 6, 0, 5, 149455915160800, 5, 12004069911091, 4⟩, p3 := ⟨0, 25, 182688139718512, 18, 249202958147300, 15, 776277257890299, 13, 405999207071606, 12, 809242452159180, 12, 147514447239877, 11, 0, 10⟩ }

private def tight_w13_0 : FastRevData :=
  { B := 343958573132086743, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 681623054165079, c11 := 16792101158439, c12 := 519391222363447, c13 := 3048702627525305, c14 := 686303501, m00 := 0, m01 := 151280156813, m02 := 2209946354797, m03 := 10915497804598, m04 := 1460539, m10 := 151280156813, m11 := -59493948559439, m12 := 0, m13 := 59342668402627, m14 := 38, m20 := 2209946354797, m21 := 0, m22 := -142726278769245, m23 := 70258166207225, m24 := 1684277, m30 := 10915497804598, m31 := 59342668402627, m32 := 70258166207225, m33 := -70258166207224, m34 := 6944626, m40 := 1460539, m41 := 38, m42 := 1684277, m43 := 6944626, m44 := 0, e0 := 125053557442062, e1 := 1210317092320, e2 := 0, e3 := 632796747295507, e4 := 138753920, EB := 9974650168332400, p0 := ⟨0, 81, 16021150984204, 60, 86814187516340, 49, 164974165487202, 42, 154651776982060, 39, 101430006223132, 37, 173526258161700, 35, 0, 32⟩, p1 := ⟨1966650565769, 25, 1664074017859, 18, 1512797424230, 15, 2723042503890, 13, 2269202332549, 12, 2874323064453, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 155260293264482, 7, 0, 6, 651844362578788, 6, 0, 5, 149455915160800, 5, 12004069911091, 4⟩, p3 := ⟨0, 25, 182688139718512, 18, 249202958147300, 15, 776277257890299, 13, 405999207071606, 12, 809242452159180, 12, 147514447239877, 11, 0, 10⟩ }

private theorem hdata_w13_0 : mkFastRevData { moving_w13_0 with tight := false } = data_w13_0 := by decide +kernel

private theorem htight_w13_0 : mkFastRevData { moving_w13_0 with tight := true } = tight_w13_0 := by decide +kernel

private theorem guards_w13_0_ok : reverseGuardsBool moving_w13_0 = true := by decide +kernel

private theorem rev_w13_0_lo :
    checkBoxFuel data_w13_0 286851900785089678 23 0 data_w13_0.u1d 0 data_w13_0.u1t 0 (cutLevel moving_w13_0 - 1) 0 data_w13_0.u1w = true := by
  decide +kernel

private theorem rev_w13_0_hi :
    checkBoxFuel tight_w13_0 286851900785089678 23 0 tight_w13_0.u1d 0 tight_w13_0.u1t (cutLevel moving_w13_0) tight_w13_0.u1u 0 tight_w13_0.u1w = true := by
  decide +kernel

private theorem rev_w13_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w13_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w13_0 Xstar) Xstar ≤ 286851900785089678 :=
  reverse_check_cut (W := moving_w13_0) hdata_w13_0 htight_w13_0 rev_w13_0_lo rev_w13_0_hi hch hle

private def moving_w13_1 := movingWindow (reuseWindow win13) (56, 13, 6, 13) (56, 13, 6, 13)

private def data_w13_1 : FastRevData :=
  { B := 318413315854561004, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 659481238920598, c11 := 33820707571419, c12 := 485506871198608, c13 := 3099240566514648, c14 := 143335010, m00 := 0, m01 := 304691020061, m02 := 1890791523584, m03 := 11735945357446, m04 := 301666, m10 := 304691020061, m11 := -63417988064554, m12 := 0, m13 := 63113297044494, m14 := 44, m20 := 1890791523584, m21 := 0, m22 := -151589276327462, m23 := 74849242401940, m24 := 302949, m30 := 11735945357446, m31 := 63113297044494, m32 := 74849242401940, m33 := -74849242401939, m34 := 1709650, m40 := 301666, m41 := 44, m42 := 302949, m43 := 1709650, m44 := 0, e0 := 119361356631986, e1 := 2437615972696, e2 := 0, e3 := 626769891398903, e4 := 29007339, EB := 9820266944058140, p0 := ⟨0, 81, 12117586391230, 60, 84587613552727, 49, 160663669926147, 42, 151879048922204, 39, 98766265429246, 37, 170445277736810, 35, 0, 32⟩, p1 := ⟨3960993134393, 25, 3351592296679, 18, 3046905402410, 15, 5484437992026, 13, 4570365278167, 12, 5789129479587, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 149904960721833, 7, 0, 6, 656975600469001, 6, 0, 5, 142212556244392, 5, 34194129639261, 4⟩, p3 := ⟨0, 25, 193418537058643, 18, 253665684197980, 15, 788935278924597, 13, 403553880892288, 12, 817211236864831, 12, 157785240705554, 11, 0, 10⟩ }

private def tight_w13_1 : FastRevData :=
  { B := 318413315854561004, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 659481238920598, c11 := 33820707571419, c12 := 485506871198608, c13 := 3099240566514648, c14 := 143335010, m00 := 0, m01 := 304691020061, m02 := 1877768641780, m03 := 10490726036020, m04 := 265728, m10 := 304691020061, m11 := -64173221458092, m12 := 0, m13 := 63868530438032, m14 := 44, m20 := 1877768641780, m21 := 0, m22 := -150596281589882, m23 := 74359256474052, m24 := 300428, m30 := 10490726036020, m31 := 63868530438032, m32 := 74359256474052, m33 := -74359256474051, m34 := 1584850, m40 := 265728, m41 := 44, m42 := 300428, m43 := 1584850, m44 := 0, e0 := 119361356631986, e1 := 2437615972696, e2 := 0, e3 := 626769891398903, e4 := 29007339, EB := 9820266944058140, p0 := ⟨0, 81, 12117586391230, 60, 84587613552727, 49, 160663669926147, 42, 151879048922204, 39, 98766265429246, 37, 170445277736810, 35, 0, 32⟩, p1 := ⟨3960993134393, 25, 3351592296679, 18, 3046905402410, 15, 5484437992026, 13, 4570365278167, 12, 5789129479587, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 149904960721833, 7, 0, 6, 656975600469001, 6, 0, 5, 142212556244392, 5, 34194129639261, 4⟩, p3 := ⟨0, 25, 193418537058643, 18, 253665684197980, 15, 788935278924597, 13, 403553880892288, 12, 817211236864831, 12, 157785240705554, 11, 0, 10⟩ }

private theorem hdata_w13_1 : mkFastRevData { moving_w13_1 with tight := false } = data_w13_1 := by decide +kernel

private theorem htight_w13_1 : mkFastRevData { moving_w13_1 with tight := true } = tight_w13_1 := by decide +kernel

private theorem guards_w13_1_ok : reverseGuardsBool moving_w13_1 = true := by decide +kernel

private theorem rev_w13_1_lo :
    checkBoxFuel data_w13_1 261606086485172783 23 0 data_w13_1.u1d 0 data_w13_1.u1t 0 (cutLevel moving_w13_1 - 1) 0 data_w13_1.u1w = true := by
  decide +kernel

private theorem rev_w13_1_hi :
    checkBoxFuel tight_w13_1 261606086485172783 23 0 tight_w13_1.u1d 0 tight_w13_1.u1t (cutLevel moving_w13_1) tight_w13_1.u1u 0 tight_w13_1.u1w = true := by
  decide +kernel

private theorem rev_w13_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w13_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w13_1 Xstar) Xstar ≤ 261606086485172783 :=
  reverse_check_cut (W := moving_w13_1) hdata_w13_1 htight_w13_1 rev_w13_1_lo rev_w13_1_hi hch hle

private def moving_w13_2 := movingWindow (reuseWindow win13) (48, 11, 5, 11) (48, 11, 5, 11)

private def data_w13_2 : FastRevData :=
  { B := 303388203167554971, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 631303597294181, c11 := 33820706978967, c12 := 473391110520244, c13 := 2946391114745604, c14 := 119159692, m00 := 0, m01 := 304691020061, m02 := 1886121013618, m03 := 11185741487593, m04 := 249490, m10 := 304691020061, m11 := -60145371718977, m12 := 0, m13 := 59840680698917, m14 := 38, m20 := 1886121013618, m21 := 0, m22 := -143938965386634, m23 := 71026422186509, m24 := 274900, m30 := 11185741487593, m31 := 59840680698917, m32 := 71026422186509, m33 := -71026422186508, m34 := 1414567, m40 := 249490, m41 := 38, m42 := 274900, m43 := 1414567, m44 := 0, e0 := 116174836356364, e1 := 2437603998304, e2 := 0, e3 := 606011071440923, e4 := 24330692, EB := 9539010374409510, p0 := ⟨0, 81, 7223034012325, 60, 81246431355353, 49, 155460992110483, 42, 147166602778948, 39, 96285726774119, 37, 165721935762814, 35, 0, 32⟩, p1 := ⟨3960991787993, 25, 3351593513587, 18, 3046906056710, 15, 5484438042354, 13, 4570365281269, 12, 5789129466165, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 142451864916795, 7, 0, 6, 636929822045733, 6, 0, 5, 141625785125642, 5, 27343971781144, 4⟩, p3 := ⟨0, 25, 164011583668578, 18, 240490652669675, 15, 758787569563530, 13, 390236272133246, 12, 789872390805359, 12, 152218617479910, 11, 0, 10⟩ }

private def tight_w13_2 : FastRevData :=
  { B := 303388203167554971, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 61756, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 338, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 98742, b00 := 75405632702400, b01 := 0, b02 := 69516811862784, b03 := 327260445928416, b04 := 0, c10 := 631303597294181, c11 := 33820706978967, c12 := 473391110520244, c13 := 2946391114745604, c14 := 119159692, m00 := 0, m01 := 304691020061, m02 := 1873149268784, m03 := 9945927770083, m04 := 219214, m10 := 304691020061, m11 := -60908473813841, m12 := 0, m13 := 60603782793781, m14 := 38, m20 := 1873149268784, m21 := 0, m22 := -142972570396509, m23 := 70549710563864, m24 := 272614, m30 := 9945927770083, m31 := 60603782793781, m32 := 70549710563864, m33 := -70549710563863, m34 := 1307946, m40 := 219214, m41 := 38, m42 := 272614, m43 := 1307946, m44 := 0, e0 := 116174836356364, e1 := 2437603998304, e2 := 0, e3 := 606011071440923, e4 := 24330692, EB := 9539010374409510, p0 := ⟨0, 81, 7223034012325, 60, 81246431355353, 49, 155460992110483, 42, 147166602778948, 39, 96285726774119, 37, 165721935762814, 35, 0, 32⟩, p1 := ⟨3960991787993, 25, 3351593513587, 18, 3046906056710, 15, 5484438042354, 13, 4570365281269, 12, 5789129466165, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 142451864916795, 7, 0, 6, 636929822045733, 6, 0, 5, 141625785125642, 5, 27343971781144, 4⟩, p3 := ⟨0, 25, 164011583668578, 18, 240490652669675, 15, 758787569563530, 13, 390236272133246, 12, 789872390805359, 12, 152218617479910, 11, 0, 10⟩ }

private theorem hdata_w13_2 : mkFastRevData { moving_w13_2 with tight := false } = data_w13_2 := by decide +kernel

private theorem htight_w13_2 : mkFastRevData { moving_w13_2 with tight := true } = tight_w13_2 := by decide +kernel

private theorem guards_w13_2_ok : reverseGuardsBool moving_w13_2 = true := by decide +kernel

private theorem rev_w13_2_lo :
    checkBoxFuel data_w13_2 250271965989226796 23 0 data_w13_2.u1d 0 data_w13_2.u1t 0 (cutLevel moving_w13_2 - 1) 0 data_w13_2.u1w = true := by
  decide +kernel

private theorem rev_w13_2_hi :
    checkBoxFuel tight_w13_2 250271965989226796 23 0 tight_w13_2.u1d 0 tight_w13_2.u1t (cutLevel moving_w13_2) tight_w13_2.u1u 0 tight_w13_2.u1w = true := by
  decide +kernel

private theorem rev_w13_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w13_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w13_2 Xstar) Xstar ≤ 250271965989226796 :=
  reverse_check_cut (W := moving_w13_2) hdata_w13_2 htight_w13_2 rev_w13_2_lo rev_w13_2_hi hch hle

theorem price_w13 : AdaptiveCover win13 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (53, 16, 7, 16) at h₀
  change leCap4 (addCap4 s₁ m₁) (139, 45, 21, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 82
  · left
    refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (82, 45, 21, 45),
      286851900785089678, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w13_0_ok, fun hch hle => rev_w13_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (53, 16, 7, 16)
      simp only [leCap4]; omega
    · change leCap4 m₁ (139, 45, 21, 45)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · left
    refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (139, 31, 15, 31),
      286851900785089678, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w13_0_ok, fun hch hle => rev_w13_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (53, 16, 7, 16)
      simp only [leCap4]; omega
    · change leCap4 m₁ (139, 45, 21, 45)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 90
  · right
    refine ⟨(56, 13, 6, 13), (56, 13, 6, 13), (0, 0, 0, 0), (90, 45, 21, 45),
      261606086485172783, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w13_1_ok, fun hch hle => rev_w13_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (56, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (56, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 33
  · right
    refine ⟨(56, 13, 6, 13), (56, 13, 6, 13), (0, 0, 0, 0), (139, 33, 16, 33),
      261606086485172783, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w13_1_ok, fun hch hle => rev_w13_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (56, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (56, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(48, 11, 5, 11), (48, 11, 5, 11), (0, 0, 0, 0), (139, 45, 21, 45),
    250271965989226796, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w13_2_ok, fun hch hle => rev_w13_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (48, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (48, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
