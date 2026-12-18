import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win20)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w20_0 := movingWindow win20 (46, 14, 6, 14) (138, 44, 21, 44)

private def data_w20_0 : FastRevData :=
  { B := 340660200988818902, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 688330915829416, c11 := 73989836484447, c12 := 680607022334927, c13 := 2929305448384403, c14 := 624146497, m00 := 0, m01 := 147018743945, m02 := 2362935425786, m03 := 11772063538585, m04 := 1458167, m10 := 147018743945, m11 := -57376717148524, m12 := 0, m13 := 57229698404580, m14 := 33, m20 := 2362935425786, m21 := 0, m22 := -140366459312113, m23 := 69001761943165, m24 := 1594798, m30 := 11772063538585, m31 := 57229698404580, m32 := 69001761943165, m33 := -69001761943164, m34 := 6487056, m40 := 1458167, m41 := 33, m42 := 1594798, m43 := 6487056, m44 := 0, e0 := 164821965245807, e1 := 0, e2 := 228494167187588, e3 := 502261134905171, e4 := 137141049, EB := 10046095956726711, p0 := ⟨0, 83, 58356971613736, 61, 91489792196920, 51, 101339917879698, 44, 110638954735281, 40, 106513916986724, 36, 137451324667401, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 34960830445654, 7, 256448303931781, 6, 55002315100780, 5, 0, 5, 188987523013889, 5, 0, 4⟩, p3 := ⟨0, 26, 380656059931024, 19, 351957926471365, 16, 372022552556123, 14, 481115640196497, 12, 647739244572160, 11, 389218380284791, 11, 0, 10⟩ }

private def tight_w20_0 : FastRevData :=
  { B := 340660200988818902, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 688330915829416, c11 := 73989836484447, c12 := 680607022334927, c13 := 2929305448384403, c14 := 624146497, m00 := 0, m01 := 147018743945, m02 := 2541987314882, m03 := 10530172045053, m04 := 1299276, m10 := 147018743945, m11 := -57977949587844, m12 := 0, m13 := 57830930843900, m14 := 33, m20 := 2541987314882, m21 := 0, m22 := -139264193092786, m23 := 68361102888953, m24 := 1653545, m30 := 10530172045053, m31 := 57830930843900, m32 := 68361102888953, m33 := -68361102888952, m34 := 6068893, m40 := 1299276, m41 := 33, m42 := 1653545, m43 := 6068893, m44 := 0, e0 := 164821965245807, e1 := 0, e2 := 228494167187588, e3 := 502261134905171, e4 := 137141049, EB := 10046095956726711, p0 := ⟨0, 83, 58356971613736, 61, 91489792196920, 51, 101339917879698, 44, 110638954735281, 40, 106513916986724, 36, 137451324667401, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 34960830445654, 7, 256448303931781, 6, 55002315100780, 5, 0, 5, 188987523013889, 5, 0, 4⟩, p3 := ⟨0, 26, 380656059931024, 19, 351957926471365, 16, 372022552556123, 14, 481115640196497, 12, 647739244572160, 11, 389218380284791, 11, 0, 10⟩ }

private theorem hdata_w20_0 : mkFastRevData { moving_w20_0 with tight := false } = data_w20_0 := by decide +kernel

private theorem htight_w20_0 : mkFastRevData { moving_w20_0 with tight := true } = tight_w20_0 := by decide +kernel

private theorem guards_w20_0_ok : reverseGuardsBool moving_w20_0 = true := by decide +kernel

private theorem rev_w20_0_lo :
    checkBoxFuel data_w20_0 285253056863242987 23 0 data_w20_0.u1d 0 data_w20_0.u1t 0 (cutLevel moving_w20_0 - 1) 0 data_w20_0.u1w = true := by
  decide +kernel

private theorem rev_w20_0_hi :
    checkBoxFuel tight_w20_0 285253056863242987 23 0 tight_w20_0.u1d 0 tight_w20_0.u1t (cutLevel moving_w20_0) tight_w20_0.u1u 0 tight_w20_0.u1w = true := by
  decide +kernel

private theorem rev_w20_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w20_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w20_0 Xstar) Xstar ≤ 285253056863242987 :=
  reverse_check_cut (W := moving_w20_0) hdata_w20_0 htight_w20_0 rev_w20_0_lo rev_w20_0_hi hch hle

private def moving_w20_1 := movingWindow (reuseWindow win20) (52, 11, 5, 11) (52, 11, 5, 11)

private def data_w20_1 : FastRevData :=
  { B := 315466981015868576, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 660683073834973, c11 := 97427115845655, c12 := 666027100796975, c13 := 2979292024487874, c14 := 129990287, m00 := 0, m01 := 304691020061, m02 := 2087656085072, m03 := 11221239118051, m04 := 252579, m10 := 304691020061, m11 := -62997028962223, m12 := 0, m13 := 62692337942163, m14 := 42, m20 := 2087656085072, m21 := 0, m22 := -149914810205498, m23 := 73913577060214, m24 := 313114, m30 := 11221239118051, m31 := 62692337942163, m32 := 73913577060214, m33 := -73913577060213, m34 := 1519724, m40 := 252579, m41 := 42, m42 := 313114, m43 := 1519724, m44 := 0, e0 := 158358034847649, e1 := 0, e2 := 227132003857027, e3 := 502679290938399, e4 := 29524333, EB := 9932600766030197, p0 := ⟨0, 83, 52534799329278, 61, 88246973976929, 51, 98338716923202, 44, 107337793223981, 40, 103552522948369, 36, 134322354208849, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 22480600542526, 7, 261421620011826, 6, 51001890049321, 5, 0, 5, 185433443536947, 5, 0, 4⟩, p3 := ⟨2678357880815, 26, 397381429809982, 19, 361102400216201, 16, 374776761899031, 14, 489861187133874, 12, 653707873714895, 11, 395183782925378, 11, 0, 10⟩ }

private def tight_w20_1 : FastRevData :=
  { B := 315466981015868576, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 660683073834973, c11 := 97427115845655, c12 := 666027100796975, c13 := 2979292024487874, c14 := 129990287, m00 := 0, m01 := 304691020061, m02 := 2268161067882, m03 := 9981293296702, m04 := 224437, m10 := 304691020061, m11 := -63584198571717, m12 := 0, m13 := 63279507551657, m14 := 42, m20 := 2268161067882, m21 := 0, m22 := -148789762764596, m23 := 73260800848358, m24 := 330416, m30 := 9981293296702, m31 := 63279507551657, m32 := 73260800848358, m33 := -73260800848357, m34 := 1400189, m40 := 224437, m41 := 42, m42 := 330416, m43 := 1400189, m44 := 0, e0 := 158358034847649, e1 := 0, e2 := 227132003857027, e3 := 502679290938399, e4 := 29524333, EB := 9932600766030197, p0 := ⟨0, 83, 52534799329278, 61, 88246973976929, 51, 98338716923202, 44, 107337793223981, 40, 103552522948369, 36, 134322354208849, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 22480600542526, 7, 261421620011826, 6, 51001890049321, 5, 0, 5, 185433443536947, 5, 0, 4⟩, p3 := ⟨2678357880815, 26, 397381429809982, 19, 361102400216201, 16, 374776761899031, 14, 489861187133874, 12, 653707873714895, 11, 395183782925378, 11, 0, 10⟩ }

private theorem hdata_w20_1 : mkFastRevData { moving_w20_1 with tight := false } = data_w20_1 := by decide +kernel

private theorem htight_w20_1 : mkFastRevData { moving_w20_1 with tight := true } = tight_w20_1 := by decide +kernel

private theorem guards_w20_1_ok : reverseGuardsBool moving_w20_1 = true := by decide +kernel

private theorem rev_w20_1_lo :
    checkBoxFuel data_w20_1 260567787628541871 23 0 data_w20_1.u1d 0 data_w20_1.u1t 0 (cutLevel moving_w20_1 - 1) 0 data_w20_1.u1w = true := by
  decide +kernel

private theorem rev_w20_1_hi :
    checkBoxFuel tight_w20_1 260567787628541871 23 0 tight_w20_1.u1d 0 tight_w20_1.u1t (cutLevel moving_w20_1) tight_w20_1.u1u 0 tight_w20_1.u1w = true := by
  decide +kernel

private theorem rev_w20_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w20_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w20_1 Xstar) Xstar ≤ 260567787628541871 :=
  reverse_check_cut (W := moving_w20_1) hdata_w20_1 htight_w20_1 rev_w20_1_lo rev_w20_1_hi hch hle

private def moving_w20_2 := movingWindow (reuseWindow win20) (43, 10, 5, 10) (43, 10, 5, 10)

private def data_w20_2 : FastRevData :=
  { B := 303844183375179531, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 646704525638441, c11 := 93125840883394, c12 := 569706066319980, c13 := 2876851037710548, c14 := 111553335, m00 := 0, m01 := 304691020061, m02 := 1561742276175, m03 := 11195659979298, m04 := 228613, m10 := 304691020061, m11 := -58695754307874, m12 := 0, m13 := 58391063287814, m14 := 34, m20 := 1561742276175, m21 := 0, m22 := -140735188810397, m23 := 69586723267112, m24 := 131123, m30 := 11195659979298, m31 := 58391063287814, m32 := 69586723267112, m33 := -69586723267111, m34 := 1329339, m40 := 228613, m41 := 34, m42 := 131123, m43 := 1329339, m44 := 0, e0 := 156265756551974, e1 := 0, e2 := 215796927534222, e3 := 487942430806238, e4 := 25399418, EB := 9700254918897334, p0 := ⟨0, 83, 49457037050550, 61, 86472184499609, 51, 97042481856238, 44, 105475144687888, 40, 101679873304815, 36, 132895405581562, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 242106970369202, 6, 43309935036507, 5, 0, 5, 164972792942243, 5, 0, 4⟩, p3 := ⟨0, 26, 371119881453859, 19, 347716260499260, 16, 365364731050316, 14, 475888407794170, 12, 639202582547874, 11, 385452736496671, 11, 0, 10⟩ }

private def tight_w20_2 : FastRevData :=
  { B := 303844183375179531, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 76203, u1d := 83, u1t := 26, u1u := 12, u1w := 26, u9d := 32, u9t := 10, u9u := 4, u9w := 10, u9a := 398, q1d := 166, q1t := 52, q1u := 24, q1w := 53, A1 := 38489, b00 := 76079070194400, b01 := 0, b02 := 70137657093504, b03 := 330183164643696, b04 := 0, c10 := 646704525638441, c11 := 93125840883394, c12 := 569706066319980, c13 := 2876851037710548, c14 := 111553335, m00 := 0, m01 := 304691020061, m02 := 1743325396778, m03 := 9959212779009, m04 := 203300, m10 := 304691020061, m11 := -59294623630062, m12 := 0, m13 := 58989932610002, m14 := 34, m20 := 1743325396778, m21 := 0, m22 := -139641616174798, m23 := 68949145389011, m24 := 146368, m30 := 9959212779009, m31 := 58989932610002, m32 := 68949145389011, m33 := -68949145389010, m34 := 1232144, m40 := 203300, m41 := 34, m42 := 146368, m43 := 1232144, m44 := 0, e0 := 156265756551974, e1 := 0, e2 := 215796927534222, e3 := 487942430806238, e4 := 25399418, EB := 9700254918897334, p0 := ⟨0, 83, 49457037050550, 61, 86472184499609, 51, 97042481856238, 44, 105475144687888, 40, 101679873304815, 36, 132895405581562, 34, 0, 32⟩, p1 := ⟨0, 26, 0, 19, 0, 16, 0, 14, 0, 12, 0, 11, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 242106970369202, 6, 43309935036507, 5, 0, 5, 164972792942243, 5, 0, 4⟩, p3 := ⟨0, 26, 371119881453859, 19, 347716260499260, 16, 365364731050316, 14, 475888407794170, 12, 639202582547874, 11, 385452736496671, 11, 0, 10⟩ }

private theorem hdata_w20_2 : mkFastRevData { moving_w20_2 with tight := false } = data_w20_2 := by decide +kernel

private theorem htight_w20_2 : mkFastRevData { moving_w20_2 with tight := true } = tight_w20_2 := by decide +kernel

private theorem guards_w20_2_ok : reverseGuardsBool moving_w20_2 = true := by decide +kernel

private theorem rev_w20_2_lo :
    checkBoxFuel data_w20_2 250941821931097325 23 0 data_w20_2.u1d 0 data_w20_2.u1t 0 (cutLevel moving_w20_2 - 1) 0 data_w20_2.u1w = true := by
  decide +kernel

private theorem rev_w20_2_hi :
    checkBoxFuel tight_w20_2 250941821931097325 23 0 tight_w20_2.u1d 0 tight_w20_2.u1t (cutLevel moving_w20_2) tight_w20_2.u1u 0 tight_w20_2.u1w = true := by
  decide +kernel

private theorem rev_w20_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w20_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w20_2 Xstar) Xstar ≤ 250941821931097325 :=
  reverse_check_cut (W := moving_w20_2) hdata_w20_2 htight_w20_2 rev_w20_2_lo rev_w20_2_hi hch hle

theorem price_w20 : AdaptiveCover win20 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (46, 14, 6, 14) at h₀
  change leCap4 (addCap4 s₁ m₁) (138, 44, 21, 44) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 85
  · left
    refine ⟨(46, 14, 6, 14), (138, 44, 21, 44), (46, 14, 6, 14), (85, 44, 21, 44),
      285253056863242987, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_0_ok, fun hch hle => rev_w20_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (46, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (138, 44, 21, 44)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 32
  · left
    refine ⟨(46, 14, 6, 14), (138, 44, 21, 44), (46, 14, 6, 14), (138, 32, 16, 32),
      285253056863242987, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_0_ok, fun hch hle => rev_w20_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (46, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (138, 44, 21, 44)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 94
  · right
    refine ⟨(52, 11, 5, 11), (52, 11, 5, 11), (0, 0, 0, 0), (94, 44, 21, 44),
      260567787628541871, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_1_ok, fun hch hle => rev_w20_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (52, 11, 5, 11)
      simp only [leCap4]; omega
    · change leCap4 m₁ (52, 11, 5, 11)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 33
  · right
    refine ⟨(52, 11, 5, 11), (52, 11, 5, 11), (0, 0, 0, 0), (138, 33, 16, 33),
      260567787628541871, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_1_ok, fun hch hle => rev_w20_1_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (52, 11, 5, 11)
      simp only [leCap4]; omega
    · change leCap4 m₁ (52, 11, 5, 11)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(43, 10, 5, 10), (43, 10, 5, 10), (0, 0, 0, 0), (138, 44, 21, 44),
    250941821931097325, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w20_2_ok, fun hch hle => rev_w20_2_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (43, 10, 5, 10)
    simp only [leCap4]; omega
  · change leCap4 m₁ (43, 10, 5, 10)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
