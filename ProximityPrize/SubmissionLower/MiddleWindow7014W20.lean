import ProximityPrize.SubmissionLower.AdaptiveMiddle
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_00
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_01
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_02
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_03
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_04
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_05
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_06
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_07
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_08
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_09
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_10
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_11
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_12
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_13
import ProximityPrize.SubmissionLower.MiddleWindow7014W20_14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 128000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win20)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.20 cover separately
budgets static content and the remaining moving degrees. -/

theorem price_w20 : AdaptiveCover win20 274453460353445415 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (44, 12, 5, 12) at h₀
  change leCap4 (addCap4 s₁ m₁) (170, 55, 25, 55) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 42
  · left
    refine ⟨(44, 12, 5, 12), (170, 55, 25, 55), (44, 12, 5, 12), (42, 42, 25, 55),
      316042687225829615, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_0_ok, fun hch hle => rev_w20_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (170, 55, 25, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_1 : s₁.2.2.2 ≤ 16
  · left
    refine ⟨(44, 12, 5, 12), (127, 55, 25, 55), (44, 12, 5, 12), (170, 16, 8, 16),
      302397516518199090, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_1_ok, fun hch hle => rev_w20_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (127, 55, 25, 55)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_2 : s₁.1 ≤ 74
  · left
    refine ⟨(44, 12, 5, 12), (127, 38, 19, 38), (44, 12, 5, 12), (74, 55, 25, 55),
      276242126737590450, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_2_ok, fun hch hle => rev_w20_2_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (127, 38, 19, 38)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_3 : s₁.2.2.2 ≤ 30
  · left
    refine ⟨(44, 12, 5, 12), (95, 38, 19, 38), (44, 12, 5, 12), (170, 30, 15, 30),
      271218378734495730, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_3_ok, fun hch hle => rev_w20_3_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (95, 38, 19, 38)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_4 : s₁.1 ≤ 99
  · left
    refine ⟨(44, 12, 5, 12), (95, 24, 12, 24), (44, 12, 5, 12), (99, 55, 25, 55),
      256330718949755615, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_4_ok, fun hch hle => rev_w20_4_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (95, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_5 : s₁.2.2.2 ≤ 37
  · left
    refine ⟨(44, 12, 5, 12), (70, 24, 12, 24), (44, 12, 5, 12), (170, 37, 18, 37),
      255553140441645975, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_5_ok, fun hch hle => rev_w20_5_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (44, 12, 5, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (70, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_6 : s₁.2.2.2 ≤ 46
  · by_cases h_7 : s₁.1 ≤ 127
    · left
      refine ⟨(44, 12, 5, 12), (70, 17, 8, 17), (44, 12, 5, 12), (127, 46, 23, 46),
        252453760454707500, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w20_6_ok, fun hch hle => rev_w20_6_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (44, 12, 5, 12)
        simp only [leCap4]; omega
      · change leCap4 m₁ (70, 17, 8, 17)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    by_cases h_8 : s₁.1 ≤ 163
    · by_cases h_9 : s₁.2.2.2 ≤ 39
      · left
        refine ⟨(44, 12, 5, 12), (42, 17, 8, 17), (44, 12, 5, 12), (163, 39, 19, 39),
          251788386570142420, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w20_7_ok, fun hch hle => rev_w20_7_ok hch hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (44, 12, 5, 12)
          simp only [leCap4]; omega
        · change leCap4 m₁ (42, 17, 8, 17)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      by_cases h_10 : s₁.2.2.2 ≤ 43
      · by_cases h_11 : s₁.1 ≤ 141
        · left
          refine ⟨(44, 12, 5, 12), (42, 15, 7, 15), (44, 12, 5, 12), (141, 43, 21, 43),
            251284364947378500, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_8_ok, fun hch hle => rev_w20_8_ok hch hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (44, 12, 5, 12)
            simp only [leCap4]; omega
          · change leCap4 m₁ (42, 15, 7, 15)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        by_cases h_12 : s₁.1 ≤ 152
        · by_cases h_13 : s₁.2.2.2 ≤ 41
          · left
            refine ⟨(44, 12, 5, 12), (28, 15, 7, 15), (44, 12, 5, 12), (152, 41, 20, 41),
              250934284335908535, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_9_ok, fun hch hle => rev_w20_9_ok hch hle⟩
            · simp only [leCap4]; omega
            · simp only [leCap4]; omega
            · change leCap4 m₀ (44, 12, 5, 12)
              simp only [leCap4]; omega
            · change leCap4 m₁ (28, 15, 7, 15)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          by_cases h_14 : s₁.1 ≤ 149
          · by_cases h_15 : s₁.1 ≤ 148
            · by_cases h_16 : s₁.2.2.2 ≤ 42
              · by_cases h_17 : s₁.1 ≤ 146
                · left
                  refine ⟨(44, 12, 5, 12), (28, 13, 6, 13), (44, 12, 5, 12), (146, 42, 21, 42),
                    250873402230574875, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_10_ok, fun hch hle => rev_w20_10_ok hch hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (44, 12, 5, 12)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (28, 13, 6, 13)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                by_cases h_18 : s₁.1 ≤ 147
                · right
                  refine ⟨(23, 13, 6, 13), (23, 13, 6, 13), (0, 0, 0, 0), (147, 42, 21, 42),
                    250891667166020710, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_11_ok, fun hch hle => rev_w20_11_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (23, 13, 6, 13)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (23, 13, 6, 13)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                right
                refine ⟨(22, 13, 6, 13), (22, 13, 6, 13), (0, 0, 0, 0), (148, 42, 21, 42),
                  250663355107381535, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_12_ok, fun hch hle => rev_w20_12_ok hch hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (22, 13, 6, 13)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (22, 13, 6, 13)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              by_cases h_19 : s₁.1 ≤ 144
              · by_cases h_20 : s₁.1 ≤ 143
                · by_cases h_21 : s₁.1 ≤ 142
                  · by_cases h_22 : s₁.2.2.1 ≤ 20
                    · left
                      refine ⟨(44, 12, 5, 12), (28, 12, 6, 12), (44, 12, 5, 12), (142, 43, 20, 43),
                        250692492959779995, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                        by decide +kernel, guards_w20_13_ok, fun hch hle => rev_w20_13_ok hch hle⟩
                      · simp only [leCap4]; omega
                      · simp only [leCap4]; omega
                      · change leCap4 m₀ (44, 12, 5, 12)
                        simp only [leCap4]; omega
                      · change leCap4 m₁ (28, 12, 6, 12)
                        simp only [leCap4]; omega
                      · unfold Chamber4; decide
                      · unfold Chamber4; decide
                    right
                    refine ⟨(28, 12, 4, 12), (28, 12, 4, 12), (0, 0, 0, 0), (142, 43, 21, 43),
                      250855573300577915, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_14_ok, fun hch hle => rev_w20_14_ok hch hle⟩
                    · exact Koala7014.Bezout4Cap.leCap4_refl _
                    · simp only [leCap4]; omega
                    · change leCap4 m₁ (28, 12, 4, 12)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (28, 12, 4, 12)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(27, 12, 6, 12), (27, 12, 6, 12), (0, 0, 0, 0), (143, 43, 21, 43),
                    250699886142799870, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_15_ok, fun hch hle => rev_w20_15_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (27, 12, 6, 12)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (27, 12, 6, 12)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                right
                refine ⟨(26, 12, 6, 12), (26, 12, 6, 12), (0, 0, 0, 0), (144, 43, 21, 43),
                  250467660162333295, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_16_ok, fun hch hle => rev_w20_16_ok hch hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (26, 12, 6, 12)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (26, 12, 6, 12)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              right
              refine ⟨(25, 12, 6, 12), (25, 12, 6, 12), (0, 0, 0, 0), (148, 43, 21, 43),
                249632690428922645, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_17_ok, fun hch hle => rev_w20_17_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (25, 12, 6, 12)
                simp only [leCap4]; omega
              · change leCap4 m₁ (25, 12, 6, 12)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(21, 13, 6, 13), (21, 13, 6, 13), (0, 0, 0, 0), (149, 43, 21, 43),
              249366543673601590, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_18_ok, fun hch hle => rev_w20_18_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (21, 13, 6, 13)
              simp only [leCap4]; omega
            · change leCap4 m₁ (21, 13, 6, 13)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          right
          refine ⟨(20, 13, 6, 13), (20, 13, 6, 13), (0, 0, 0, 0), (152, 43, 21, 43),
            248727269964026615, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_19_ok, fun hch hle => rev_w20_19_ok hch hle⟩
          · exact Koala7014.Bezout4Cap.leCap4_refl _
          · simp only [leCap4]; omega
          · change leCap4 m₁ (20, 13, 6, 13)
            simp only [leCap4]; omega
          · change leCap4 m₁ (20, 13, 6, 13)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        by_cases h_23 : s₁.2.2.2 ≤ 41
        · by_cases h_24 : s₁.2.2.2 ≤ 40
          · by_cases h_25 : s₁.1 ≤ 158
            · left
              refine ⟨(44, 12, 5, 12), (17, 15, 7, 15), (44, 12, 5, 12), (158, 40, 20, 40),
                250679443459833570, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_20_ok, fun hch hle => rev_w20_20_ok hch hle⟩
              · simp only [leCap4]; omega
              · simp only [leCap4]; omega
              · change leCap4 m₀ (44, 12, 5, 12)
                simp only [leCap4]; omega
              · change leCap4 m₁ (17, 15, 7, 15)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            by_cases h_26 : s₁.1 ≤ 162
            · by_cases h_27 : s₀.2.2.2 ≤ 6
              · by_cases h_28 : s₁.1 ≤ 161
                · left
                  refine ⟨(44, 12, 5, 12), (11, 11, 7, 15), (44, 6, 3, 6), (161, 40, 20, 40),
                    250434025699171455, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_21_ok, fun hch hle => rev_w20_21_ok hch hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (44, 12, 5, 12)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (11, 11, 7, 15)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                by_cases h_29 : s₀.2.2.2 ≤ 3
                · by_cases h_30 : s₁.2.2.1 ≤ 19
                  · left
                    refine ⟨(44, 12, 5, 12), (8, 8, 7, 15), (44, 3, 1, 3), (162, 40, 19, 40),
                      250392494466475235, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_22_ok, fun hch hle => rev_w20_22_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 12, 5, 12)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (8, 8, 7, 15)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(8, 8, 5, 13), (8, 8, 5, 13), (0, 0, 0, 0), (162, 40, 20, 40),
                    249822584682056635, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_23_ok, fun hch hle => rev_w20_23_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (8, 8, 5, 13)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (8, 8, 5, 13)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                left
                refine ⟨(44, 8, 4, 8), (8, 8, 7, 15), (44, 6, 3, 6), (162, 40, 20, 40),
                  249907168742434595, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_24_ok, fun hch hle => rev_w20_24_ok hch hle⟩
                · simp only [leCap4]; omega
                · simp only [leCap4]; omega
                · change leCap4 m₀ (44, 8, 4, 8)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (8, 8, 7, 15)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              left
              refine ⟨(44, 5, 2, 5), (11, 11, 7, 15), (44, 12, 5, 12), (162, 40, 20, 40),
                249372049328388410, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_25_ok, fun hch hle => rev_w20_25_ok hch hle⟩
              · simp only [leCap4]; omega
              · simp only [leCap4]; omega
              · change leCap4 m₀ (44, 5, 2, 5)
                simp only [leCap4]; omega
              · change leCap4 m₁ (11, 11, 7, 15)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(7, 7, 7, 14), (7, 7, 7, 14), (0, 0, 0, 0), (163, 40, 20, 40),
              249628048296262550, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_26_ok, fun hch hle => rev_w20_26_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (7, 7, 7, 14)
              simp only [leCap4]; omega
            · change leCap4 m₁ (7, 7, 7, 14)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          by_cases h_31 : s₁.1 ≤ 155
          · right
            refine ⟨(17, 14, 7, 14), (17, 14, 7, 14), (0, 0, 0, 0), (155, 41, 20, 41),
              250313275489547030, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_27_ok, fun hch hle => rev_w20_27_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (17, 14, 7, 14)
              simp only [leCap4]; omega
            · change leCap4 m₁ (17, 14, 7, 14)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          right
          refine ⟨(14, 14, 7, 14), (14, 14, 7, 14), (0, 0, 0, 0), (163, 41, 20, 41),
            248724223531820720, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_28_ok, fun hch hle => rev_w20_28_ok hch hle⟩
          · exact Koala7014.Bezout4Cap.leCap4_refl _
          · simp only [leCap4]; omega
          · change leCap4 m₁ (14, 14, 7, 14)
            simp only [leCap4]; omega
          · change leCap4 m₁ (14, 14, 7, 14)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        right
        refine ⟨(17, 13, 6, 13), (17, 13, 6, 13), (0, 0, 0, 0), (163, 43, 21, 43),
          246407619580150070, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w20_29_ok, fun hch hle => rev_w20_29_ok hch hle⟩
        · exact Koala7014.Bezout4Cap.leCap4_refl _
        · simp only [leCap4]; omega
        · change leCap4 m₁ (17, 13, 6, 13)
          simp only [leCap4]; omega
        · change leCap4 m₁ (17, 13, 6, 13)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      by_cases h_32 : s₁.1 ≤ 148
      · by_cases h_33 : s₁.1 ≤ 143
        · by_cases h_34 : s₁.2.2.2 ≤ 45
          · by_cases h_35 : s₁.1 ≤ 132
            · left
              refine ⟨(44, 12, 5, 12), (42, 11, 5, 11), (44, 12, 5, 12), (132, 45, 22, 45),
                250834265920387635, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_30_ok, fun hch hle => rev_w20_30_ok hch hle⟩
              · simp only [leCap4]; omega
              · simp only [leCap4]; omega
              · change leCap4 m₀ (44, 12, 5, 12)
                simp only [leCap4]; omega
              · change leCap4 m₁ (42, 11, 5, 11)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            by_cases h_36 : s₁.1 ≤ 140
            · by_cases h_37 : s₁.1 ≤ 139
              · by_cases h_38 : s₁.2.2.2 ≤ 44
                · by_cases h_39 : s₁.1 ≤ 136
                  · left
                    refine ⟨(44, 12, 5, 12), (37, 11, 5, 11), (44, 12, 5, 12), (136, 44, 22, 44),
                      250869490313048790, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_31_ok, fun hch hle => rev_w20_31_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 12, 5, 12)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (37, 11, 5, 11)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  by_cases h_40 : s₁.1 ≤ 137
                  · by_cases h_41 : s₀.2.2.2 ≤ 6
                    · left
                      refine ⟨(44, 12, 5, 12), (33, 11, 5, 11), (44, 6, 3, 6), (137, 44, 22, 44),
                        251024742034428055, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                        by decide +kernel, guards_w20_32_ok, fun hch hle => rev_w20_32_ok hch hle⟩
                      · simp only [leCap4]; omega
                      · simp only [leCap4]; omega
                      · change leCap4 m₀ (44, 12, 5, 12)
                        simp only [leCap4]; omega
                      · change leCap4 m₁ (33, 11, 5, 11)
                        simp only [leCap4]; omega
                      · unfold Chamber4; decide
                      · unfold Chamber4; decide
                    left
                    refine ⟨(44, 5, 2, 5), (33, 11, 5, 11), (44, 12, 5, 12), (137, 44, 22, 44),
                      250136717725744375, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_33_ok, fun hch hle => rev_w20_33_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 5, 2, 5)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (33, 11, 5, 11)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(32, 11, 5, 11), (32, 11, 5, 11), (0, 0, 0, 0), (139, 44, 22, 44),
                    250518542324710280, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_34_ok, fun hch hle => rev_w20_34_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (32, 11, 5, 11)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (32, 11, 5, 11)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                by_cases h_42 : s₁.1 ≤ 135
                · by_cases h_43 : s₁.1 ≤ 133
                  · by_cases h_44 : s₀.2.2.2 ≤ 6
                    · left
                      refine ⟨(44, 12, 5, 12), (37, 10, 5, 10), (44, 6, 3, 6), (133, 45, 22, 45),
                        250903846281765735, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                        by decide +kernel, guards_w20_35_ok, fun hch hle => rev_w20_35_ok hch hle⟩
                      · simp only [leCap4]; omega
                      · simp only [leCap4]; omega
                      · change leCap4 m₀ (44, 12, 5, 12)
                        simp only [leCap4]; omega
                      · change leCap4 m₁ (37, 10, 5, 10)
                        simp only [leCap4]; omega
                      · unfold Chamber4; decide
                      · unfold Chamber4; decide
                    left
                    refine ⟨(44, 5, 2, 5), (37, 10, 5, 10), (44, 12, 5, 12), (133, 45, 22, 45),
                      250015821973082055, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_36_ok, fun hch hle => rev_w20_36_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 5, 2, 5)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (37, 10, 5, 10)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(36, 10, 5, 10), (36, 10, 5, 10), (0, 0, 0, 0), (135, 45, 22, 45),
                    250371988835298000, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_37_ok, fun hch hle => rev_w20_37_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (36, 10, 5, 10)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (36, 10, 5, 10)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                right
                refine ⟨(34, 10, 5, 10), (34, 10, 5, 10), (0, 0, 0, 0), (139, 45, 22, 45),
                  249448303584706160, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_38_ok, fun hch hle => rev_w20_38_ok hch hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (34, 10, 5, 10)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (34, 10, 5, 10)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              right
              refine ⟨(30, 11, 5, 11), (30, 11, 5, 11), (0, 0, 0, 0), (140, 45, 22, 45),
                249236951595202015, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_39_ok, fun hch hle => rev_w20_39_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (30, 11, 5, 11)
                simp only [leCap4]; omega
              · change leCap4 m₁ (30, 11, 5, 11)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(29, 11, 5, 11), (29, 11, 5, 11), (0, 0, 0, 0), (143, 45, 22, 45),
              248550710890645310, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_40_ok, fun hch hle => rev_w20_40_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (29, 11, 5, 11)
              simp only [leCap4]; omega
            · change leCap4 m₁ (29, 11, 5, 11)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          by_cases h_45 : s₁.1 ≤ 128
          · right
            refine ⟨(42, 9, 4, 9), (42, 9, 4, 9), (0, 0, 0, 0), (128, 46, 23, 46),
              250950380441888335, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_41_ok, fun hch hle => rev_w20_41_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (42, 9, 4, 9)
              simp only [leCap4]; omega
            · change leCap4 m₁ (42, 9, 4, 9)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          by_cases h_46 : s₁.1 ≤ 132
          · by_cases h_47 : s₁.1 ≤ 130
            · right
              refine ⟨(41, 9, 4, 9), (41, 9, 4, 9), (0, 0, 0, 0), (130, 46, 23, 46),
                250472882151598505, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_42_ok, fun hch hle => rev_w20_42_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (41, 9, 4, 9)
                simp only [leCap4]; omega
              · change leCap4 m₁ (41, 9, 4, 9)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(39, 9, 4, 9), (39, 9, 4, 9), (0, 0, 0, 0), (132, 46, 23, 46),
              249977988578931765, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_43_ok, fun hch hle => rev_w20_43_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (39, 9, 4, 9)
              simp only [leCap4]; omega
            · change leCap4 m₁ (39, 9, 4, 9)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          right
          refine ⟨(37, 9, 4, 9), (37, 9, 4, 9), (0, 0, 0, 0), (143, 46, 23, 46),
            247412631385504910, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_44_ok, fun hch hle => rev_w20_44_ok hch hle⟩
          · exact Koala7014.Bezout4Cap.leCap4_refl _
          · simp only [leCap4]; omega
          · change leCap4 m₁ (37, 9, 4, 9)
            simp only [leCap4]; omega
          · change leCap4 m₁ (37, 9, 4, 9)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        right
        refine ⟨(26, 11, 5, 11), (26, 11, 5, 11), (0, 0, 0, 0), (148, 46, 23, 46),
          246231931383089855, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w20_45_ok, fun hch hle => rev_w20_45_ok hch hle⟩
        · exact Koala7014.Bezout4Cap.leCap4_refl _
        · simp only [leCap4]; omega
        · change leCap4 m₁ (26, 11, 5, 11)
          simp only [leCap4]; omega
        · change leCap4 m₁ (26, 11, 5, 11)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      right
      refine ⟨(21, 11, 5, 11), (21, 11, 5, 11), (0, 0, 0, 0), (163, 46, 23, 46),
        242650694194171030, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w20_46_ok, fun hch hle => rev_w20_46_ok hch hle⟩
      · exact Koala7014.Bezout4Cap.leCap4_refl _
      · simp only [leCap4]; omega
      · change leCap4 m₁ (21, 11, 5, 11)
        simp only [leCap4]; omega
      · change leCap4 m₁ (21, 11, 5, 11)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    right
    refine ⟨(6, 6, 6, 12), (6, 6, 6, 12), (0, 0, 0, 0), (170, 46, 23, 46),
      240667206124379635, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_47_ok, fun hch hle => rev_w20_47_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (6, 6, 6, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (6, 6, 6, 12)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h_48 : s₁.1 ≤ 154
  · by_cases h_49 : s₁.1 ≤ 147
    · by_cases h_50 : s₁.2.2.2 ≤ 51
      · by_cases h_51 : s₁.1 ≤ 110
        · left
          refine ⟨(44, 12, 5, 12), (70, 8, 4, 8), (44, 12, 5, 12), (110, 51, 25, 51),
            251026922587265655, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_48_ok, fun hch hle => rev_w20_48_ok hch hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (44, 12, 5, 12)
            simp only [leCap4]; omega
          · change leCap4 m₁ (70, 8, 4, 8)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        by_cases h_52 : s₁.1 ≤ 137
        · by_cases h_53 : s₁.1 ≤ 133
          · by_cases h_54 : s₁.2.2.2 ≤ 49
            · by_cases h_55 : s₁.1 ≤ 116
              · left
                refine ⟨(44, 12, 5, 12), (59, 8, 4, 8), (44, 12, 5, 12), (116, 49, 24, 49),
                  250961254125795990, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_49_ok, fun hch hle => rev_w20_49_ok hch hle⟩
                · simp only [leCap4]; omega
                · simp only [leCap4]; omega
                · change leCap4 m₀ (44, 12, 5, 12)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (59, 8, 4, 8)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              by_cases h_56 : s₁.1 ≤ 129
              · by_cases h_57 : s₁.2.2.2 ≤ 48
                · by_cases h_58 : s₁.1 ≤ 120
                  · left
                    refine ⟨(44, 12, 5, 12), (53, 8, 4, 8), (44, 12, 5, 12), (120, 48, 24, 48),
                      250747292373720230, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_50_ok, fun hch hle => rev_w20_50_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 12, 5, 12)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (53, 8, 4, 8)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  by_cases h_59 : s₁.1 ≤ 126
                  · by_cases h_60 : s₁.2.2.2 ≤ 47
                    · by_cases h_61 : s₁.1 ≤ 124
                      · left
                        refine ⟨(44, 12, 5, 12), (49, 8, 4, 8), (44, 12, 5, 12), (124, 47, 23, 47),
                          250641180918785550, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                          by decide +kernel, guards_w20_51_ok, fun hch hle => rev_w20_51_ok hch hle⟩
                        · simp only [leCap4]; omega
                        · simp only [leCap4]; omega
                        · change leCap4 m₀ (44, 12, 5, 12)
                          simp only [leCap4]; omega
                        · change leCap4 m₁ (49, 8, 4, 8)
                          simp only [leCap4]; omega
                        · unfold Chamber4; decide
                        · unfold Chamber4; decide
                      right
                      refine ⟨(45, 8, 4, 8), (45, 8, 4, 8), (0, 0, 0, 0), (126, 47, 23, 47),
                        250418523196849065, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                        by decide +kernel, guards_w20_52_ok, fun hch hle => rev_w20_52_ok hch hle⟩
                      · exact Koala7014.Bezout4Cap.leCap4_refl _
                      · simp only [leCap4]; omega
                      · change leCap4 m₁ (45, 8, 4, 8)
                        simp only [leCap4]; omega
                      · change leCap4 m₁ (45, 8, 4, 8)
                        simp only [leCap4]; omega
                      · unfold Chamber4; decide
                      · unfold Chamber4; decide
                    by_cases h_62 : s₁.1 ≤ 122
                    · right
                      refine ⟨(49, 7, 3, 7), (49, 7, 3, 7), (0, 0, 0, 0), (122, 48, 24, 48),
                        250380254809090265, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                        by decide +kernel, guards_w20_53_ok, fun hch hle => rev_w20_53_ok hch hle⟩
                      · exact Koala7014.Bezout4Cap.leCap4_refl _
                      · simp only [leCap4]; omega
                      · change leCap4 m₁ (49, 7, 3, 7)
                        simp only [leCap4]; omega
                      · change leCap4 m₁ (49, 7, 3, 7)
                        simp only [leCap4]; omega
                      · unfold Chamber4; decide
                      · unfold Chamber4; decide
                    right
                    refine ⟨(47, 7, 3, 7), (47, 7, 3, 7), (0, 0, 0, 0), (126, 48, 24, 48),
                      249357416991221305, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_54_ok, fun hch hle => rev_w20_54_ok hch hle⟩
                    · exact Koala7014.Bezout4Cap.leCap4_refl _
                    · simp only [leCap4]; omega
                    · change leCap4 m₁ (47, 7, 3, 7)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (47, 7, 3, 7)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(43, 8, 4, 8), (43, 8, 4, 8), (0, 0, 0, 0), (129, 48, 24, 48),
                    248694659485242670, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_55_ok, fun hch hle => rev_w20_55_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (43, 8, 4, 8)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (43, 8, 4, 8)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                by_cases h_63 : s₁.1 ≤ 118
                · right
                  refine ⟨(53, 6, 3, 6), (53, 6, 3, 6), (0, 0, 0, 0), (118, 49, 24, 49),
                    250448097082297385, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_56_ok, fun hch hle => rev_w20_56_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (53, 6, 3, 6)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (53, 6, 3, 6)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                by_cases h_64 : s₁.1 ≤ 120
                · right
                  refine ⟨(51, 6, 3, 6), (51, 6, 3, 6), (0, 0, 0, 0), (120, 49, 24, 49),
                    249910585272700485, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_57_ok, fun hch hle => rev_w20_57_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (51, 6, 3, 6)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (51, 6, 3, 6)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                right
                refine ⟨(49, 6, 3, 6), (49, 6, 3, 6), (0, 0, 0, 0), (129, 49, 24, 49),
                  247546577775626590, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_58_ok, fun hch hle => rev_w20_58_ok hch hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (49, 6, 3, 6)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (49, 6, 3, 6)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              right
              refine ⟨(40, 8, 4, 8), (40, 8, 4, 8), (0, 0, 0, 0), (133, 49, 24, 49),
                246643766001561800, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_59_ok, fun hch hle => rev_w20_59_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (40, 8, 4, 8)
                simp only [leCap4]; omega
              · change leCap4 m₁ (40, 8, 4, 8)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            by_cases h_65 : s₁.1 ≤ 120
            · by_cases h_66 : s₁.1 ≤ 115
              · by_cases h_67 : s₁.2.2.2 ≤ 50
                · by_cases h_68 : s₁.1 ≤ 112
                  · left
                    refine ⟨(44, 12, 5, 12), (59, 5, 2, 5), (44, 12, 5, 12), (112, 50, 25, 50),
                      250954296586475910, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                      by decide +kernel, guards_w20_60_ok, fun hch hle => rev_w20_60_ok hch hle⟩
                    · simp only [leCap4]; omega
                    · simp only [leCap4]; omega
                    · change leCap4 m₀ (44, 12, 5, 12)
                      simp only [leCap4]; omega
                    · change leCap4 m₁ (59, 5, 2, 5)
                      simp only [leCap4]; omega
                    · unfold Chamber4; decide
                    · unfold Chamber4; decide
                  right
                  refine ⟨(57, 5, 2, 5), (57, 5, 2, 5), (0, 0, 0, 0), (115, 50, 25, 50),
                    250275885655881190, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w20_61_ok, fun hch hle => rev_w20_61_ok hch hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (57, 5, 2, 5)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (57, 5, 2, 5)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                right
                refine ⟨(59, 4, 2, 4), (59, 4, 2, 4), (0, 0, 0, 0), (115, 51, 25, 51),
                  249352636365519590, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_62_ok, fun hch hle => rev_w20_62_ok hch hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (59, 4, 2, 4)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (59, 4, 2, 4)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              right
              refine ⟨(54, 5, 2, 5), (54, 5, 2, 5), (0, 0, 0, 0), (120, 51, 25, 51),
                248009726556845295, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_63_ok, fun hch hle => rev_w20_63_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (54, 5, 2, 5)
                simp only [leCap4]; omega
              · change leCap4 m₁ (54, 5, 2, 5)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(49, 5, 2, 5), (49, 5, 2, 5), (0, 0, 0, 0), (133, 51, 25, 51),
              244308897934840550, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_64_ok, fun hch hle => rev_w20_64_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (49, 5, 2, 5)
              simp only [leCap4]; omega
            · change leCap4 m₁ (49, 5, 2, 5)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          right
          refine ⟨(36, 8, 4, 8), (36, 8, 4, 8), (0, 0, 0, 0), (137, 51, 25, 51),
            243380862763432240, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_65_ok, fun hch hle => rev_w20_65_ok hch hle⟩
          · exact Koala7014.Bezout4Cap.leCap4_refl _
          · simp only [leCap4]; omega
          · change leCap4 m₁ (36, 8, 4, 8)
            simp only [leCap4]; omega
          · change leCap4 m₁ (36, 8, 4, 8)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        right
        refine ⟨(32, 8, 4, 8), (32, 8, 4, 8), (0, 0, 0, 0), (147, 51, 25, 51),
          240498478250228200, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w20_66_ok, fun hch hle => rev_w20_66_ok hch hle⟩
        · exact Koala7014.Bezout4Cap.leCap4_refl _
        · simp only [leCap4]; omega
        · change leCap4 m₁ (32, 8, 4, 8)
          simp only [leCap4]; omega
        · change leCap4 m₁ (32, 8, 4, 8)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      by_cases h_69 : s₁.1 ≤ 123
      · by_cases h_70 : s₁.1 ≤ 113
        · by_cases h_71 : s₁.1 ≤ 109
          · by_cases h_72 : s₁.2.2.2 ≤ 53
            · by_cases h_73 : s₁.1 ≤ 105
              · left
                refine ⟨(44, 12, 5, 12), (70, 3, 1, 3), (44, 12, 5, 12), (105, 53, 25, 53),
                  250616396799663020, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w20_67_ok, fun hch hle => rev_w20_67_ok hch hle⟩
                · simp only [leCap4]; omega
                · simp only [leCap4]; omega
                · change leCap4 m₀ (44, 12, 5, 12)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (70, 3, 1, 3)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              right
              refine ⟨(64, 3, 1, 3), (64, 3, 1, 3), (0, 0, 0, 0), (109, 53, 25, 53),
                249447876527261720, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w20_68_ok, fun hch hle => rev_w20_68_ok hch hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (64, 3, 1, 3)
                simp only [leCap4]; omega
              · change leCap4 m₁ (64, 3, 1, 3)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            right
            refine ⟨(70, 1, 0, 1), (70, 1, 0, 1), (0, 0, 0, 0), (109, 55, 25, 55),
              247871438627797760, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w20_69_ok, fun hch hle => rev_w20_69_ok hch hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (70, 1, 0, 1)
              simp only [leCap4]; omega
            · change leCap4 m₁ (70, 1, 0, 1)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          right
          refine ⟨(60, 3, 1, 3), (60, 3, 1, 3), (0, 0, 0, 0), (113, 55, 25, 55),
            246668559381695680, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w20_70_ok, fun hch hle => rev_w20_70_ok hch hle⟩
          · exact Koala7014.Bezout4Cap.leCap4_refl _
          · simp only [leCap4]; omega
          · change leCap4 m₁ (60, 3, 1, 3)
            simp only [leCap4]; omega
          · change leCap4 m₁ (60, 3, 1, 3)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        right
        refine ⟨(56, 3, 1, 3), (56, 3, 1, 3), (0, 0, 0, 0), (123, 55, 25, 55),
          243400001768104600, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w20_71_ok, fun hch hle => rev_w20_71_ok hch hle⟩
        · exact Koala7014.Bezout4Cap.leCap4_refl _
        · simp only [leCap4]; omega
        · change leCap4 m₁ (56, 3, 1, 3)
          simp only [leCap4]; omega
        · change leCap4 m₁ (56, 3, 1, 3)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      right
      refine ⟨(46, 3, 1, 3), (46, 3, 1, 3), (0, 0, 0, 0), (147, 55, 25, 55),
        235554767318730400, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w20_72_ok, fun hch hle => rev_w20_72_ok hch hle⟩
      · exact Koala7014.Bezout4Cap.leCap4_refl _
      · simp only [leCap4]; omega
      · change leCap4 m₁ (46, 3, 1, 3)
        simp only [leCap4]; omega
      · change leCap4 m₁ (46, 3, 1, 3)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    right
    refine ⟨(22, 8, 4, 8), (22, 8, 4, 8), (0, 0, 0, 0), (154, 55, 25, 55),
      233444727952177715, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w20_73_ok, fun hch hle => rev_w20_73_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (22, 8, 4, 8)
      simp only [leCap4]; omega
    · change leCap4 m₁ (22, 8, 4, 8)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(15, 8, 4, 8), (15, 8, 4, 8), (0, 0, 0, 0), (170, 55, 25, 55),
    228128755382616745, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w20_74_ok, fun hch hle => rev_w20_74_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (15, 8, 4, 8)
    simp only [leCap4]; omega
  · change leCap4 m₁ (15, 8, 4, 8)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
