import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 3011 through 3340. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win6)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w6_0 := movingWindow win6 (49, 14, 6, 14) (185, 60, 28, 60)

private theorem rows_w6_0 : common moving_w6_0 := by decide +kernel
private theorem price_w6_0_plain : checks moving_w6_0 .plain 243509376820475699 := by decide +kernel
private theorem price_w6_0_small : checks moving_w6_0 .small 243509376820475699 := by decide +kernel
private theorem price_w6_0_large : checks moving_w6_0 .large 243509376820475699 := by decide +kernel

private def moving_w6_1 := movingWindow win6 (49, 14, 6, 14) (164, 18, 9, 18)

private theorem rows_w6_1 : common moving_w6_1 := by decide +kernel
private theorem price_w6_1_plain : checks moving_w6_1 .plain 231508347976383550 := by decide +kernel
private theorem price_w6_1_small : checks moving_w6_1 .small 231508347976383550 := by decide +kernel
private theorem price_w6_1_large : checks moving_w6_1 .large 231508347976383550 := by decide +kernel

private def moving_w6_2 := movingWindow win6 (49, 14, 6, 14) (46, 18, 9, 18)

private theorem rows_w6_2 : common moving_w6_2 := by decide +kernel
private theorem price_w6_2_plain : checks moving_w6_2 .plain 226861936841896307 := by decide +kernel
private theorem price_w6_2_small : checks moving_w6_2 .small 226861936841896307 := by decide +kernel
private theorem price_w6_2_large : checks moving_w6_2 .large 226861936841896307 := by decide +kernel

private def moving_w6_3 := movingWindow (reuseWindow win6) (46, 7, 3, 7) (46, 7, 3, 7)

private theorem rows_w6_3 : common moving_w6_3 := by decide +kernel
private theorem price_w6_3_plain : checks moving_w6_3 .plain 216065428007632737 := by decide +kernel
private theorem price_w6_3_small : checks moving_w6_3 .small 216065428007632737 := by decide +kernel
private theorem price_w6_3_large : checks moving_w6_3 .large 216065428007632737 := by decide +kernel

private def moving_w6_4 := movingWindow (reuseWindow win6) (4, 4, 3, 7) (4, 4, 3, 7)

private theorem rows_w6_4 : common moving_w6_4 := by decide +kernel
private theorem price_w6_4_plain : checks moving_w6_4 .plain 214122922088675722 := by decide +kernel
private theorem price_w6_4_small : checks moving_w6_4 .small 214122922088675722 := by decide +kernel
private theorem price_w6_4_large : checks moving_w6_4 .large 214122922088675722 := by decide +kernel

theorem price_w6 : AdaptiveCover win6 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (49, 14, 6, 14) at h₀
  change leCap4 (addCap4 s₁ m₁) (185, 60, 28, 60) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 41
  · left
    refine ⟨(49, 14, 6, 14), (185, 60, 28, 60), (49, 14, 6, 14), (185, 41, 20, 41), 243509376820475699,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w6_0, price_w6_0_plain, price_w6_0_small, price_w6_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (49, 14, 6, 14)
      simp only [leCap4]; omega
    · change leCap4 m₁ (185, 60, 28, 60)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases part2 : s₁.1 ≤ 138
    · left
      refine ⟨(49, 14, 6, 14), (164, 18, 9, 18), (49, 14, 6, 14), (138, 60, 28, 60), 231508347976383550,
        ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
        rows_w6_1, price_w6_1_plain, price_w6_1_small, price_w6_1_large⟩
      · simp only [leCap4] <;> omega
      · simp only [leCap4] <;> omega
      · change leCap4 m₀ (49, 14, 6, 14)
        simp only [leCap4]; omega
      · change leCap4 m₁ (164, 18, 9, 18)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases part4 : s₁.2.2.2 ≤ 52
      · left
        refine ⟨(49, 14, 6, 14), (46, 18, 9, 18), (49, 14, 6, 14), (185, 52, 26, 52), 226861936841896307,
          ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
          rows_w6_2, price_w6_2_plain, price_w6_2_small, price_w6_2_large⟩
        · simp only [leCap4] <;> omega
        · simp only [leCap4] <;> omega
        · change leCap4 m₀ (49, 14, 6, 14)
          simp only [leCap4]; omega
        · change leCap4 m₁ (46, 18, 9, 18)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases part6 : s₁.1 ≤ 180
        · right
          refine ⟨(46, 7, 3, 7), (46, 7, 3, 7), (0, 0, 0, 0), (180, 60, 28, 60), 216065428007632737,
            ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
            rows_w6_3, price_w6_3_plain, price_w6_3_small, price_w6_3_large⟩
          · simp only [leCap4] <;> omega
          · simp only [leCap4] <;> omega
          · change leCap4 m₁ (46, 7, 3, 7)
            simp only [leCap4]; omega
          · change leCap4 m₁ (46, 7, 3, 7)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · right
          refine ⟨(4, 4, 3, 7), (4, 4, 3, 7), (0, 0, 0, 0), (185, 60, 28, 60), 214122922088675722,
            ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
            rows_w6_4, price_w6_4_plain, price_w6_4_small, price_w6_4_large⟩
          · simp only [leCap4] <;> omega
          · simp only [leCap4] <;> omega
          · change leCap4 m₁ (4, 4, 3, 7)
            simp only [leCap4]; omega
          · change leCap4 m₁ (4, 4, 3, 7)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
