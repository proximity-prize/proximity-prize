import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 2601 through 3010. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w5_0 := movingWindow win5 (53, 16, 7, 16) (181, 58, 27, 58)

private theorem rows_w5_0 : common moving_w5_0 := by decide +kernel
private theorem price_w5_0_plain : checks moving_w5_0 .plain 235605498878480387 := by decide +kernel
private theorem price_w5_0_small : checks moving_w5_0 .small 235605498878480387 := by decide +kernel
private theorem price_w5_0_large : checks moving_w5_0 .large 235605498878480387 := by decide +kernel

private def moving_w5_1 := movingWindow win5 (53, 16, 7, 16) (157, 10, 5, 10)

private theorem rows_w5_1 : common moving_w5_1 := by decide +kernel
private theorem price_w5_1_plain : checks moving_w5_1 .plain 225447011653050635 := by decide +kernel
private theorem price_w5_1_small : checks moving_w5_1 .small 225447011653050635 := by decide +kernel
private theorem price_w5_1_large : checks moving_w5_1 .large 225447011653050635 := by decide +kernel

private def moving_w5_2 := movingWindow (reuseWindow win5) (19, 10, 5, 10) (19, 10, 5, 10)

private theorem rows_w5_2 : common moving_w5_2 := by decide +kernel
private theorem price_w5_2_plain : checks moving_w5_2 .plain 219447441637017490 := by decide +kernel
private theorem price_w5_2_small : checks moving_w5_2 .small 219447441637017490 := by decide +kernel
private theorem price_w5_2_large : checks moving_w5_2 .large 219447441637017490 := by decide +kernel

theorem price_w5 : AdaptiveCover win5 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (53, 16, 7, 16) at h₀
  change leCap4 (addCap4 s₁ m₁) (181, 58, 27, 58) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 47
  · left
    refine ⟨(53, 16, 7, 16), (181, 58, 27, 58), (53, 16, 7, 16), (181, 47, 23, 47), 235605498878480387,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w5_0, price_w5_0_plain, price_w5_0_small, price_w5_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (53, 16, 7, 16)
      simp only [leCap4]; omega
    · change leCap4 m₁ (181, 58, 27, 58)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases part2 : s₁.1 ≤ 161
    · left
      refine ⟨(53, 16, 7, 16), (157, 10, 5, 10), (53, 16, 7, 16), (161, 58, 27, 58), 225447011653050635,
        ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
        rows_w5_1, price_w5_1_plain, price_w5_1_small, price_w5_1_large⟩
      · simp only [leCap4] <;> omega
      · simp only [leCap4] <;> omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (157, 10, 5, 10)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · right
      refine ⟨(19, 10, 5, 10), (19, 10, 5, 10), (0, 0, 0, 0), (181, 58, 27, 58), 219447441637017490,
        ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
        rows_w5_2, price_w5_2_plain, price_w5_2_small, price_w5_2_large⟩
      · simp only [leCap4] <;> omega
      · simp only [leCap4] <;> omega
      · change leCap4 m₁ (19, 10, 5, 10)
        simp only [leCap4]; omega
      · change leCap4 m₁ (19, 10, 5, 10)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
