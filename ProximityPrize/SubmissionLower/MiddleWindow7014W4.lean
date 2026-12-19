import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 2221 through 2600. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win4)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w4_0 := movingWindow win4 (60, 18, 8, 18) (178, 58, 26, 58)

private theorem rows_w4_0 : common moving_w4_0 := by decide +kernel
private theorem price_w4_0_plain : checks moving_w4_0 .plain 222417390011809477 := by decide +kernel
private theorem price_w4_0_small : checks moving_w4_0 .small 222417390011809477 := by decide +kernel
private theorem price_w4_0_large : checks moving_w4_0 .large 222417390011809477 := by decide +kernel

private def moving_w4_1 := movingWindow win4 (60, 18, 8, 18) (149, 1, 0, 1)

private theorem rows_w4_1 : common moving_w4_1 := by decide +kernel
private theorem price_w4_1_plain : checks moving_w4_1 .plain 219429276944285893 := by decide +kernel
private theorem price_w4_1_small : checks moving_w4_1 .small 219429276944285893 := by decide +kernel
private theorem price_w4_1_large : checks moving_w4_1 .large 219429276944285893 := by decide +kernel

theorem price_w4 : AdaptiveCover win4 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (60, 18, 8, 18) at h₀
  change leCap4 (addCap4 s₁ m₁) (178, 58, 26, 58) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 56
  · left
    refine ⟨(60, 18, 8, 18), (178, 58, 26, 58), (60, 18, 8, 18), (178, 56, 26, 56), 222417390011809477,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w4_0, price_w4_0_plain, price_w4_0_small, price_w4_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (178, 58, 26, 58)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · left
    refine ⟨(60, 18, 8, 18), (149, 1, 0, 1), (60, 18, 8, 18), (178, 58, 26, 58), 219429276944285893,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w4_1, price_w4_1_plain, price_w4_1_small, price_w4_1_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (149, 1, 0, 1)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
