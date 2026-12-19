import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 1771 through 2220. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win3)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w3_0 := movingWindow win3 (72, 22, 10, 22) (173, 56, 26, 56)

private theorem rows_w3_0 : common moving_w3_0 := by decide +kernel
private theorem price_w3_0_plain : checks moving_w3_0 .plain 222993607221911362 := by decide +kernel
private theorem price_w3_0_small : checks moving_w3_0 .small 222993607221911362 := by decide +kernel
private theorem price_w3_0_large : checks moving_w3_0 .large 222993607221911362 := by decide +kernel

theorem price_w3 : AdaptiveCover win3 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (72, 22, 10, 22) at h₀
  change leCap4 (addCap4 s₁ m₁) (173, 56, 26, 56) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  left
  refine ⟨(72, 22, 10, 22), (173, 56, 26, 56), (72, 22, 10, 22), (173, 56, 26, 56), 222993607221911362,
    ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
    rows_w3_0, price_w3_0_plain, price_w3_0_small, price_w3_0_large⟩
  · simp only [leCap4] <;> omega
  · simp only [leCap4] <;> omega
  · change leCap4 m₀ (72, 22, 10, 22)
    simp only [leCap4]; omega
  · change leCap4 m₁ (173, 56, 26, 56)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
