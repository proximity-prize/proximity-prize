import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 1341 through 1770. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win2)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w2_0 := movingWindow win2 (88, 28, 13, 28) (191, 62, 28, 62)

private theorem rows_w2_0 : common moving_w2_0 := by decide +kernel
private theorem price_w2_0_plain : checks moving_w2_0 .plain 203717816263597562 := by decide +kernel
private theorem price_w2_0_small : checks moving_w2_0 .small 203717816263597562 := by decide +kernel
private theorem price_w2_0_large : checks moving_w2_0 .large 203717816263597562 := by decide +kernel

theorem price_w2 : AdaptiveCover win2 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (88, 28, 13, 28) at h₀
  change leCap4 (addCap4 s₁ m₁) (191, 62, 28, 62) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  left
  refine ⟨(88, 28, 13, 28), (191, 62, 28, 62), (88, 28, 13, 28), (191, 62, 28, 62), 203717816263597562,
    ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
    rows_w2_0, price_w2_0_plain, price_w2_0_small, price_w2_0_large⟩
  · simp only [leCap4] <;> omega
  · simp only [leCap4] <;> omega
  · change leCap4 m₀ (88, 28, 13, 28)
    simp only [leCap4]; omega
  · change leCap4 m₁ (191, 62, 28, 62)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
