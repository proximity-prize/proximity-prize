import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 976 through 1340. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w1_0 := movingWindow win1 (103, 33, 15, 33) (208, 67, 32, 67)

private theorem rows_w1_0 : common moving_w1_0 := by decide +kernel
private theorem price_w1_0_plain : checks moving_w1_0 .plain 190838261090051498 := by decide +kernel
private theorem price_w1_0_small : checks moving_w1_0 .small 190838261090051498 := by decide +kernel
private theorem price_w1_0_large : checks moving_w1_0 .large 190838261090051498 := by decide +kernel

private def moving_w1_1 := movingWindow (reuseWindow win1) (176, 3, 1, 3) (176, 3, 1, 3)

private theorem rows_w1_1 : common moving_w1_1 := by decide +kernel
private theorem price_w1_1_plain : checks moving_w1_1 .plain 192101891666127697 := by decide +kernel
private theorem price_w1_1_small : checks moving_w1_1 .small 192101891666127697 := by decide +kernel
private theorem price_w1_1_large : checks moving_w1_1 .large 192101891666127697 := by decide +kernel

theorem price_w1 : AdaptiveCover win1 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (103, 33, 15, 33) at h₀
  change leCap4 (addCap4 s₁ m₁) (208, 67, 32, 67) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 63
  · left
    refine ⟨(103, 33, 15, 33), (208, 67, 32, 67), (103, 33, 15, 33), (208, 63, 31, 63), 190838261090051498,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w1_0, price_w1_0_plain, price_w1_0_small, price_w1_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (103, 33, 15, 33)
      simp only [leCap4]; omega
    · change leCap4 m₁ (208, 67, 32, 67)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · right
    refine ⟨(176, 3, 1, 3), (176, 3, 1, 3), (0, 0, 0, 0), (208, 67, 32, 67), 192101891666127697,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w1_1, price_w1_1_plain, price_w1_1_small, price_w1_1_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₁ (176, 3, 1, 3)
      simp only [leCap4]; omega
    · change leCap4 m₁ (176, 3, 1, 3)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
