import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 3341 through 3500. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w7_0 := movingWindow win7 (45, 13, 6, 13) (150, 49, 23, 49)

private theorem rows_w7_0 : common moving_w7_0 := by decide +kernel
private theorem price_w7_0_plain : checks moving_w7_0 .plain 258728315478405414 := by decide +kernel
private theorem price_w7_0_small : checks moving_w7_0 .small 258728315478405414 := by decide +kernel
private theorem price_w7_0_large : checks moving_w7_0 .large 258728315478405414 := by decide +kernel

private def moving_w7_1 := movingWindow win7 (45, 13, 6, 13) (133, 16, 8, 16)

private theorem rows_w7_1 : common moving_w7_1 := by decide +kernel
private theorem price_w7_1_plain : checks moving_w7_1 .plain 250116172520872819 := by decide +kernel
private theorem price_w7_1_small : checks moving_w7_1 .small 250116172520872819 := by decide +kernel
private theorem price_w7_1_large : checks moving_w7_1 .large 250116172520872819 := by decide +kernel

private def moving_w7_2 := movingWindow win7 (45, 13, 6, 13) (34, 16, 8, 16)

private theorem rows_w7_2 : common moving_w7_2 := by decide +kernel
private theorem price_w7_2_plain : checks moving_w7_2 .plain 247835240764424070 := by decide +kernel
private theorem price_w7_2_small : checks moving_w7_2 .small 247835240764424070 := by decide +kernel
private theorem price_w7_2_large : checks moving_w7_2 .large 247835240764424070 := by decide +kernel

private def moving_w7_3 := movingWindow (reuseWindow win7) (34, 5, 2, 5) (34, 5, 2, 5)

private theorem rows_w7_3 : common moving_w7_3 := by decide +kernel
private theorem price_w7_3_plain : checks moving_w7_3 .plain 241722202977748725 := by decide +kernel
private theorem price_w7_3_small : checks moving_w7_3 .small 241722202977748725 := by decide +kernel
private theorem price_w7_3_large : checks moving_w7_3 .large 241722202977748725 := by decide +kernel

theorem price_w7 : AdaptiveCover win7 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (45, 13, 6, 13) at h₀
  change leCap4 (addCap4 s₁ m₁) (150, 49, 23, 49) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 32
  · left
    refine ⟨(45, 13, 6, 13), (150, 49, 23, 49), (45, 13, 6, 13), (150, 32, 16, 32), 258728315478405414,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w7_0, price_w7_0_plain, price_w7_0_small, price_w7_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (45, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (150, 49, 23, 49)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases part2 : s₁.1 ≤ 115
    · left
      refine ⟨(45, 13, 6, 13), (133, 16, 8, 16), (45, 13, 6, 13), (115, 49, 23, 49), 250116172520872819,
        ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
        rows_w7_1, price_w7_1_plain, price_w7_1_small, price_w7_1_large⟩
      · simp only [leCap4] <;> omega
      · simp only [leCap4] <;> omega
      · change leCap4 m₀ (45, 13, 6, 13)
        simp only [leCap4]; omega
      · change leCap4 m₁ (133, 16, 8, 16)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases part4 : s₁.2.2.2 ≤ 43
      · left
        refine ⟨(45, 13, 6, 13), (34, 16, 8, 16), (45, 13, 6, 13), (150, 43, 21, 43), 247835240764424070,
          ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
          rows_w7_2, price_w7_2_plain, price_w7_2_small, price_w7_2_large⟩
        · simp only [leCap4] <;> omega
        · simp only [leCap4] <;> omega
        · change leCap4 m₀ (45, 13, 6, 13)
          simp only [leCap4]; omega
        · change leCap4 m₁ (34, 16, 8, 16)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · right
        refine ⟨(34, 5, 2, 5), (34, 5, 2, 5), (0, 0, 0, 0), (150, 49, 23, 49), 241722202977748725,
          ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
          rows_w7_3, price_w7_3_plain, price_w7_3_small, price_w7_3_large⟩
        · simp only [leCap4] <;> omega
        · simp only [leCap4] <;> omega
        · change leCap4 m₁ (34, 5, 2, 5)
          simp only [leCap4]; omega
        · change leCap4 m₁ (34, 5, 2, 5)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
