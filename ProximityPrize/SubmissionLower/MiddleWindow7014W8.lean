import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000

/-! Adaptive cover for overheads 3501 through 3623. -/

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win8)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4)
open Koala7014.ReverseCheck

private def moving_w8_0 := movingWindow win8 (45, 13, 6, 13) (151, 48, 23, 48)

private theorem rows_w8_0 : common moving_w8_0 := by decide +kernel
private theorem price_w8_0_plain : checks moving_w8_0 .plain 261155110701223867 := by decide +kernel
private theorem price_w8_0_small : checks moving_w8_0 .small 261155110701223867 := by decide +kernel
private theorem price_w8_0_large : checks moving_w8_0 .large 261155110701223867 := by decide +kernel

private def moving_w8_1 := movingWindow win8 (45, 13, 6, 13) (136, 18, 9, 18)

private theorem rows_w8_1 : common moving_w8_1 := by decide +kernel
private theorem price_w8_1_plain : checks moving_w8_1 .plain 253857435086377627 := by decide +kernel
private theorem price_w8_1_small : checks moving_w8_1 .small 253857435086377627 := by decide +kernel
private theorem price_w8_1_large : checks moving_w8_1 .large 253857435086377627 := by decide +kernel

private def moving_w8_2 := movingWindow win8 (45, 13, 6, 13) (47, 18, 9, 18)

private theorem rows_w8_2 : common moving_w8_2 := by decide +kernel
private theorem price_w8_2_plain : checks moving_w8_2 .plain 251878432209928267 := by decide +kernel
private theorem price_w8_2_small : checks moving_w8_2 .small 251878432209928267 := by decide +kernel
private theorem price_w8_2_large : checks moving_w8_2 .large 251878432209928267 := by decide +kernel

private def moving_w8_3 := movingWindow (reuseWindow win8) (47, 8, 4, 8) (47, 8, 4, 8)

private theorem rows_w8_3 : common moving_w8_3 := by decide +kernel
private theorem price_w8_3_plain : checks moving_w8_3 .plain 247801575061460437 := by decide +kernel
private theorem price_w8_3_small : checks moving_w8_3 .small 247801575061460437 := by decide +kernel
private theorem price_w8_3_large : checks moving_w8_3 .large 247801575061460437 := by decide +kernel

private def moving_w8_4 := movingWindow (reuseWindow win8) (20, 8, 4, 8) (20, 8, 4, 8)

private theorem rows_w8_4 : common moving_w8_4 := by decide +kernel
private theorem price_w8_4_plain : checks moving_w8_4 .plain 242543843702034682 := by decide +kernel
private theorem price_w8_4_small : checks moving_w8_4 .small 242543843702034682 := by decide +kernel
private theorem price_w8_4_large : checks moving_w8_4 .large 242543843702034682 := by decide +kernel

theorem price_w8 : AdaptiveCover win8 274340592451193937 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (45, 13, 6, 13) at h₀
  change leCap4 (addCap4 s₁ m₁) (151, 48, 23, 48) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases part0 : s₁.2.2.2 ≤ 29
  · left
    refine ⟨(45, 13, 6, 13), (151, 48, 23, 48), (45, 13, 6, 13), (151, 29, 14, 29), 261155110701223867,
      ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
      rows_w8_0, price_w8_0_plain, price_w8_0_small, price_w8_0_large⟩
    · simp only [leCap4] <;> omega
    · simp only [leCap4] <;> omega
    · change leCap4 m₀ (45, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (151, 48, 23, 48)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases part2 : s₁.1 ≤ 103
    · left
      refine ⟨(45, 13, 6, 13), (136, 18, 9, 18), (45, 13, 6, 13), (103, 48, 23, 48), 253857435086377627,
        ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
        rows_w8_1, price_w8_1_plain, price_w8_1_small, price_w8_1_large⟩
      · simp only [leCap4] <;> omega
      · simp only [leCap4] <;> omega
      · change leCap4 m₀ (45, 13, 6, 13)
        simp only [leCap4]; omega
      · change leCap4 m₁ (136, 18, 9, 18)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases part4 : s₁.2.2.2 ≤ 39
      · left
        refine ⟨(45, 13, 6, 13), (47, 18, 9, 18), (45, 13, 6, 13), (151, 39, 19, 39), 251878432209928267,
          ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
          rows_w8_2, price_w8_2_plain, price_w8_2_small, price_w8_2_large⟩
        · simp only [leCap4] <;> omega
        · simp only [leCap4] <;> omega
        · change leCap4 m₀ (45, 13, 6, 13)
          simp only [leCap4]; omega
        · change leCap4 m₁ (47, 18, 9, 18)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases part6 : s₁.1 ≤ 130
        · right
          refine ⟨(47, 8, 4, 8), (47, 8, 4, 8), (0, 0, 0, 0), (130, 48, 23, 48), 247801575061460437,
            ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
            rows_w8_3, price_w8_3_plain, price_w8_3_small, price_w8_3_large⟩
          · simp only [leCap4] <;> omega
          · simp only [leCap4] <;> omega
          · change leCap4 m₁ (47, 8, 4, 8)
            simp only [leCap4]; omega
          · change leCap4 m₁ (47, 8, 4, 8)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · right
          refine ⟨(20, 8, 4, 8), (20, 8, 4, 8), (0, 0, 0, 0), (151, 48, 23, 48), 242543843702034682,
            ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
            rows_w8_4, price_w8_4_plain, price_w8_4_small, price_w8_4_large⟩
          · simp only [leCap4] <;> omega
          · simp only [leCap4] <;> omega
          · change leCap4 m₁ (20, 8, 4, 8)
            simp only [leCap4]; omega
          · change leCap4 m₁ (20, 8, 4, 8)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
