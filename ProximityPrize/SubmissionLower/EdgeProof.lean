import ProximityPrize.SubmissionLower.HingePulse
import ProximityPrize.SubmissionLower.Grid00
import ProximityPrize.SubmissionLower.EdgeTrial
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section
namespace Aster71.Contact
open Layers Tests Raw Biv


private def EdgeGoal (b u : ℕ) : Prop :=
  Below b u (251+b) (109+u) (primary.price u) ∧
  (GridCertificate 132078 b u (primary.price u) ∨
   (∃ (W : Trial) (_ : W.Checked) (_ : ∀ {e v}, possible W e v → graphI e v (W.price v) true) (n : ℕ),
     W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
     n + 251 + W.price (109-u) < target ∧ GridCertificate 132078 b u n) ∨
   Swell.edgeCore b u)

private theorem edge_u3 {b : ℕ} (h₃ : 3 ≤ 3 * b) (h₄ : broad.limit 3 < b) (h₅ : b < bottom7110 3) : EdgeGoal b 3 := by
  unfold EdgeGoal
  rw [show broad.limit 3 = 45 by decide +kernel] at h₄
  rw [show bottom7110 3 = 51 by decide +kernel] at h₅
  have hl : 46 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_46_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_49_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_50_3⟩

private theorem edge_u4 {b : ℕ} (h₃ : 4 ≤ 3 * b) (h₄ : broad.limit 4 < b) (h₅ : b < bottom7110 4) : EdgeGoal b 4 := by
  unfold EdgeGoal
  rw [show broad.limit 4 = 42 by decide +kernel] at h₄
  rw [show bottom7110 4 = 50 by decide +kernel] at h₅
  have hl : 43 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_43_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_49_4⟩

private theorem edge_u5 {b : ℕ} (h₃ : 5 ≤ 3 * b) (h₄ : broad.limit 5 < b) (h₅ : b < bottom7110 5) : EdgeGoal b 5 := by
  unfold EdgeGoal
  rw [show broad.limit 5 = 40 by decide +kernel] at h₄
  rw [show bottom7110 5 = 49 by decide +kernel] at h₅
  have hl : 41 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_41_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_5⟩

private theorem edge_u6 {b : ℕ} (h₃ : 6 ≤ 3 * b) (h₄ : broad.limit 6 < b) (h₅ : b < bottom7110 6) : EdgeGoal b 6 := by
  unfold EdgeGoal
  rw [show broad.limit 6 = 38 by decide +kernel] at h₄
  rw [show bottom7110 6 = 47 by decide +kernel] at h₅
  have hl : 39 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_39_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_6⟩

private theorem edge_u7 {b : ℕ} (h₃ : 7 ≤ 3 * b) (h₄ : broad.limit 7 < b) (h₅ : b < bottom7110 7) : EdgeGoal b 7 := by
  unfold EdgeGoal
  rw [show broad.limit 7 = 36 by decide +kernel] at h₄
  rw [show bottom7110 7 = 45 by decide +kernel] at h₅
  have hl : 37 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_37_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_7⟩

private theorem edge_u8 {b : ℕ} (h₃ : 8 ≤ 3 * b) (h₄ : broad.limit 8 < b) (h₅ : b < bottom7110 8) : EdgeGoal b 8 := by
  unfold EdgeGoal
  rw [show broad.limit 8 = 33 by decide +kernel] at h₄
  rw [show bottom7110 8 = 42 by decide +kernel] at h₅
  have hl : 34 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_34_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_35_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_36_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_37_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_8⟩

private theorem edge_u9 {b : ℕ} (h₃ : 9 ≤ 3 * b) (h₄ : broad.limit 9 < b) (h₅ : b < bottom7110 9) : EdgeGoal b 9 := by
  unfold EdgeGoal
  rw [show broad.limit 9 = 30 by decide +kernel] at h₄
  rw [show bottom7110 9 = 40 by decide +kernel] at h₅
  have hl : 31 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_31_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_32_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_33_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_34_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_35_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_36_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_37_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_9⟩

private theorem edge_u10 {b : ℕ} (h₃ : 10 ≤ 3 * b) (h₄ : broad.limit 10 < b) (h₅ : b < bottom7110 10) : EdgeGoal b 10 := by
  unfold EdgeGoal
  rw [show broad.limit 10 = 35 by decide +kernel] at h₄
  rw [show bottom7110 10 = 37 by decide +kernel] at h₅
  have hl : 36 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_36_10⟩

private theorem edge_u11 {b : ℕ} (h₃ : 11 ≤ 3 * b) (h₄ : broad.limit 11 < b) (h₅ : b < bottom7110 11) : EdgeGoal b 11 := by
  unfold EdgeGoal
  rw [show broad.limit 11 = 31 by decide +kernel] at h₄
  rw [show bottom7110 11 = 34 by decide +kernel] at h₅
  have hl : 32 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry11, PassedgeTry11.valid, fun h => edge_small_11 h, 93400000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_32_11⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry11, PassedgeTry11.valid, fun h => edge_small_11 h, 93400000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_33_11⟩)⟩

private theorem edge_u12 {b : ℕ} (h₃ : 12 ≤ 3 * b) (h₄ : broad.limit 12 < b) (h₅ : b < bottom7110 12) : EdgeGoal b 12 := by
  unfold EdgeGoal
  rw [show broad.limit 12 = 26 by decide +kernel] at h₄
  rw [show bottom7110 12 = 29 by decide +kernel] at h₅
  have hl : 27 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩

private theorem edge_u13 {b : ℕ} (h₃ : 13 ≤ 3 * b) (h₄ : broad.limit 13 < b) (h₅ : b < bottom7110 13) : EdgeGoal b 13 := by
  unfold EdgeGoal
  rw [show broad.limit 13 = 0 by decide +kernel] at h₄
  rw [show bottom7110 13 = 24 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_11_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_12_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_13_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_14_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_15_13⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_16_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_17_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_18_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_19_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 60000000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_20_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry21_13, PassedgeTry21_13.valid, fun h => edge_small_21_13 h, 154200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_21_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry21_13, PassedgeTry21_13.valid, fun h => edge_small_21_13 h, 154200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_22_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry21_13, PassedgeTry21_13.valid, fun h => edge_small_21_13 h, 154200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_23_13⟩)⟩

private theorem edge_u14 {b : ℕ} (h₃ : 14 ≤ 3 * b) (h₄ : broad.limit 14 < b) (h₅ : b < bottom7110 14) : EdgeGoal b 14 := by
  unfold EdgeGoal
  rw [show broad.limit 14 = 0 by decide +kernel] at h₄
  rw [show bottom7110 14 = 17 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_11_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_12_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_13_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_14_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_15_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_16_14⟩

private theorem edge_u15 {b : ℕ} (h₃ : 15 ≤ 3 * b) (h₄ : broad.limit 15 < b) (h₅ : b < bottom7110 15) : EdgeGoal b 15 := by
  unfold EdgeGoal
  rw [show broad.limit 15 = 0 by decide +kernel] at h₄
  rw [show bottom7110 15 = 11 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_15⟩

theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (251+b) (109+u) (primary.price u) ∧
    (GridCertificate 132078 b u (primary.price u) ∨
     (∃ (W : Trial) (_ : W.Checked) (_ : ∀ {e v}, possible W e v → graphI e v (W.price v) true) (n : ℕ),
       W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
       n + 251 + W.price (109-u) < target ∧ GridCertificate 132078 b u n) ∨
     Swell.edgeCore b u) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · exact edge_u3 h₃ h₄ h₅
  · exact edge_u4 h₃ h₄ h₅
  · exact edge_u5 h₃ h₄ h₅
  · exact edge_u6 h₃ h₄ h₅
  · exact edge_u7 h₃ h₄ h₅
  · exact edge_u8 h₃ h₄ h₅
  · exact edge_u9 h₃ h₄ h₅
  · exact edge_u10 h₃ h₄ h₅
  · exact edge_u11 h₃ h₄ h₅
  · exact edge_u12 h₃ h₄ h₅
  · exact edge_u13 h₃ h₄ h₅
  · exact edge_u14 h₃ h₄ h₅
  · exact edge_u15 h₃ h₄ h₅
end Aster71.Contact
end
