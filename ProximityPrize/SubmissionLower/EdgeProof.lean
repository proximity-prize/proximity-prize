import ProximityPrize.SubmissionLower.HingePulse
import ProximityPrize.SubmissionLower.Grid00
import ProximityPrize.SubmissionLower.EdgeTrial
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Aster71.Contact
open Tests Raw Biv

theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (247+b) (106+u) (primary.price u) ∧
    (GridCertificate 132078 b u (primary.price u) ∨
     ∃ n, edgeTry1212.r ≤ b ∧ edgeTry1212.t ≤ u ∧ Ahead b u (primary.price u) edgeTry1212.z ∧
       n + 247 + edgeTry1212.price (106-u) < target ∧ GridCertificate 132078 b u n) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · rw [show broad.limit 3 = 45 by decide +kernel] at h₄
    rw [show bottom7110 3 = 51 by decide +kernel] at h₅
    have hl : 46 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_46_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_48_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_49_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_50_3⟩
  · rw [show broad.limit 4 = 42 by decide +kernel] at h₄
    rw [show bottom7110 4 = 49 by decide +kernel] at h₅
    have hl : 43 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_43_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_46_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_48_4⟩
  · rw [show broad.limit 5 = 40 by decide +kernel] at h₄
    rw [show bottom7110 5 = 48 by decide +kernel] at h₅
    have hl : 41 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_41_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_43_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_46_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_5⟩
  · rw [show broad.limit 6 = 38 by decide +kernel] at h₄
    rw [show bottom7110 6 = 46 by decide +kernel] at h₅
    have hl : 39 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_39_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_41_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_43_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_6⟩
  · rw [show broad.limit 7 = 36 by decide +kernel] at h₄
    rw [show bottom7110 7 = 43 by decide +kernel] at h₅
    have hl : 37 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_37_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_39_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_41_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_7⟩
  · rw [show broad.limit 8 = 33 by decide +kernel] at h₄
    rw [show bottom7110 8 = 41 by decide +kernel] at h₅
    have hl : 34 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_34_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_36_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_37_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_39_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_8⟩
  · rw [show broad.limit 9 = 30 by decide +kernel] at h₄
    rw [show bottom7110 9 = 39 by decide +kernel] at h₅
    have hl : 31 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_31_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_32_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_33_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_34_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_36_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_37_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_9⟩
  · rw [show broad.limit 10 = 35 by decide +kernel] at h₄
    rw [show bottom7110 10 = 36 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 11 = 31 by decide +kernel] at h₄
    rw [show bottom7110 11 = 32 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 12 = 26 by decide +kernel] at h₄
    rw [show bottom7110 12 = 27 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 13 = 0 by decide +kernel] at h₄
    rw [show bottom7110 13 = 21 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_12_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_13_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_14_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_15_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_16_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_17_13⟩
    · exact ⟨by decide +kernel,Or.inr ⟨31486000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_18_13⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨34748000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_19_13⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨39403000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_20_13⟩⟩
  · rw [show broad.limit 14 = 0 by decide +kernel] at h₄
    rw [show bottom7110 14 = 14 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_12_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_13_14⟩
  · rw [show broad.limit 15 = 0 by decide +kernel] at h₄
    rw [show bottom7110 15 = 7 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_15⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_15⟩

theorem edge_small {b t : ℕ} (h : possible edgeTry1212 b t) :
    graphI b t (edgeTry1212.price t) true := by
  have hh : limits edgeTry1212 (fun e v => decide (graphI e v (edgeTry1212.price v) true)) = true := by
    decide +kernel
  exact of_decide_eq_true (limits_sound hh h)

end Aster71.Contact
end
