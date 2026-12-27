import ProximityPrize.SubmissionLower.HingePulse
import ProximityPrize.SubmissionLower.EdgeGrid0
import ProximityPrize.SubmissionLower.EdgeGrid1
import ProximityPrize.SubmissionLower.EdgeGrid2
import ProximityPrize.SubmissionLower.EdgeTrial
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Aster71.Contact
open Tests Raw Biv
theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (229+b) (98+u) (primary.price u) ∧
    (GridCertificate 132050 b u (primary.price u) ∨
     (edgeTry.r ≤ b ∧ edgeTry.t ≤ u ∧ Ahead b u (primary.price u) edgeTry.z ∧
       millionBillion 135 + 229 + edgeTry.price (98-u) < target ∧
       GridCertificate 132050 b u (millionBillion 135))) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · rw [show broad.limit 3 = 45 by decide +kernel] at h₄
    rw [show bottom7110 3 = 46 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 4 = 42 by decide +kernel] at h₄
    rw [show bottom7110 4 = 45 by decide +kernel] at h₅
    have hl : 43 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_43_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_4⟩
  · rw [show broad.limit 5 = 40 by decide +kernel] at h₄
    rw [show bottom7110 5 = 43 by decide +kernel] at h₅
    have hl : 41 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_41_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_5⟩
  · rw [show broad.limit 6 = 38 by decide +kernel] at h₄
    rw [show bottom7110 6 = 41 by decide +kernel] at h₅
    have hl : 39 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_39_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_6⟩
  · rw [show broad.limit 7 = 36 by decide +kernel] at h₄
    rw [show bottom7110 7 = 39 by decide +kernel] at h₅
    have hl : 37 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_37_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_7⟩
  · rw [show broad.limit 8 = 33 by decide +kernel] at h₄
    rw [show bottom7110 8 = 36 by decide +kernel] at h₅
    have hl : 34 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_34_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_8⟩
  · rw [show broad.limit 9 = 30 by decide +kernel] at h₄
    rw [show bottom7110 9 = 33 by decide +kernel] at h₅
    have hl : 31 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_31_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_32_9⟩
  · rw [show broad.limit 10 = 26 by decide +kernel] at h₄
    rw [show bottom7110 10 = 30 by decide +kernel] at h₅
    have hl : 27 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_27_10⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_28_10⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_29_10⟩⟩
  · rw [show broad.limit 11 = 21 by decide +kernel] at h₄
    rw [show bottom7110 11 = 25 by decide +kernel] at h₅
    have hl : 22 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_22_11⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_23_11⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_24_11⟩⟩
  · rw [show broad.limit 12 = 15 by decide +kernel] at h₄
    rw [show bottom7110 12 = 19 by decide +kernel] at h₅
    have hl : 16 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_16_12⟩
    · exact ⟨by decide +kernel,Or.inl edge_17_12⟩
    · exact ⟨by decide +kernel,Or.inl edge_18_12⟩
  · rw [show broad.limit 13 = 0 by decide +kernel] at h₄
    rw [show bottom7110 13 = 12 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_13⟩

theorem edge_stop {b t : ℕ} (h : possible edgeTry b t) : False := by
  have hh : limits edgeTry (fun _ _ => false) = true := by decide +kernel
  exact Bool.false_ne_true (limits_sound hh h)
end Aster71.Contact
end
