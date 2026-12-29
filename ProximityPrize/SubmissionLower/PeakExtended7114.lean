import ProximityPrize.SubmissionLower.PeakVariable7114
import ProximityPrize.SubmissionLower.PeakRowGroup0
import ProximityPrize.SubmissionLower.PeakRowGroup1
import ProximityPrize.SubmissionLower.PeakRowGroup2
import ProximityPrize.SubmissionLower.PeakRowGroup3
import ProximityPrize.SubmissionLower.PeakRowGroup4
import ProximityPrize.SubmissionLower.PeakRowGroup5
import ProximityPrize.SubmissionLower.PeakRowGroup6
import ProximityPrize.SubmissionLower.PeakRowGroup7
import ProximityPrize.SubmissionLower.PeakRowGroup8
import ProximityPrize.SubmissionLower.PeakRowGroup9
import ProximityPrize.SubmissionLower.PeakRowGroup10
import ProximityPrize.SubmissionLower.PeakRowGroup11
import ProximityPrize.SubmissionLower.PeakRowGroup12
import ProximityPrize.SubmissionLower.PeakExtendedSet0
import ProximityPrize.SubmissionLower.PeakOrdinary0
import ProximityPrize.SubmissionLower.PeakOrdinary6
import ProximityPrize.SubmissionLower.PeakOrdinary12
import ProximityPrize.SubmissionLower.PeakSlopes8x17
import ProximityPrize.SubmissionLower.PeakRevised7x7
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

namespace Peak7114Low
open Aster71.Tests Aster71.Swell Aster71.Bevel

/-- Possible degree and index pairs after the ordinary interpolation tests. -/
def Outstanding (b u : ℕ) : Prop :=
  (u = 5 ∧ b = 15) ∨
  (u = 6 ∧ 2 ≤ b ∧ b ≤ 17) ∨
  (u = 7 ∧ 8 ≤ b ∧ b ≤ 18)

theorem ordinary_split {b u : ℕ} (hc : core b u) :
    FlexiblePlanB b u ∨ Outstanding b u := by
  have hl := (bounds hc).2.2.1
  have hr := (bounds hc).2.2.2.1
  unfold core narrow at hc
  interval_cases u
  · have h₁ : 15 ≤ b := by omega
    have h₂ : b ≤ 20 := by omega
    interval_cases b
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inl (flexible_of_planB plan_ord5_16)
    · exact Or.inl (flexible_of_planB plan_ord5_17)
    · exact Or.inl (flexible_of_planB plan_ord5_18)
    · exact Or.inl (flexible_of_planB plan_ord5_19)
    · exact Or.inl (flexible_of_planB plan_ext_5_20)
  · have h₁ : 2 ≤ b := by omega
    have h₂ : b ≤ 22 := by omega
    interval_cases b
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inl plan_ord6_18
    · exact Or.inl (flexible_of_planB plan_ord6_19)
    · exact Or.inl (flexible_of_planB plan_ord6_20)
    · exact Or.inl (flexible_of_planB plan_ord6_21)
    · exact Or.inl (flexible_of_planB plan_ext_6_22)
  · have h₁ : 3 ≤ b := by omega
    have h₂ : b ≤ 24 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord7_3)
    · exact Or.inl (flexible_of_planB plan_ord7_4)
    · exact Or.inl (flexible_of_planB plan_ord7_5)
    · exact Or.inl (flexible_of_planB plan_ord7_6)
    · exact Or.inl plan_ord7_7
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inr (by unfold Outstanding; decide +kernel)
    · exact Or.inl plan_ord7_19
    · exact Or.inl (flexible_of_planB plan_ord7_20)
    · exact Or.inl (flexible_of_planB plan_ord7_21)
    · exact Or.inl (flexible_of_planB plan_ord7_22)
    · exact Or.inl (flexible_of_planB plan_ord7_23)
    · exact Or.inl (flexible_of_planB plan_ord7_24)
  · have h₁ : 3 ≤ b := by omega
    have h₂ : b ≤ 27 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord8_3)
    · exact Or.inl (flexible_of_planB plan_ord8_4)
    · exact Or.inl (flexible_of_planB plan_ord8_5)
    · exact Or.inl (flexible_of_planB plan_ord8_6)
    · exact Or.inl (flexible_of_planB plan_ord8_7)
    · exact Or.inl (flexible_of_planB plan_ord8_8)
    · exact Or.inl (flexible_of_planB plan_ord8_9)
    · exact Or.inl (flexible_of_planB plan_ord8_10)
    · exact Or.inl (flexible_of_planB plan_ord8_11)
    · exact Or.inl (flexible_of_planB plan_ord8_12)
    · exact Or.inl (flexible_of_planB plan_ord8_13)
    · exact Or.inl plan_ord8_14
    · exact Or.inl plan_ord8_15
    · exact Or.inl plan_ord8_16
    · exact Or.inl plan_ord8_17
    · exact Or.inl plan_ord8_18
    · exact Or.inl plan_ord8_19
    · exact Or.inl plan_ord8_20
    · exact Or.inl (flexible_of_planB plan_ord8_21)
    · exact Or.inl (flexible_of_planB plan_ord8_22)
    · exact Or.inl (flexible_of_planB plan_ord8_23)
    · exact Or.inl (flexible_of_planB plan_ord8_24)
    · exact Or.inl (flexible_of_planB plan_ord8_25)
    · exact Or.inl (flexible_of_planB plan_ord8_26)
    · exact Or.inl (flexible_of_planB plan_ext_8_27)
  · have h₁ : 3 ≤ b := by omega
    have h₂ : b ≤ 29 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord9_3)
    · exact Or.inl (flexible_of_planB plan_ord9_4)
    · exact Or.inl (flexible_of_planB plan_ord9_5)
    · exact Or.inl (flexible_of_planB plan_ord9_6)
    · exact Or.inl (flexible_of_planB plan_ord9_7)
    · exact Or.inl (flexible_of_planB plan_ord9_8)
    · exact Or.inl (flexible_of_planB plan_ord9_9)
    · exact Or.inl (flexible_of_planB plan_ord9_10)
    · exact Or.inl (flexible_of_planB plan_ord9_11)
    · exact Or.inl (flexible_of_planB plan_ord9_12)
    · exact Or.inl (flexible_of_planB plan_ord9_13)
    · exact Or.inl (flexible_of_planB plan_ord9_14)
    · exact Or.inl (flexible_of_planB plan_ord9_15)
    · exact Or.inl (flexible_of_planB plan_ord9_16)
    · exact Or.inl (flexible_of_planB plan_ord9_17)
    · exact Or.inl (flexible_of_planB plan_ord9_18)
    · exact Or.inl (flexible_of_planB plan_ord9_19)
    · exact Or.inl (flexible_of_planB plan_ord9_20)
    · exact Or.inl (flexible_of_planB plan_ord9_21)
    · exact Or.inl (flexible_of_planB plan_ord9_22)
    · exact Or.inl (flexible_of_planB plan_ord9_23)
    · exact Or.inl (flexible_of_planB plan_ord9_24)
    · exact Or.inl (flexible_of_planB plan_ord9_25)
    · exact Or.inl (flexible_of_planB plan_ord9_26)
    · exact Or.inl (flexible_of_planB plan_ord9_27)
    · exact Or.inl (flexible_of_planB plan_ord9_28)
    · exact Or.inl (flexible_of_planB plan_ext_9_29)
  · have h₁ : 4 ≤ b := by omega
    have h₂ : b ≤ 35 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord10_4)
    · exact Or.inl (flexible_of_planB plan_ord10_5)
    · exact Or.inl (flexible_of_planB plan_ord10_6)
    · exact Or.inl (flexible_of_planB plan_ord10_7)
    · exact Or.inl (flexible_of_planB plan_ord10_8)
    · exact Or.inl (flexible_of_planB plan_ord10_9)
    · exact Or.inl (flexible_of_planB plan_ord10_10)
    · exact Or.inl (flexible_of_planB plan_ord10_11)
    · exact Or.inl (flexible_of_planB plan_ord10_12)
    · exact Or.inl (flexible_of_planB plan_ord10_13)
    · exact Or.inl (flexible_of_planB plan_ord10_14)
    · exact Or.inl (flexible_of_planB plan_ord10_15)
    · exact Or.inl (flexible_of_planB plan_ord10_16)
    · exact Or.inl (flexible_of_planB plan_ord10_17)
    · exact Or.inl (flexible_of_planB plan_ord10_18)
    · exact Or.inl (flexible_of_planB plan_ord10_19)
    · exact Or.inl (flexible_of_planB plan_ord10_20)
    · exact Or.inl (flexible_of_planB plan_ord10_21)
    · exact Or.inl (flexible_of_planB plan_ord10_22)
    · exact Or.inl (flexible_of_planB plan_ord10_23)
    · exact Or.inl (flexible_of_planB plan_ord10_24)
    · exact Or.inl (flexible_of_planB plan_ord10_25)
    · exact Or.inl (flexible_of_planB plan_ord10_26)
    · exact Or.inl (flexible_of_planB plan_ext_10_27)
    · exact Or.inl (flexible_of_planB plan_ext_10_28)
    · exact Or.inl (flexible_of_planB plan_ext_10_29)
    · exact Or.inl (flexible_of_planB plan_ext_10_30)
    · exact Or.inl (flexible_of_planB plan_ext_10_31)
    · exact Or.inl (flexible_of_planB plan_ext_10_32)
    · exact Or.inl (flexible_of_planB plan_ext_10_33)
    · exact Or.inl (flexible_of_planB plan_ext_10_34)
    · exact Or.inl (flexible_of_planB plan_ext_10_35)
  · have h₁ : 4 ≤ b := by omega
    have h₂ : b ≤ 31 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ext_11_4)
    · exact Or.inl (flexible_of_planB plan_ext_11_5)
    · exact Or.inl (flexible_of_planB plan_ext_11_6)
    · exact Or.inl (flexible_of_planB plan_ord11_7)
    · exact Or.inl (flexible_of_planB plan_ord11_8)
    · exact Or.inl (flexible_of_planB plan_ord11_9)
    · exact Or.inl (flexible_of_planB plan_ord11_10)
    · exact Or.inl (flexible_of_planB plan_ord11_11)
    · exact Or.inl (flexible_of_planB plan_ord11_12)
    · exact Or.inl (flexible_of_planB plan_ord11_13)
    · exact Or.inl (flexible_of_planB plan_ord11_14)
    · exact Or.inl (flexible_of_planB plan_ext_11_15)
    · exact Or.inl (flexible_of_planB plan_ext_11_16)
    · exact Or.inl (flexible_of_planB plan_ext_11_17)
    · exact Or.inl (flexible_of_planB plan_ord11_18)
    · exact Or.inl (flexible_of_planB plan_ord11_19)
    · exact Or.inl (flexible_of_planB plan_ord11_20)
    · exact Or.inl (flexible_of_planB plan_ord11_21)
    · exact Or.inl (flexible_of_planB plan_ext_11_22)
    · exact Or.inl (flexible_of_planB plan_ext_11_23)
    · exact Or.inl (flexible_of_planB plan_ext_11_24)
    · exact Or.inl (flexible_of_planB plan_ext_11_25)
    · exact Or.inl (flexible_of_planB plan_ext_11_26)
    · exact Or.inl (flexible_of_planB plan_ext_11_27)
    · exact Or.inl (flexible_of_planB plan_ext_11_28)
    · exact Or.inl (flexible_of_planB plan_ext_11_29)
    · exact Or.inl (flexible_of_planB plan_ext_11_30)
    · exact Or.inl (flexible_of_planB plan_ext_11_31)
  · have h₁ : 12 ≤ b := by omega
    have h₂ : b ≤ 26 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ext_12_12)
    · exact Or.inl (flexible_of_planB plan_ext_12_13)
    · exact Or.inl (flexible_of_planB plan_ord12_14)
    · exact Or.inl (flexible_of_planB plan_ord12_15)
    · exact Or.inl (flexible_of_planB plan_ext_12_16)
    · exact Or.inl (flexible_of_planB plan_ext_12_17)
    · exact Or.inl (flexible_of_planB plan_ext_12_18)
    · exact Or.inl (flexible_of_planB plan_ext_12_19)
    · exact Or.inl (flexible_of_planB plan_ext_12_20)
    · exact Or.inl (flexible_of_planB plan_ext_12_21)
    · exact Or.inl (flexible_of_planB plan_ext_12_22)
    · exact Or.inl (flexible_of_planB plan_ext_12_23)
    · exact Or.inl (flexible_of_planB plan_ext_12_24)
    · exact Or.inl (flexible_of_planB plan_ext_12_25)
    · exact Or.inl (flexible_of_planB plan_ext_12_26)

end Peak7114Low
end
