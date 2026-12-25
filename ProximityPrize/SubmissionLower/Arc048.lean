import ProximityPrize.SubmissionLower.Arc038
import ProximityPrize.SubmissionLower.Arc039
import ProximityPrize.SubmissionLower.Arc040
import ProximityPrize.SubmissionLower.Arc041
import ProximityPrize.SubmissionLower.Arc042
import ProximityPrize.SubmissionLower.Arc043
import ProximityPrize.SubmissionLower.Arc044
import ProximityPrize.SubmissionLower.Arc045
import ProximityPrize.SubmissionLower.Arc046
import ProximityPrize.SubmissionLower.Arc047
import ProximityPrize.SubmissionLower.GridPart10
import ProximityPrize.SubmissionLower.GridPart11
import ProximityPrize.SubmissionLower.GridPart12
import ProximityPrize.SubmissionLower.GridPart13
import ProximityPrize.SubmissionLower.GridPart14
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 10≤b ∧ b≤13) ∨
  (u=4 ∧ 5≤b ∧ b≤16) ∨
  (u=5 ∧ 2≤b ∧ b≤18) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤22) ∨
  (u=8 ∧ 3≤b ∧ b≤24) ∨
  (u=9 ∧ 3≤b ∧ b≤24) ∨
  (u=10 ∧ 15≤b ∧ b≤18)

theorem routes {b u : ℕ} (p : possible broad b u) (he : u ≤ 11) :
    garden b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 132005 b u (primary.price u) := by
  obtain ⟨hl,hu,hb,hx⟩ := p
  interval_cases u
  · have hx' : broad.limit 3 = 43 := by decide +kernel
    rw [hx'] at hx
    have hm : 1 ≤ b := by omega
    by_cases h₁ : b < 10
    · right;left; interval_cases b <;> decide +kernel
    by_cases h₂ : b ≤ 13
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box3_14
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
    · exact box3_31
    · exact box3_32
    · exact box3_33
    · exact box3_34
    · exact box3_35
    · exact box3_36
    · exact box3_37
    · exact box3_38
    · exact box3_39
    · exact box3_40
    · exact box3_41
    · exact box3_42
    · exact box3_43
  · have hx' : broad.limit 4 = 38 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₁ : b < 5
    · right;left; interval_cases b <;> decide +kernel
    by_cases h₂ : b ≤ 16
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box4_17
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30
    · exact box4_31
    · exact box4_32
    · exact box4_33
    · exact box4_34
    · exact box4_35
    · exact box4_36
    · exact box4_37
    · exact box4_38
  · have hx' : broad.limit 5 = 36 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₂ : b ≤ 18
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box5_19
    · exact box5_20
    · exact box5_21
    · exact box5_22
    · exact box5_23
    · exact box5_24
    · exact box5_25
    · exact box5_26
    · exact box5_27
    · exact box5_28
    · exact box5_29
    · exact box5_30
    · exact box5_31
    · exact box5_32
    · exact box5_33
    · exact box5_34
    · exact box5_35
    · exact box5_36
  · have hx' : broad.limit 6 = 33 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₂ : b ≤ 21
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box6_22
    · exact box6_23
    · exact box6_24
    · exact box6_25
    · exact box6_26
    · exact box6_27
    · exact box6_28
    · exact box6_29
    · exact box6_30
    · exact box6_31
    · exact box6_32
    · exact box6_33
  · have hx' : broad.limit 7 = 31 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases h₂ : b ≤ 22
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box7_23
    · exact box7_24
    · exact box7_25
    · exact box7_26
    · exact box7_27
    · exact box7_28
    · exact box7_29
    · exact box7_30
    · exact box7_31
  · have hx' : broad.limit 8 = 28 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases h₂ : b ≤ 24
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box8_25
    · exact box8_26
    · exact box8_27
    · exact box8_28
  · have hx' : broad.limit 9 = 24 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    left;unfold garden;omega
  · have hx' : broad.limit 10 = 18 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases h₂ : 15 ≤ b
    · left;unfold garden;omega
    right;right;interval_cases b
    · exact box10_4
    · exact box10_5
    · exact box10_6
    · exact box10_7
    · exact box10_8
    · exact box10_9
    · exact box10_10
    · exact box10_11
    · exact box10_12
    · exact box10_13
    · exact box10_14
  · have hx' : broad.limit 11 = 12 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    right;right;interval_cases b
    · exact box11_4
    · exact box11_5
    · exact box11_6
    · exact box11_7
    · exact box11_8
    · exact box11_9
    · exact box11_10
    · exact box11_11
    · exact box11_12
end Aster71.Tests
end
