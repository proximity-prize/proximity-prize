import ProximityPrize.SubmissionLower.Test963Grid00
import ProximityPrize.SubmissionLower.Test963Grid01
import ProximityPrize.SubmissionLower.Test963Grid02
import ProximityPrize.SubmissionLower.Test963Grid03
import ProximityPrize.SubmissionLower.Test963Grid04
import ProximityPrize.SubmissionLower.Test963Grid05
import ProximityPrize.SubmissionLower.Test963Grid06
import ProximityPrize.SubmissionLower.Test963Grid07
import ProximityPrize.SubmissionLower.Test963Grid08
import ProximityPrize.SubmissionLower.Test963Grid09
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 10≤b ∧ b≤14) ∨
  (u=4 ∧ 5≤b ∧ b≤16) ∨
  (u=5 ∧ 2≤b ∧ b≤19) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤24) ∨
  (u=8 ∧ 3≤b ∧ b≤26) ∨
  (u=9 ∧ 3≤b ∧ b≤28) ∨
  (u=10 ∧ 4≤b ∧ b≤26) ∨
  (u=11 ∧ 7≤b ∧ b≤21) ∨
  (u=12 ∧ 14≤b ∧ b≤15)

theorem routes {b u : ℕ} (p : possible broad b u) (he : u ≤ 12) :
    garden b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 132042 b u (primary.price u) := by
  obtain ⟨hl,hu,hb,hx⟩ := p
  interval_cases u
  · have hx' : broad.limit 3 = 45 := by decide +kernel
    rw [hx'] at hx
    have hm : 1 ≤ b := by omega
    by_cases h₁ : b < 10
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 10 ≤ b ∧ b ≤ 14
    · left;unfold garden;omega
    have hbl : 14 < b := by omega
    right;right;interval_cases b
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
    · exact box3_44
    · exact box3_45
  · have hx' : broad.limit 4 = 42 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₁ : b < 5
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 5 ≤ b ∧ b ≤ 16
    · left;unfold garden;omega
    have hbl : 16 < b := by omega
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
    · exact box4_39
    · exact box4_40
    · exact box4_41
    · exact box4_42
  · have hx' : broad.limit 5 = 40 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 19
    · left;unfold garden;omega
    have hbl : 19 < b := by omega
    right;right;interval_cases b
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
    · exact box5_37
    · exact box5_38
    · exact box5_39
    · exact box5_40
  · have hx' : broad.limit 6 = 38 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 21
    · left;unfold garden;omega
    have hbl : 21 < b := by omega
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
    · exact box6_34
    · exact box6_35
    · exact box6_36
    · exact box6_37
    · exact box6_38
  · have hx' : broad.limit 7 = 36 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 24
    · left;unfold garden;omega
    have hbl : 24 < b := by omega
    right;right;interval_cases b
    · exact box7_25
    · exact box7_26
    · exact box7_27
    · exact box7_28
    · exact box7_29
    · exact box7_30
    · exact box7_31
    · exact box7_32
    · exact box7_33
    · exact box7_34
    · exact box7_35
    · exact box7_36
  · have hx' : broad.limit 8 = 33 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 26
    · left;unfold garden;omega
    have hbl : 26 < b := by omega
    right;right;interval_cases b
    · exact box8_27
    · exact box8_28
    · exact box8_29
    · exact box8_30
    · exact box8_31
    · exact box8_32
    · exact box8_33
  · have hx' : broad.limit 9 = 30 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 28
    · left;unfold garden;omega
    have hbl : 28 < b := by omega
    right;right;interval_cases b
    · exact box9_29
    · exact box9_30
  · have hx' : broad.limit 10 = 26 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 4 ≤ b ∧ b ≤ 26
    · left;unfold garden;omega
    have hbl : 26 < b := by omega
    omega
  · have hx' : broad.limit 11 = 21 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 7 ≤ b ∧ b ≤ 21
    · left;unfold garden;omega
    have hbh : b < 7 := by omega
    right;right;interval_cases b
    · exact box11_4
    · exact box11_5
    · exact box11_6
  · have hx' : broad.limit 12 = 15 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 14 ≤ b ∧ b ≤ 15
    · left;unfold garden;omega
    have hbh : b < 14 := by omega
    right;right;interval_cases b
    · exact box12_4
    · exact box12_5
    · exact box12_6
    · exact box12_7
    · exact box12_8
    · exact box12_9
    · exact box12_10
    · exact box12_11
    · exact box12_12
    · exact box12_13
end Aster71.Tests
end
