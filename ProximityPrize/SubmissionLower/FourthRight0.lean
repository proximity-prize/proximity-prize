import ProximityPrize.SubmissionLower.FourthRight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 2102562624080 ∧ subtotal (demand 136) 0 = 7181030 ∧ subtotal (demand 132) 0 = 6662193 ∧ subtotal (demand 131) 0 = 6535995 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum1 : subtotal capacity 1 = 1960279466544 ∧ subtotal (demand 136) 1 = 6813980 ∧ subtotal (demand 132) 1 = 6322002 ∧ subtotal (demand 131) 1 = 6202273 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum2 : subtotal capacity 2 = 1821762394152 ∧ subtotal (demand 136) 2 = 6448223 ∧ subtotal (demand 132) 2 = 5983484 ∧ subtotal (demand 131) 2 = 5870327 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum3 : subtotal capacity 3 = 1687113715136 ∧ subtotal (demand 136) 3 = 6083563 ∧ subtotal (demand 132) 3 = 5646339 ∧ subtotal (demand 131) 3 = 5539831 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum4 : subtotal capacity 4 = 1556435737728 ∧ subtotal (demand 136) 4 = 5719924 ∧ subtotal (demand 132) 4 = 5310387 ∧ subtotal (demand 131) 4 = 5210579 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum5 : subtotal capacity 5 = 1429830770160 ∧ subtotal (demand 136) 5 = 5357350 ∧ subtotal (demand 132) 5 = 4975568 ∧ subtotal (demand 131) 5 = 4882485 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum6 : subtotal capacity 6 = 1307401120664 ∧ subtotal (demand 136) 6 = 4996005 ∧ subtotal (demand 132) 6 = 4641942 ∧ subtotal (demand 131) 6 = 4555583 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel
theorem sum7 : subtotal capacity 7 = 1189249097472 ∧ subtotal (demand 136) 7 = 4636173 ∧ subtotal (demand 132) 7 = 4309689 ∧ subtotal (demand 131) 7 = 4230027 := by
  simp only [subtotal_cap_fast, subtotal_dem_fast]
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
