import ProximityPrize.SubmissionLower.FourthLeft
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 2281909962780 ∧ subtotal (demand 136) 0 = 7653481 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2135931984622 ∧ subtotal (demand 136) 1 = 7285677 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 1993563770980 ∧ subtotal (demand 136) 2 = 6919651 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 1854907763206 ∧ subtotal (demand 136) 3 = 6555055 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 1720066402652 ∧ subtotal (demand 136) 4 = 6191661 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 1589142130670 ∧ subtotal (demand 136) 5 = 5829361 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1462237388612 ∧ subtotal (demand 136) 6 = 5468167 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1339454617830 ∧ subtotal (demand 136) 7 = 5108211 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
