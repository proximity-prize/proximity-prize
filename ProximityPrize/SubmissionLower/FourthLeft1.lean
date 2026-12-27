import ProximityPrize.SubmissionLower.FourthLeft
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1220862427176 ∧ subtotal (demand 136) 8 = 4749745 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1106634032032 ∧ subtotal (demand 136) 9 = 4393141 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 996834810960 ∧ subtotal (demand 136) 10 = 4038891 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 891567204232 ∧ subtotal (demand 136) 11 = 3687607 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 790933652120 ∧ subtotal (demand 136) 12 = 3340021 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 695036594896 ∧ subtotal (demand 136) 13 = 2996985 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 605487821720 ∧ subtotal (demand 136) 14 = 2666702 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 520900454704 ∧ subtotal (demand 136) 15 = 2343472 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
