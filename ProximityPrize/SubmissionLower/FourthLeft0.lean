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

theorem sum0 : subtotal capacity 0 = 2281847022280 ∧ subtotal (demand 136) 0 = 7653481 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2135873084352 ∧ subtotal (demand 136) 1 = 7285677 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 1993508798320 ∧ subtotal (demand 136) 2 = 6919651 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 1854856604456 ∧ subtotal (demand 136) 3 = 6555055 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 1720018943032 ∧ subtotal (demand 136) 4 = 6191661 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 1589098254320 ∧ subtotal (demand 136) 5 = 5829361 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1462196978592 ∧ subtotal (demand 136) 6 = 5468167 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1339417556120 ∧ subtotal (demand 136) 7 = 5108211 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
