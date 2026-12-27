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

theorem sum16 : subtotal capacity 16 = 442906445776 ∧ subtotal (demand 136) 16 = 2036057 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 370099150400 ∧ subtotal (demand 136) 17 = 1738728 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 304130854664 ∧ subtotal (demand 136) 18 = 1460824 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 243575951008 ∧ subtotal (demand 136) 19 = 1196574 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 190110068632 ∧ subtotal (demand 136) 20 = 955932 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 142291701840 ∧ subtotal (demand 136) 21 = 733093 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 101821264000 ∧ subtotal (demand 136) 22 = 538656 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 0 ∧ subtotal (demand 136) 23 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
