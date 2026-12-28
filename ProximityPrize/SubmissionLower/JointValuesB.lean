import ProximityPrize.SubmissionLower.JointRamp
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 5106317538400 ∧ subtotal demand 1 = 17350911 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3770021857900 ∧ subtotal demand 6 = 13789171 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2815079707300 ∧ subtotal demand 10 = 10968861 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 2170772997600 ∧ subtotal demand 13 = 8883361 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1601358576600 ∧ subtotal demand 16 = 6890820 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 588558887600 ∧ subtotal demand 23 = 2861506 := by decide +kernel

end Aster71.Contact.JointSeed
end
