import ProximityPrize.SubmissionLower.JointRamp
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 5106458417040 ∧ subtotal demand 1 = 17350911 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3770126115190 ∧ subtotal demand 6 = 13789171 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2815157949090 ∧ subtotal demand 10 = 10968861 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 2170833696200 ∧ subtotal demand 13 = 8883361 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1601403722550 ∧ subtotal demand 16 = 6890820 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 588575914000 ∧ subtotal demand 23 = 2861506 := by decide +kernel

end Aster71.Contact.JointSeed
end
