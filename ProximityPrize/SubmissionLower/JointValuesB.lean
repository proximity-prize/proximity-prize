import ProximityPrize.SubmissionLower.JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4369506072028 ∧ subtotal demand 1 = 14840777 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3195740382178 ∧ subtotal demand 6 = 11716872 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2360739818710 ∧ subtotal demand 10 = 9246500 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1800346516760 ∧ subtotal demand 13 = 7423177 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1304439720540 ∧ subtotal demand 16 = 5668335 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 441826408030 ∧ subtotal demand 23 = 2183727 := by decide +kernel

end Aster71.Contact.JointSeed
end
