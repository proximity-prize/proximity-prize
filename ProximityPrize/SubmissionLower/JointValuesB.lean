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

theorem sum1 : subtotal capacity 1 = 4369733699250 ∧ subtotal demand 1 = 14840777 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3195906562980 ∧ subtotal demand 6 = 11716872 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2360861645730 ∧ subtotal demand 10 = 9246500 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1800438461260 ∧ subtotal demand 13 = 7423177 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1304505318040 ∧ subtotal demand 16 = 5668335 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 441847424130 ∧ subtotal demand 23 = 2183727 := by decide +kernel

end Aster71.Contact.JointSeed
end
