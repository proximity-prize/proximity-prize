import ProximityPrize.SubmissionLower.Test963JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 4620398040545 ∧ subtotal demand 0 = 15471230 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 2977976365161 ∧ subtotal demand 7 = 11096517 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 2167481152431 ∧ subtotal demand 11 = 8634917 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1980640588371 ∧ subtotal demand 12 = 8026882 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 1014829356143 ∧ subtotal demand 18 = 4570213 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 644739052064 ∧ subtotal demand 21 = 3067531 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 275620697484 ∧ subtotal demand 25 = 1418946 := by decide +kernel

end Aster71.Contact.JointSeed
end
