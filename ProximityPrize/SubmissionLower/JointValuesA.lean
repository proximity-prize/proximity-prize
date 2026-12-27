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

theorem sum0 : subtotal capacity 0 = 5391468562740 ∧ subtotal demand 0 = 18068966 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 3521494155880 ∧ subtotal demand 7 = 13081298 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 2593323301840 ∧ subtotal demand 11 = 10269856 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 2378506131080 ∧ subtotal demand 12 = 9574428 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 1265576715300 ∧ subtotal demand 18 = 5634636 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 830428063230 ∧ subtotal demand 21 = 3895191 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 386408439560 ∧ subtotal demand 25 = 1950504 := by decide +kernel

end Aster71.Contact.JointSeed
end
