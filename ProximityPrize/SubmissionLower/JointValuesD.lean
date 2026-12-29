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

theorem sum3 : subtotal capacity 3 = 7328936871838 ∧ subtotal demand 3 = 25460556 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 5873107276438 ∧ subtotal demand 7 = 21524218 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 4543711218094 ∧ subtotal demand 11 = 17622232 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 3349847299686 ∧ subtotal demand 15 = 13778406 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 2312377744180 ∧ subtotal demand 19 = 10103598 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 1453063018638 ∧ subtotal demand 23 = 6757402 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 782393171840 ∧ subtotal demand 27 = 3885576 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
