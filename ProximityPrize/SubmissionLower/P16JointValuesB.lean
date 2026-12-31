import ProximityPrize.SubmissionLower.P16JointBridge

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 14343282398500 ∧ subtotal demand 1 = 48591025 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 11444884273775 ∧ subtotal demand 6 = 41030385 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 9307418655445 ∧ subtotal demand 10 = 35027197 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 7816927428430 ∧ subtotal demand 13 = 30554521 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 6424063601200 ∧ subtotal demand 16 = 26106085 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 3574686755955 ∧ subtotal demand 23 = 15951997 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 2226123835455 ∧ subtotal demand 27 = 10497093 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 1922398272800 ∧ subtotal demand 28 = 9192256 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 393600896320 ∧ subtotal demand 34 = 2049297 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 189343045015 ∧ subtotal demand 35 = 1000177 := by decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by decide +kernel
theorem sum37 : subtotal capacity 37 = 0 ∧ subtotal demand 37 = 0 := by decide +kernel
theorem sum38 : subtotal capacity 38 = 0 ∧ subtotal demand 38 = 0 := by decide +kernel
theorem sum39 : subtotal capacity 39 = 0 ∧ subtotal demand 39 = 0 := by decide +kernel
theorem sum40 : subtotal capacity 40 = 0 ∧ subtotal demand 40 = 0 := by decide +kernel

end Pine71.Contact.JointSeed
end
