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

theorem sum3 : subtotal capacity 3 = 6199734838500 ∧ subtotal demand 3 = 21590302 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 4906953293760 ∧ subtotal demand 7 = 18071086 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 3732898810236 ∧ subtotal demand 11 = 14584254 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 2686408574232 ∧ subtotal demand 15 = 11157582 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 1792826503074 ∧ subtotal demand 19 = 7929715 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 1067578695600 ∧ subtotal demand 23 = 5038552 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 520874171454 ∧ subtotal demand 27 = 2634023 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
