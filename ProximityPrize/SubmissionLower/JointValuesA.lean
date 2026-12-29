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

theorem sum0 : subtotal capacity 0 = 8498307698786 ∧ subtotal demand 0 = 28438356 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 6953623908734 ∧ subtotal demand 4 = 24473398 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 5528549703578 ∧ subtotal demand 8 = 20545096 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 4232183686198 ∧ subtotal demand 12 = 16654218 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 3073624459474 ∧ subtotal demand 16 = 12832252 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 2079699936604 ∧ subtotal demand 20 = 9227631 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 1266544440000 ∧ subtotal demand 24 = 5984778 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 644687232630 ∧ subtotal demand 28 = 3258279 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 := by decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
