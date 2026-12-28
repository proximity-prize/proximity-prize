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

theorem sum1 : subtotal capacity 1 = 6887886638106 ∧ subtotal demand 1 = 23361774 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 5539055507622 ∧ subtotal demand 5 = 19827182 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 4304532845202 ∧ subtotal demand 9 = 16322606 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 3193155837150 ∧ subtotal demand 13 = 12860462 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 2219210042274 ∧ subtotal demand 17 = 9509563 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 1408526067522 ∧ subtotal demand 21 = 6433504 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 771260545392 ∧ subtotal demand 25 = 3764672 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 317757602580 ∧ subtotal demand 29 = 1671175 := by decide +kernel
theorem sum33 : subtotal capacity 33 = 0 ∧ subtotal demand 33 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
