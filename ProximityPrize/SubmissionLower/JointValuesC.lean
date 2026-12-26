import ProximityPrize.SubmissionLower.JointRows
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 3346335585200 ∧ subtotal demand 2 = 11556373 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2741587845941 ∧ subtotal demand 5 = 9938348 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2008924984653 ∧ subtotal demand 9 = 7801034 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1223863101280 ∧ subtotal demand 14 = 5200782 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 835877029185 ∧ subtotal demand 17 = 3755673 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 345617511070 ∧ subtotal demand 22 = 1710718 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal demand 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
