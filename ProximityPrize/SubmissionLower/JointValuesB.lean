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

theorem sum1 : subtotal capacity 1 = 8101420932534 ∧ subtotal demand 1 = 27442567 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 6585786544686 ∧ subtotal demand 5 = 23488381 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 5192036392454 ∧ subtotal demand 9 = 19568163 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 3929269078718 ∧ subtotal demand 13 = 15690361 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 2809496272388 ∧ subtotal demand 17 = 11907680 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 1859797461190 ∧ subtotal demand 21 = 8381130 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 1093485146086 ∧ subtotal demand 25 = 5251701 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 521150728956 ∧ subtotal demand 29 = 2682973 := by decide +kernel
theorem sum33 : subtotal capacity 33 = 0 ∧ subtotal demand 33 = 0 := by decide +kernel
theorem sum37 : subtotal capacity 37 = 0 ∧ subtotal demand 37 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
