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

theorem sum3 : subtotal capacity 3 = 6742266920370 ∧ subtotal demand 3 = 23430090 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 5379049968162 ∧ subtotal demand 7 = 19741050 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 4136595306066 ∧ subtotal demand 11 = 16084266 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 3023894962242 ∧ subtotal demand 15 = 12484058 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 2061219053088 ∧ subtotal demand 19 = 9049716 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 1269717340122 ∧ subtotal demand 23 = 5938986 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 659739215700 ∧ subtotal demand 27 = 3297722 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
