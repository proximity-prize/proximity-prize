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

theorem sum2 : subtotal capacity 2 = 7711583268328 ∧ subtotal demand 2 = 26450143 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 6225566945364 ∧ subtotal demand 6 = 22505337 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 4863709508736 ∧ subtotal demand 10 = 18593731 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 3635109561324 ∧ subtotal demand 14 = 14731453 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 2554719644040 ∧ subtotal demand 18 = 10993014 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 1649872007840 ∧ subtotal demand 22 = 7552151 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 931034224224 ∧ subtotal demand 26 = 4545907 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 408884928804 ∧ subtotal demand 30 = 2147046 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
