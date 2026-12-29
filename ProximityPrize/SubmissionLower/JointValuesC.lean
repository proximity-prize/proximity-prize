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

theorem sum2 : subtotal capacity 2 = 7101863915052 ∧ subtotal demand 2 = 24357465 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 5709669528276 ∧ subtotal demand 6 = 20660561 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 4436005108092 ∧ subtotal demand 10 = 16994633 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 3289864349220 ∧ subtotal demand 14 = 13376321 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 2285853467886 ∧ subtotal demand 18 = 9879616 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 1450461652716 ∧ subtotal demand 22 = 6675463 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 794021199936 ∧ subtotal demand 26 = 3901001 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 327050519730 ∧ subtotal demand 30 = 1729090 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
