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

theorem sum2 : subtotal capacity 2 = 6540445720230 ∧ subtotal demand 2 = 22474836 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 5219363220546 ∧ subtotal demand 6 = 18948264 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 4014798485502 ∧ subtotal demand 10 = 15451932 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 2935588701402 ∧ subtotal demand 14 = 12005936 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 2001521582676 ∧ subtotal demand 18 = 8713413 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 1233251713386 ∧ subtotal demand 22 = 5725602 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 640954648800 ∧ subtotal demand 26 = 3183605 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
