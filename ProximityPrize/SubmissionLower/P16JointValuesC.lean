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

theorem sum2 : subtotal capacity 2 = 10391936757228 ∧ subtotal demand 2 = 35642323 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 8991465857298 ∧ subtotal demand 5 = 31986576 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 7245375820254 ∧ subtotal demand 9 = 27142608 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 5271453393984 ∧ subtotal demand 14 = 21146883 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 4185865659708 ∧ subtotal demand 17 = 17516632 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 2586593686608 ∧ subtotal demand 22 = 11636587 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 1507311654840 ∧ subtotal demand 26 = 7196225 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 821077751754 ∧ subtotal demand 29 = 4101689 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 245189216790 ∧ subtotal demand 32 = 1281968 := by decide +kernel

end Pine71.Contact.JointSeed
end
