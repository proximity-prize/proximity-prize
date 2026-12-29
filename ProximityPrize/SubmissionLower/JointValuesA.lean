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

theorem sum0 : subtotal capacity 0 = 7838520620472 ∧ subtotal demand 0 = 26220733 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 6390632969160 ∧ subtotal demand 4 = 22504981 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 5056763586840 ∧ subtotal demand 8 = 18823405 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 3845904501672 ∧ subtotal demand 12 = 15177285 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 2767047741816 ∧ subtotal demand 16 = 11598621 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 1846184604324 ∧ subtotal demand 20 = 8233210 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 1099076178540 ∧ subtotal demand 24 = 5224591 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 536105129196 ∧ subtotal demand 28 = 2727446 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 := by decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
