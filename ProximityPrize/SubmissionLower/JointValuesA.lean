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

theorem sum0 : subtotal capacity 0 = 7241919511092 ∧ subtotal demand 0 = 24251582 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 5865892073952 ∧ subtotal demand 4 = 20707826 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 4601963808300 ∧ subtotal demand 8 = 17195782 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 3458971900440 ∧ subtotal demand 12 = 13720186 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 2448464310168 ∧ subtotal demand 16 = 10329049 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 1596027705270 ∧ subtotal demand 20 = 7173416 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 914465097198 ∧ subtotal demand 24 = 4388676 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 414040566456 ∧ subtotal demand 28 = 2133753 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
