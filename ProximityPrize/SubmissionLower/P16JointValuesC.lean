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

theorem sum2 : subtotal capacity 2 = 13744336852025 ∧ subtotal demand 2 = 47072517 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 12004970494370 ∧ subtotal demand 5 = 42536937 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 9826025687600 ∧ subtotal demand 9 = 36524385 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 7342419447275 ∧ subtotal demand 14 = 29071785 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 5980511438005 ∧ subtotal demand 17 = 24624580 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 3944424216480 ∧ subtotal demand 22 = 17364095 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 2543379308800 ∧ subtotal demand 26 = 11827705 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 1632368332945 ∧ subtotal demand 29 = 7915607 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 846141084880 ∧ subtotal demand 32 = 4280988 := by decide +kernel

end Pine71.Contact.JointSeed
end
