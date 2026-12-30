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

theorem sum2 : subtotal capacity 2 = 10393366656468 ∧ subtotal demand 2 = 35539961 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 8992703017338 ∧ subtotal demand 5 = 31879270 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 7246371864534 ∧ subtotal demand 9 = 27028710 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 5272176119064 ∧ subtotal demand 14 = 21024745 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 4206388242798 ∧ subtotal demand 17 = 17481126 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 2671938899868 ∧ subtotal demand 22 = 11916052 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 1677065811630 ∧ subtotal demand 26 = 7927410 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 1073618408034 ∧ subtotal demand 29 = 5310573 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 600429848460 ∧ subtotal demand 32 = 3120018 := by decide +kernel

end Pine71.Contact.JointSeed
end
