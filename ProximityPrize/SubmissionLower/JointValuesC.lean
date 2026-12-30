import ProximityPrize.SubmissionLower.JointBridge

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 10396453701360 ∧ subtotal demand 2 = 35539961 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 8995373895435 ∧ subtotal demand 5 = 31879270 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 7248520915845 ∧ subtotal demand 9 = 27028710 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 5273732549670 ∧ subtotal demand 14 = 21024745 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 4207624402185 ∧ subtotal demand 17 = 17481126 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 2672715330390 ∧ subtotal demand 22 = 11916052 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 1677547089735 ∧ subtotal demand 26 = 7927410 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 1073923376355 ∧ subtotal demand 29 = 5310573 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 600598633830 ∧ subtotal demand 32 = 3120018 := by decide +kernel

end Aster71.Contact.JointSeed
end
