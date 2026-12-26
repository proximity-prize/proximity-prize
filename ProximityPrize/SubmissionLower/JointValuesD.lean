import ProximityPrize.SubmissionLower.JointRamp
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 3883730719715 ∧ subtotal demand 3 = 13586437 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3648841862899 ∧ subtotal demand 4 = 12961834 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2766250678425 ∧ subtotal demand 8 = 10477782 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1462192277364 ∧ subtotal demand 15 = 6242566 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 883222728006 ∧ subtotal demand 19 = 4050149 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 759070000065 ∧ subtotal demand 20 = 3544932 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 353511474758 ∧ subtotal demand 24 = 1782175 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
