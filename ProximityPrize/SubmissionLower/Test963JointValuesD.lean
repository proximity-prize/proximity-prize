import ProximityPrize.SubmissionLower.Test963JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 3883560101715 ∧ subtotal demand 3 = 13586437 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3648681591863 ∧ subtotal demand 4 = 12961834 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2766129460445 ∧ subtotal demand 8 = 10477782 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1462128995964 ∧ subtotal demand 15 = 6242566 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 883185013522 ∧ subtotal demand 19 = 4050149 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 759037719141 ∧ subtotal demand 20 = 3544932 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 353496695526 ∧ subtotal demand 24 = 1782175 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
