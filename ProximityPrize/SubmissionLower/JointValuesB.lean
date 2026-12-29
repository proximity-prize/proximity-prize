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

theorem sum1 : subtotal capacity 1 = 7467378870426 ∧ subtotal demand 1 = 25287506 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 6046957256802 ∧ subtotal demand 5 = 21581858 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 4742817186090 ∧ subtotal demand 9 = 17907826 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 3563952353010 ∧ subtotal demand 13 = 14274370 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 2522149099728 ∧ subtotal demand 17 = 10734196 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 1643649065862 ∧ subtotal demand 21 = 7445600 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 941512076118 ∧ subtotal demand 25 = 4549173 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 426176961048 ∧ subtotal demand 29 = 2208591 := by decide +kernel
theorem sum33 : subtotal capacity 33 = 0 ∧ subtotal demand 33 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
