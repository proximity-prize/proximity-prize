import ProximityPrize.SubmissionLower.JointRows
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 3774073685361 ∧ subtotal demand 0 = 12643508 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 2364346522615 ∧ subtotal demand 7 = 8866413 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1676249560415 ∧ subtotal demand 11 = 6745363 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1518731118555 ∧ subtotal demand 12 = 6222678 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 722359185975 ∧ subtotal demand 18 = 3307647 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 427125980330 ∧ subtotal demand 21 = 2072273 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 149688180876 ∧ subtotal demand 25 = 791100 := by decide +kernel

end Aster71.Contact.JointSeed
end
