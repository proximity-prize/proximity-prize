import ProximityPrize.SubmissionLower.Test963JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4369541747026 ∧ subtotal demand 1 = 14840777 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3195766302616 ∧ subtotal demand 6 = 11716872 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2360758433110 ∧ subtotal demand 10 = 9246500 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1800360161900 ∧ subtotal demand 13 = 7423177 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1304449023600 ∧ subtotal demand 16 = 5668335 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 441828871750 ∧ subtotal demand 23 = 2183727 := by decide +kernel

end Aster71.Contact.JointSeed
end
