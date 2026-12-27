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

theorem sum3 : subtotal capacity 3 = 4553800032800 ∧ subtotal demand 3 = 15921396 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 4286406313040 ∧ subtotal demand 4 = 15209224 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 3279370635500 ∧ subtotal demand 8 = 12375066 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1782130258860 ∧ subtotal demand 15 = 7540029 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 1110756463100 ∧ subtotal demand 19 = 5031170 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 966459829000 ∧ subtotal demand 20 = 4454512 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 483070300930 ∧ subtotal demand 24 = 2392446 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
