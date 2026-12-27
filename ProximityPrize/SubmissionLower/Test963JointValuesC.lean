import ProximityPrize.SubmissionLower.Test963JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 4123887960426 ∧ subtotal demand 2 = 14212652 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 3419375851840 ∧ subtotal demand 5 = 12338665 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2560349009438 ∧ subtotal demand 9 = 9860969 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1626763293988 ∧ subtotal demand 14 = 6824704 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1156026445428 ∧ subtotal demand 17 = 5113718 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 538209946680 ∧ subtotal demand 22 = 2609247 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 206081781975 ∧ subtotal demand 26 = 1085130 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
