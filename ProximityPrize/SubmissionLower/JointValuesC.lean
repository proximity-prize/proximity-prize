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

theorem sum2 : subtotal capacity 2 = 4827059957300 ∧ subtotal demand 2 = 16635193 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 4025028032800 ∧ subtotal demand 5 = 14498501 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 3043798346400 ∧ subtotal demand 9 = 11670779 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1972714598820 ∧ subtotal demand 14 = 8208290 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1428340771850 ∧ subtotal demand 17 = 6251400 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 705206702400 ∧ subtotal demand 22 = 3367383 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 301207010940 ∧ subtotal demand 26 = 1551295 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 225163020450 ∧ subtotal demand 27 = 1184985 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
