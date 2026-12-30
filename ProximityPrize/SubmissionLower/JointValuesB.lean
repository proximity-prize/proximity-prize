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

theorem sum1 : subtotal capacity 1 = 10875941274456 ∧ subtotal demand 1 = 36765990 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 8542189904736 ∧ subtotal demand 6 = 30663625 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 6831960104016 ∧ subtotal demand 10 = 25821465 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 5647223274600 ∧ subtotal demand 13 = 22217894 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 4551063748296 ∧ subtotal demand 16 = 18655345 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 2402218197600 ∧ subtotal demand 23 = 10868872 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 1461265752240 ∧ subtotal demand 27 = 7011342 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 1261231432680 ∧ subtotal demand 28 = 6143872 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by decide +kernel
theorem sum37 : subtotal capacity 37 = 0 ∧ subtotal demand 37 = 0 := by decide +kernel
theorem sum38 : subtotal capacity 38 = 0 ∧ subtotal demand 38 = 0 := by decide +kernel
theorem sum39 : subtotal capacity 39 = 0 ∧ subtotal demand 39 = 0 := by decide +kernel
theorem sum40 : subtotal capacity 40 = 0 ∧ subtotal demand 40 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
