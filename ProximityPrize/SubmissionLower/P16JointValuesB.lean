import ProximityPrize.SubmissionLower.P16JointBridge

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 10875251781990 ∧ subtotal demand 1 = 36866704 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 8541648325800 ∧ subtotal demand 6 = 30772579 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 6831526391748 ∧ subtotal demand 10 = 25937011 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 5646864109770 ∧ subtotal demand 13 = 22338384 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 4537534489740 ∧ subtotal demand 16 = 18720730 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 2299632769728 ∧ subtotal demand 23 = 10499202 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 1266572410740 ∧ subtotal demand 27 = 6138503 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 1037775283578 ∧ subtotal demand 28 = 5106172 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by decide +kernel
theorem sum37 : subtotal capacity 37 = 0 ∧ subtotal demand 37 = 0 := by decide +kernel
theorem sum38 : subtotal capacity 38 = 0 ∧ subtotal demand 38 = 0 := by decide +kernel
theorem sum39 : subtotal capacity 39 = 0 ∧ subtotal demand 39 = 0 := by decide +kernel
theorem sum40 : subtotal capacity 40 = 0 ∧ subtotal demand 40 = 0 := by decide +kernel

end Pine71.Contact.JointSeed
end
