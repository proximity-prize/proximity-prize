import ProximityPrize.SubmissionLower.JointRows
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 3139722626271 ∧ subtotal demand 3 = 11015607 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2938101449503 ∧ subtotal demand 4 = 10476314 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2183850384941 ∧ subtotal demand 8 = 8332752 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1086767873642 ∧ subtotal demand 15 = 4704044 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 615639475923 ∧ subtotal demand 19 = 2873109 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 517854583360 ∧ subtotal demand 20 = 2463909 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 206760866625 ∧ subtotal demand 24 = 1067502 := by decide +kernel

end Aster71.Contact.JointSeed
end
