-- Direct-primitive pure-Nat fused kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all definitions and theorems preserved.
import ProximityPrize.SubmissionLower.FourthRight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 136) 24 = 0 ∧ subtotal (demand 132) 24 = 0 ∧ subtotal (demand 131) 24 = 0 :=
  slice4_of_fast 24 0 0 0 0 (by decide +kernel)
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 136) 25 = 0 ∧ subtotal (demand 132) 25 = 0 ∧ subtotal (demand 131) 25 = 0 :=
  slice4_of_fast 25 0 0 0 0 (by decide +kernel)

end Aster71.Contact.JointSeed.FourthRight
end
