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

theorem sum16 : subtotal capacity 16 = 349201604400 ∧ subtotal (demand 136) 16 = 1643598 ∧ subtotal (demand 132) 16 = 1537440 ∧ subtotal (demand 131) 16 = 1511463 :=
  slice4_of_fast 16 349201604400 1643598 1537440 1511463 (by decide +kernel)
theorem sum17 : subtotal capacity 17 = 284224010616 ∧ subtotal (demand 136) 17 = 1367423 ∧ subtotal (demand 132) 17 = 1280171 ∧ subtotal (demand 131) 17 = 1258813 :=
  slice4_of_fast 17 284224010616 1367423 1280171 1258813 (by decide +kernel)
theorem sum18 : subtotal capacity 18 = 226283136288 ∧ subtotal (demand 136) 18 = 1113394 ∧ subtotal (demand 132) 18 = 1043246 ∧ subtotal (demand 131) 18 = 1026069 :=
  slice4_of_fast 18 226283136288 1113394 1043246 1026069 (by decide +kernel)
theorem sum19 : subtotal capacity 19 = 173936287360 ∧ subtotal (demand 136) 19 = 875719 ∧ subtotal (demand 132) 19 = 821267 ∧ subtotal (demand 131) 19 = 807929 :=
  slice4_of_fast 19 173936287360 875719 821267 807929 (by decide +kernel)
theorem sum20 : subtotal capacity 20 = 128882688840 ∧ subtotal (demand 136) 20 = 664780 ∧ subtotal (demand 132) 20 = 624018 ∧ subtotal (demand 131) 20 = 614030 :=
  slice4_of_fast 20 128882688840 664780 624018 614030 (by decide +kernel)
theorem sum21 : subtotal capacity 21 = 89663709184 ∧ subtotal (demand 136) 21 = 474740 ∧ subtotal (demand 132) 21 = 446068 ∧ subtotal (demand 131) 21 = 439040 :=
  slice4_of_fast 21 89663709184 474740 446068 439040 (by decide +kernel)
theorem sum22 : subtotal capacity 22 = 0 ∧ subtotal (demand 136) 22 = 0 ∧ subtotal (demand 132) 22 = 0 ∧ subtotal (demand 131) 22 = 0 :=
  slice4_of_fast 22 0 0 0 0 (by decide +kernel)
theorem sum23 : subtotal capacity 23 = 0 ∧ subtotal (demand 136) 23 = 0 ∧ subtotal (demand 132) 23 = 0 ∧ subtotal (demand 131) 23 = 0 :=
  slice4_of_fast 23 0 0 0 0 (by decide +kernel)

end Aster71.Contact.JointSeed.FourthRight
end
