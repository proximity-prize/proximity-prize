import ProximityPrize.SubmissionLower.FourthRight
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1075506983516 ∧ subtotal (demand 136) 8 = 4278258 ∧ subtotal (demand 132) 8 = 3979109 ∧ subtotal (demand 131) 8 = 3906091 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 966214155998 ∧ subtotal (demand 136) 9 = 3922784 ∧ subtotal (demand 132) 9 = 3650622 ∧ subtotal (demand 131) 9 = 3584169 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 861506002490 ∧ subtotal (demand 136) 10 = 3570395 ∧ subtotal (demand 132) 10 = 3324768 ∧ subtotal (demand 131) 10 = 3264775 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 761484832294 ∧ subtotal (demand 136) 11 = 3221855 ∧ subtotal (demand 132) 11 = 3002207 ∧ subtotal (demand 131) 11 = 2948543 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 667762345880 ∧ subtotal (demand 136) 12 = 2885182 ∧ subtotal (demand 132) 12 = 2690391 ∧ subtotal (demand 131) 12 = 2642786 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 578951493150 ∧ subtotal (demand 136) 13 = 2554679 ∧ subtotal (demand 132) 13 = 2383965 ∧ subtotal (demand 131) 13 = 2342232 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 496684138392 ∧ subtotal (demand 136) 14 = 2238917 ∧ subtotal (demand 132) 14 = 2090922 ∧ subtotal (demand 131) 14 = 2054732 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 419553463840 ∧ subtotal (demand 136) 15 = 1932176 ∧ subtotal (demand 132) 15 = 1805896 ∧ subtotal (demand 131) 15 = 1775006 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
