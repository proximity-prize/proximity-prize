import ProximityPrize.SubmissionLower.JointRows
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 3557824535245 ∧ subtotal demand 1 = 12098878 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 2550297606630 ∧ subtotal demand 6 = 9401683 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1839686112796 ∧ subtotal demand 10 = 7271713 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1367246578261 ∧ subtotal demand 13 = 5704472 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 958050954810 ∧ subtotal demand 16 = 4224881 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 271431974836 ∧ subtotal demand 23 = 1371392 := by decide +kernel

end Aster71.Contact.JointSeed
end
