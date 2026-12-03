import ProximityPrize.SubmissionLower.Band2295_CaseI2Fast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

namespace Koala6971.Band2295.CaseI2Verify
open Koala6971.Band2295.RescueTables Koala6971.Band2295.CaseI2Fast

private def CaseI2C_b0 : List (List ℕ) := [[1, 10, 4, 16], [1, 2, 12, 16]]
private theorem CaseI2C_b0_ok : CaseI2C_b0.all checkPartFast = true := by decide +kernel

private def CaseI2C_b1 : List (List ℕ) := [[1, 2, 4, 8], [17, 2, 4, 8]]
private theorem CaseI2C_b1_ok : CaseI2C_b1.all checkPartFast = true := by decide +kernel

private def CaseI2C_b2 : List (List ℕ) := [[1, 18, 4, 8], [1, 2, 20, 8]]
private theorem CaseI2C_b2_ok : CaseI2C_b2.all checkPartFast = true := by decide +kernel

private def CaseI2C_b3 : List (List ℕ) := [[1, 2, 4, 24]]
private theorem CaseI2C_b3_ok : CaseI2C_b3.all checkPartFast = true := by decide +kernel

def CaseI2C_parts : List (List ℕ) := [CaseI2C_b0, CaseI2C_b1, CaseI2C_b2, CaseI2C_b3].flatten

theorem CaseI2C_ok (part : List ℕ) (hmem : part ∈ CaseI2C_parts) : checkPartFast part = true := by
  obtain ⟨b, hb, hmb⟩ := List.mem_flatten.mp hmem
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2C_b0_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2C_b1_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2C_b2_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2C_b3_ok part hmb
  cases hb

end Koala6971.Band2295.CaseI2Verify
