import ProximityPrize.SubmissionLower.Band2295_CaseI2Fast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

namespace Koala6971.Band2295.CaseI2Verify
open Koala6971.Band2295.RescueTables Koala6971.Band2295.CaseI2Fast

private def CaseI2A_b0 : List (List ℕ) := [[8, 16], [4, 16], [12, 16], [4, 8], [20, 8], [4, 24], [2, 16], [10, 16], [2, 8], [18, 8], [2, 24], [6, 16], [14, 16], [6, 8], [22, 8], [6, 24], [2, 4], [18, 4], [2, 20], [10, 4]]
private theorem CaseI2A_b0_ok : CaseI2A_b0.all checkPartFast = true := by decide +kernel

private def CaseI2A_b1 : List (List ℕ) := [[26, 4], [10, 20], [2, 12], [18, 12], [2, 28], [1, 16], [9, 16], [1, 8], [17, 8], [1, 24], [5, 16], [13, 16], [5, 8], [21, 8], [5, 24], [1, 4], [17, 4], [1, 20], [9, 4], [25, 4]]
private theorem CaseI2A_b1_ok : CaseI2A_b1.all checkPartFast = true := by decide +kernel

private def CaseI2A_b2 : List (List ℕ) := [[9, 20], [1, 12], [17, 12], [1, 28], [3, 16], [11, 16], [3, 8], [19, 8], [3, 24], [7, 16], [15, 16], [7, 8], [23, 8], [7, 24], [3, 4], [19, 4], [3, 20], [11, 4], [27, 4], [11, 20]]
private theorem CaseI2A_b2_ok : CaseI2A_b2.all checkPartFast = true := by decide +kernel

private def CaseI2A_b3 : List (List ℕ) := [[3, 12], [19, 12], [3, 28], [1, 2], [17, 2], [1, 18], [9, 2], [25, 2], [9, 18], [1, 10], [17, 10], [1, 26], [5, 2], [21, 2], [5, 18], [13, 2], [29, 2], [13, 18], [5, 10], [21, 10]]
private theorem CaseI2A_b3_ok : CaseI2A_b3.all checkPartFast = true := by decide +kernel

private def CaseI2A_b4 : List (List ℕ) := [[5, 26], [1, 6], [17, 6], [1, 22], [9, 6], [25, 6], [9, 22], [1, 14], [17, 14], [1, 30], [4, 8, 16], [2, 8, 16], [6, 8, 16], [2, 4, 16], [10, 4, 16], [2, 12, 16], [2, 4, 8], [18, 4, 8], [2, 20, 8], [2, 4, 24]]
private theorem CaseI2A_b4_ok : CaseI2A_b4.all checkPartFast = true := by decide +kernel

private def CaseI2A_b5 : List (List ℕ) := [[1, 8, 16], [5, 8, 16], [1, 4, 16], [9, 4, 16], [1, 12, 16], [1, 4, 8], [17, 4, 8], [1, 20, 8], [1, 4, 24], [3, 8, 16], [7, 8, 16], [3, 4, 16], [11, 4, 16], [3, 12, 16], [3, 4, 8], [19, 4, 8], [3, 20, 8], [3, 4, 24], [1, 2, 16], [9, 2, 16]]
private theorem CaseI2A_b5_ok : CaseI2A_b5.all checkPartFast = true := by decide +kernel

private def CaseI2A_b6 : List (List ℕ) := [[1, 10, 16], [1, 2, 8], [17, 2, 8], [1, 18, 8], [1, 2, 24], [5, 2, 16], [13, 2, 16], [5, 10, 16], [5, 2, 8], [21, 2, 8], [5, 18, 8], [5, 2, 24], [1, 6, 16], [9, 6, 16], [1, 14, 16], [1, 6, 8], [17, 6, 8], [1, 22, 8], [1, 6, 24], [1, 2, 4]]
private theorem CaseI2A_b6_ok : CaseI2A_b6.all checkPartFast = true := by decide +kernel

private def CaseI2A_b7 : List (List ℕ) := [[17, 2, 4], [1, 18, 4], [1, 2, 20], [9, 2, 4], [25, 2, 4], [9, 18, 4], [9, 2, 20], [1, 10, 4], [17, 10, 4], [1, 26, 4], [1, 10, 20], [1, 2, 12], [17, 2, 12], [1, 18, 12], [1, 2, 28]]
private theorem CaseI2A_b7_ok : CaseI2A_b7.all checkPartFast = true := by decide +kernel

def CaseI2A_parts : List (List ℕ) := [CaseI2A_b0, CaseI2A_b1, CaseI2A_b2, CaseI2A_b3, CaseI2A_b4, CaseI2A_b5, CaseI2A_b6, CaseI2A_b7].flatten

theorem CaseI2A_ok (part : List ℕ) (hmem : part ∈ CaseI2A_parts) : checkPartFast part = true := by
  obtain ⟨b, hb, hmb⟩ := List.mem_flatten.mp hmem
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b0_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b1_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b2_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b3_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b4_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b5_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b6_ok part hmb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.all_eq_true.mp CaseI2A_b7_ok part hmb
  cases hb

end Koala6971.Band2295.CaseI2Verify
