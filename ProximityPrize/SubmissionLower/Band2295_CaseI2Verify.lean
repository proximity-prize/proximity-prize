import ProximityPrize.SubmissionLower.Band2295_CaseI2A
import ProximityPrize.SubmissionLower.Band2295_CaseI2B
import ProximityPrize.SubmissionLower.Band2295_CaseI2C
import ProximityPrize.SubmissionLower.Band2295_CaseI2D
import ProximityPrize.SubmissionLower.Band2295_CaseI2E

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000

namespace Koala6971.Band2295.CaseI2Verify
open Koala6971.Band2295.RescueTables Koala6971.Band2295.CaseI2Fast

private theorem p5_ok : checkPartFast [1, 2, 4, 8, 16] = true := by
  unfold checkPartFast
  rw [List.all_eq_true]
  intro hmask hm
  have hlt : hmask < 32 := by simpa using List.mem_range.mp hm
  interval_cases hmask
  · exact p5_hm_0_ok
  · exact p5_hm_1_ok
  · exact p5_hm_2_ok
  · exact p5_hm_3_ok
  · exact p5_hm_4_ok
  · exact p5_hm_5_ok
  · exact p5_hm_6_ok
  · exact p5_hm_7_ok
  · exact p5_hm_8_ok
  · exact p5_hm_9_ok
  · exact p5_hm_10_ok
  · exact p5_hm_11_ok
  · exact p5_hm_12_ok
  · exact p5_hm_13_ok
  · exact p5_hm_14_ok
  · exact p5_hm_15_ok
  · exact p5_hm_16_ok
  · exact p5_hm_17_ok
  · exact p5_hm_18_ok
  · exact p5_hm_19_ok
  · exact p5_hm_20_ok
  · exact p5_hm_21_ok
  · exact p5_hm_22_ok
  · exact p5_hm_23_ok
  · exact p5_hm_24_ok
  · exact p5_hm_25_ok
  · exact p5_hm_26_ok
  · exact p5_hm_27_ok
  · exact p5_hm_28_ok
  · exact p5_hm_29_ok
  · exact p5_hm_30_ok
  · exact p5_hm_31_ok

private theorem allPartitions_covered :
    allPartitions.all (fun p =>
      CaseI2A_parts.contains p || CaseI2B_parts.contains p ||
      CaseI2C_parts.contains p || decide (p = [1, 2, 4, 8, 16])) = true := by decide +kernel

theorem allPartitions_fast_ok (part : List ℕ) (hmem : part ∈ allPartitions) :
    checkPartFast part = true := by
  have h1 := List.all_eq_true.mp allPartitions_covered part hmem
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with ((hA | hB) | hC) | rfl
  · exact CaseI2A_ok part hA
  · exact CaseI2B_ok part hB
  · exact CaseI2C_ok part hC
  · exact p5_ok

end Koala6971.Band2295.CaseI2Verify
