import ProximityPrize.SubmissionLower.FractionalDimensions7040W4
import ProximityPrize.SubmissionLower.FractionalDimensions7040W5
import ProximityPrize.SubmissionLower.FractionalDimensions7040W6
import ProximityPrize.SubmissionLower.FractionalDimensions7040W7
import ProximityPrize.SubmissionLower.Mount7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def stages4 : List Stage := [
    ⟨⟨150, 204, 65, 65, 29, 39, 159⟩, 15, 6, false⟩,
    ⟨⟨139, 189, 60, 60, 27, 25, 181⟩, 21, 10, false⟩,
    ⟨⟨140, 191, 60, 60, 27, 17, 197⟩, 32, 40, true⟩]

theorem w4_sizes : sizeOK win704004 ∧ win704004.ones 4 = win704004.ones 5 ∧
    common (xPlan win704004) ∧ win704004.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem w4_schedule : feasible win704004 .plain 50000000000 := by
  refine ⟨stages4, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨w4_stage0, by decide +kernel⟩
    · exact ⟨w4_stage1, by decide +kernel⟩
    · exact ⟨w4_stage2, by decide +kernel⟩
  · unfold stages4
    simp only [listOK]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w4_schedule

private def stages5 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 49, 149⟩, 10, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 38, 154⟩, 14, 6, false⟩,
    ⟨⟨134, 183, 57, 57, 27, 25, 181⟩, 20, 8, false⟩,
    ⟨⟨134, 183, 57, 57, 25, 20, 188⟩, 25, 31, true⟩]

theorem w5_sizes : sizeOK win704005 ∧ win704005.ones 4 = win704005.ones 5 ∧
    common (xPlan win704005) ∧ win704005.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem w5_schedule : feasible win704005 .plain 50000000000 := by
  refine ⟨stages5, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨w5_stage0, by decide +kernel⟩
    · exact ⟨w5_stage1, by decide +kernel⟩
    · exact ⟨w5_stage2, by decide +kernel⟩
    · exact ⟨w5_stage3, by decide +kernel⟩
  · unfold stages5
    simp only [listOK]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w5_schedule

private def stages6 : List Stage := [
    ⟨⟨146, 199, 63, 62, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨141, 192, 61, 61, 28, 36, 147⟩, 13, 6, false⟩,
    ⟨⟨130, 177, 56, 56, 26, 23, 167⟩, 20, 9, false⟩,
    ⟨⟨122, 166, 52, 52, 22, 16, 169⟩, 22, 10, true⟩,
    ⟨⟨124, 169, 53, 53, 24, 16, 186⟩, 26, 34, true⟩]

theorem w6_sizes : sizeOK win704006 ∧ win704006.ones 4 = win704006.ones 5 ∧
    common (xPlan win704006) ∧ win704006.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem w6_schedule : feasible win704006 .plain 50000000000 := by
  refine ⟨stages6, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨w6_stage0, by decide +kernel⟩
    · exact ⟨w6_stage1, by decide +kernel⟩
    · exact ⟨w6_stage2, by decide +kernel⟩
    · exact ⟨w6_stage3, by decide +kernel⟩
    · exact ⟨w6_stage4, by decide +kernel⟩
  · unfold stages6
    simp only [listOK]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w6_schedule

private def stages7 : List Stage := [
    ⟨⟨149, 203, 65, 65, 30, 65, 131⟩, 4, 2, false⟩,
    ⟨⟨145, 198, 62, 62, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨140, 191, 60, 60, 27, 37, 151⟩, 13, 4, false⟩,
    ⟨⟨129, 176, 56, 55, 26, 29, 149⟩, 14, 5, false⟩,
    ⟨⟨125, 170, 54, 54, 25, 25, 155⟩, 16, 6, false⟩,
    ⟨⟨125, 170, 54, 54, 25, 22, 160⟩, 19, 8, false⟩,
    ⟨⟨125, 171, 51, 51, 21, 20, 188⟩, 21, 9, true⟩,
    ⟨⟨116, 158, 49, 49, 20, 15, 159⟩, 20, 10, true⟩,
    ⟨⟨111, 152, 47, 47, 20, 14, 164⟩, 20, 33, true⟩]

theorem w7_sizes : sizeOK win704007 ∧ win704007.ones 4 = win704007.ones 5 ∧
    common (xPlan win704007) ∧ win704007.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem w7_schedule : feasible win704007 .plain 50000000000 := by
  refine ⟨stages7, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨w7_stage0, by decide +kernel⟩
    · exact ⟨w7_stage1, by decide +kernel⟩
    · exact ⟨w7_stage2, by decide +kernel⟩
    · exact ⟨w7_stage3, by decide +kernel⟩
    · exact ⟨w7_stage4, by decide +kernel⟩
    · exact ⟨w7_stage5, by decide +kernel⟩
    · exact ⟨w7_stage6, by decide +kernel⟩
    · exact ⟨w7_stage7, by decide +kernel⟩
    · exact ⟨w7_stage8, by decide +kernel⟩
  · unfold stages7
    simp only [listOK]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w7_schedule

end Koala7039
