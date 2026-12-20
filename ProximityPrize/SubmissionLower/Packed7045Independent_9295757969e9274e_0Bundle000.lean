import ProximityPrize.SubmissionLower.MiddleDimensions7045W131
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W131 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 158⟩, 4, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 29, 46, 158⟩, 9, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 31, 159⟩, 12, 5, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 28, 172⟩, 16, 6, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 25, 174⟩, 19, 7, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 174⟩, 21, 8, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 207⟩, 23, 9, true⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 225⟩, 21, 10, true⟩,
    ⟨⟨124, 169, 52, 52, 21, 18, 198⟩, 21, 11, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 213⟩, 19, 12, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 191⟩, 19, 16, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 206⟩, 18, 18, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 216⟩, 16, 19, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 9, 199⟩, 16, 22, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 6, 158⟩, 19, 25, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 181⟩, 17, 26, true⟩]

private theorem path7045W131_ready : ∀ s ∈ path7045W131, ready7045 win704631 s := by
  intro s hs
  simp only [path7045W131, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w131_7045_stage0, by decide +kernel⟩
  · exact ⟨w131_7045_stage1, by decide +kernel⟩
  · exact ⟨w131_7045_stage2, by decide +kernel⟩
  · exact ⟨w131_7045_stage3, by decide +kernel⟩
  · exact ⟨w131_7045_stage4, by decide +kernel⟩
  · exact ⟨w131_7045_stage5, by decide +kernel⟩
  · exact ⟨w131_7045_stage6, by decide +kernel⟩
  · exact ⟨w131_7045_stage7, by decide +kernel⟩
  · exact ⟨w131_7045_stage8, by decide +kernel⟩
  · exact ⟨w131_7045_stage9, by decide +kernel⟩
  · exact ⟨w131_7045_stage10, by decide +kernel⟩
  · exact ⟨w131_7045_stage11, by decide +kernel⟩
  · exact ⟨w131_7045_stage12, by decide +kernel⟩
  · exact ⟨w131_7045_stage13, by decide +kernel⟩
  · exact ⟨w131_7045_stage14, by decide +kernel⟩
  · exact ⟨w131_7045_stage15, by decide +kernel⟩

theorem w131_7045_plain : feasible7045 win704631 .plain 50000000000 := by
  refine ⟨path7045W131, path7045W131_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W131
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w131_7045_plain

theorem w131_7045_sizes : sizeOK7045 win704631 ∧ win704631.ones 4 = win704631.ones 5 ∧
    common (xPlan win704631) ∧ win704631.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W131early_pair : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 158⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 40, 158⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 31, 159⟩, 12, 5, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 27, 167⟩, 15, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 26, 26, 186⟩, 20, 8, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 207⟩, 23, 9, true⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 225⟩, 21, 10, true⟩,
    ⟨⟨124, 169, 52, 52, 21, 18, 198⟩, 21, 11, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 213⟩, 19, 12, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 191⟩, 19, 16, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 206⟩, 18, 18, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 216⟩, 16, 19, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 9, 199⟩, 16, 22, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 6, 158⟩, 19, 25, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 181⟩, 17, 26, true⟩]

private theorem path7045W131early_pair_ready : ∀ s ∈ path7045W131early_pair, ready7045 win704631 s := by
  intro s hs
  simp only [path7045W131early_pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w131_7045_stage0, by decide +kernel⟩
  · exact ⟨w131_7045_stage17, by decide +kernel⟩
  · exact ⟨w131_7045_stage2, by decide +kernel⟩
  · exact ⟨w131_7045_stage19, by decide +kernel⟩
  · exact ⟨w131_7045_stage20, by decide +kernel⟩
  · exact ⟨w131_7045_stage6, by decide +kernel⟩
  · exact ⟨w131_7045_stage7, by decide +kernel⟩
  · exact ⟨w131_7045_stage8, by decide +kernel⟩
  · exact ⟨w131_7045_stage9, by decide +kernel⟩
  · exact ⟨w131_7045_stage10, by decide +kernel⟩
  · exact ⟨w131_7045_stage11, by decide +kernel⟩
  · exact ⟨w131_7045_stage12, by decide +kernel⟩
  · exact ⟨w131_7045_stage13, by decide +kernel⟩
  · exact ⟨w131_7045_stage14, by decide +kernel⟩
  · exact ⟨w131_7045_stage15, by decide +kernel⟩

theorem w131_7045_early_pair : feasible7045 win704631 (.custom 4 1 2) 32000000000000000 := by
  refine ⟨path7045W131early_pair, path7045W131early_pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W131early_pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w131_7045_early_pair

end Koala7039

end BundlePiece1
