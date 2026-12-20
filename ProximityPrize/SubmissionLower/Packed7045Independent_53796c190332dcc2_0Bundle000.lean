import ProximityPrize.SubmissionLower.MiddleDimensions7045W141
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W141 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 138⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 40, 143⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 26, 131⟩, 12, 5, false⟩,
    ⟨⟨128, 174, 55, 55, 26, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨137, 187, 58, 58, 26, 26, 186⟩, 21, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 203⟩, 21, 9, true⟩,
    ⟨⟨121, 165, 50, 50, 20, 17, 179⟩, 20, 10, true⟩,
    ⟨⟨114, 156, 48, 48, 19, 15, 174⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 13, 167⟩, 18, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 169⟩, 15, 18, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 149⟩, 19, 20, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 145⟩, 17, 21, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 151⟩, 15, 24, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 155⟩, 17, 27, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 164⟩, 15, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 5, 183⟩, 13, 31, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 219⟩, 14, 33, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 4, 161⟩, 14, 35, true⟩]

private theorem path7045W141_ready : ∀ s ∈ path7045W141, ready7045 win704641 s := by
  intro s hs
  simp only [path7045W141, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w141_7045_stage0, by decide +kernel⟩
  · exact ⟨w141_7045_stage1, by decide +kernel⟩
  · exact ⟨w141_7045_stage2, by decide +kernel⟩
  · exact ⟨w141_7045_stage3, by decide +kernel⟩
  · exact ⟨w141_7045_stage4, by decide +kernel⟩
  · exact ⟨w141_7045_stage5, by decide +kernel⟩
  · exact ⟨w141_7045_stage6, by decide +kernel⟩
  · exact ⟨w141_7045_stage7, by decide +kernel⟩
  · exact ⟨w141_7045_stage8, by decide +kernel⟩
  · exact ⟨w141_7045_stage9, by decide +kernel⟩
  · exact ⟨w141_7045_stage10, by decide +kernel⟩
  · exact ⟨w141_7045_stage11, by decide +kernel⟩
  · exact ⟨w141_7045_stage12, by decide +kernel⟩
  · exact ⟨w141_7045_stage13, by decide +kernel⟩
  · exact ⟨w141_7045_stage14, by decide +kernel⟩
  · exact ⟨w141_7045_stage15, by decide +kernel⟩
  · exact ⟨w141_7045_stage16, by decide +kernel⟩
  · exact ⟨w141_7045_stage17, by decide +kernel⟩
  · exact ⟨w141_7045_stage18, by decide +kernel⟩

theorem w141_7045_plain : feasible7045 win704641 .plain 50000000000 := by
  refine ⟨path7045W141, path7045W141_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W141
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w141_7045_plain

theorem w141_7045_sizes : sizeOK7045 win704641 ∧ win704641.ones 4 = win704641.ones 5 ∧
    common (xPlan win704641) ∧ win704641.h0.A ≤ 25000 :=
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

private def path7045W141pencil : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 138⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 40, 143⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 26, 131⟩, 12, 5, false⟩,
    ⟨⟨128, 174, 55, 55, 26, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨130, 177, 55, 55, 25, 22, 157⟩, 18, 7, false⟩,
    ⟨⟨118, 161, 50, 50, 23, 16, 134⟩, 16, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 203⟩, 21, 9, true⟩,
    ⟨⟨121, 165, 50, 50, 20, 17, 179⟩, 20, 10, true⟩,
    ⟨⟨114, 156, 48, 48, 19, 15, 174⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 13, 167⟩, 18, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 169⟩, 15, 18, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 149⟩, 19, 20, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 145⟩, 17, 21, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 151⟩, 15, 24, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 155⟩, 17, 27, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 164⟩, 15, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 5, 183⟩, 13, 31, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 219⟩, 14, 33, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 4, 161⟩, 14, 35, true⟩]

private theorem path7045W141pencil_ready : ∀ s ∈ path7045W141pencil, ready7045 win704641 s := by
  intro s hs
  simp only [path7045W141pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w141_7045_stage0, by decide +kernel⟩
  · exact ⟨w141_7045_stage1, by decide +kernel⟩
  · exact ⟨w141_7045_stage2, by decide +kernel⟩
  · exact ⟨w141_7045_stage3, by decide +kernel⟩
  · exact ⟨w141_7045_stage19, by decide +kernel⟩
  · exact ⟨w141_7045_stage20, by decide +kernel⟩
  · exact ⟨w141_7045_stage5, by decide +kernel⟩
  · exact ⟨w141_7045_stage6, by decide +kernel⟩
  · exact ⟨w141_7045_stage7, by decide +kernel⟩
  · exact ⟨w141_7045_stage8, by decide +kernel⟩
  · exact ⟨w141_7045_stage9, by decide +kernel⟩
  · exact ⟨w141_7045_stage10, by decide +kernel⟩
  · exact ⟨w141_7045_stage11, by decide +kernel⟩
  · exact ⟨w141_7045_stage12, by decide +kernel⟩
  · exact ⟨w141_7045_stage13, by decide +kernel⟩
  · exact ⟨w141_7045_stage14, by decide +kernel⟩
  · exact ⟨w141_7045_stage15, by decide +kernel⟩
  · exact ⟨w141_7045_stage16, by decide +kernel⟩
  · exact ⟨w141_7045_stage17, by decide +kernel⟩
  · exact ⟨w141_7045_stage18, by decide +kernel⟩

theorem w141_7045_pencil : feasible7045 win704641 (.custom 1 1 2) 38455515748495138 := by
  refine ⟨path7045W141pencil, path7045W141pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W141pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w141_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W141triad : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 138⟩, 4, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 37, 133⟩, 8, 4, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 29, 142⟩, 12, 5, false⟩,
    ⟨⟨128, 174, 55, 55, 26, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨130, 177, 55, 55, 25, 22, 157⟩, 18, 7, false⟩,
    ⟨⟨118, 161, 50, 50, 23, 16, 134⟩, 16, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 203⟩, 21, 9, true⟩,
    ⟨⟨121, 165, 50, 50, 20, 17, 179⟩, 20, 10, true⟩,
    ⟨⟨114, 156, 48, 48, 19, 15, 174⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 13, 167⟩, 18, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 169⟩, 15, 18, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 149⟩, 19, 20, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 145⟩, 17, 21, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 151⟩, 15, 24, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 155⟩, 17, 27, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 164⟩, 15, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 5, 183⟩, 13, 31, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 219⟩, 14, 33, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 4, 161⟩, 14, 35, true⟩]

private theorem path7045W141triad_ready : ∀ s ∈ path7045W141triad, ready7045 win704641 s := by
  intro s hs
  simp only [path7045W141triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w141_7045_stage0, by decide +kernel⟩
  · exact ⟨w141_7045_stage21, by decide +kernel⟩
  · exact ⟨w141_7045_stage22, by decide +kernel⟩
  · exact ⟨w141_7045_stage3, by decide +kernel⟩
  · exact ⟨w141_7045_stage19, by decide +kernel⟩
  · exact ⟨w141_7045_stage20, by decide +kernel⟩
  · exact ⟨w141_7045_stage5, by decide +kernel⟩
  · exact ⟨w141_7045_stage6, by decide +kernel⟩
  · exact ⟨w141_7045_stage7, by decide +kernel⟩
  · exact ⟨w141_7045_stage8, by decide +kernel⟩
  · exact ⟨w141_7045_stage9, by decide +kernel⟩
  · exact ⟨w141_7045_stage10, by decide +kernel⟩
  · exact ⟨w141_7045_stage11, by decide +kernel⟩
  · exact ⟨w141_7045_stage12, by decide +kernel⟩
  · exact ⟨w141_7045_stage13, by decide +kernel⟩
  · exact ⟨w141_7045_stage14, by decide +kernel⟩
  · exact ⟨w141_7045_stage15, by decide +kernel⟩
  · exact ⟨w141_7045_stage16, by decide +kernel⟩
  · exact ⟨w141_7045_stage17, by decide +kernel⟩
  · exact ⟨w141_7045_stage18, by decide +kernel⟩

theorem w141_7045_triad : feasible7045 win704641 (.custom 5 2 3) 54857095628477018 := by
  refine ⟨path7045W141triad, path7045W141triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W141triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w141_7045_triad

end Koala7039

end BundlePiece2
