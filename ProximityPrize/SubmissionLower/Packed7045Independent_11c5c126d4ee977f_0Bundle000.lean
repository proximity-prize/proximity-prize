import ProximityPrize.SubmissionLower.MiddleDimensions7045W17
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W17 : List Stage := [
    ⟨⟨151, 205, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 138⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 138⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 25, 154⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 153⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 20, 163⟩, 20, 8, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 16, 152⟩, 17, 9, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 139⟩, 18, 10, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 12, 141⟩, 15, 11, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 10, 142⟩, 14, 14, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 118⟩, 15, 15, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 126⟩, 15, 16, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 7, 135⟩, 17, 17, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 124⟩, 14, 18, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 6, 131⟩, 14, 19, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 121⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 128⟩, 13, 22, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 137⟩, 12, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 11, 26, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 128⟩, 12, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 137⟩, 14, 29, true⟩,
    ⟨⟨65, 89, 26, 26, 12, 4, 142⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 145⟩, 12, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 149⟩, 11, 32, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 4, 155⟩, 12, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 163⟩, 13, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 173⟩, 12, 42, true⟩]

private theorem path7045W17_ready : ∀ s ∈ path7045W17, ready7045 win704517 s := by
  intro s hs
  simp only [path7045W17, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w17_7045_stage0, by decide +kernel⟩
  · exact ⟨w17_7045_stage1, by decide +kernel⟩
  · exact ⟨w17_7045_stage2, by decide +kernel⟩
  · exact ⟨w17_7045_stage3, by decide +kernel⟩
  · exact ⟨w17_7045_stage4, by decide +kernel⟩
  · exact ⟨w17_7045_stage5, by decide +kernel⟩
  · exact ⟨w17_7045_stage6, by decide +kernel⟩
  · exact ⟨w17_7045_stage7, by decide +kernel⟩
  · exact ⟨w17_7045_stage8, by decide +kernel⟩
  · exact ⟨w17_7045_stage9, by decide +kernel⟩
  · exact ⟨w17_7045_stage10, by decide +kernel⟩
  · exact ⟨w17_7045_stage11, by decide +kernel⟩
  · exact ⟨w17_7045_stage12, by decide +kernel⟩
  · exact ⟨w17_7045_stage13, by decide +kernel⟩
  · exact ⟨w17_7045_stage14, by decide +kernel⟩
  · exact ⟨w17_7045_stage15, by decide +kernel⟩
  · exact ⟨w17_7045_stage16, by decide +kernel⟩
  · exact ⟨w17_7045_stage17, by decide +kernel⟩
  · exact ⟨w17_7045_stage18, by decide +kernel⟩
  · exact ⟨w17_7045_stage19, by decide +kernel⟩
  · exact ⟨w17_7045_stage20, by decide +kernel⟩
  · exact ⟨w17_7045_stage21, by decide +kernel⟩
  · exact ⟨w17_7045_stage22, by decide +kernel⟩
  · exact ⟨w17_7045_stage23, by decide +kernel⟩
  · exact ⟨w17_7045_stage24, by decide +kernel⟩
  · exact ⟨w17_7045_stage25, by decide +kernel⟩
  · exact ⟨w17_7045_stage26, by decide +kernel⟩
  · exact ⟨w17_7045_stage27, by decide +kernel⟩
  · exact ⟨w17_7045_stage28, by decide +kernel⟩
  · exact ⟨w17_7045_stage29, by decide +kernel⟩

theorem w17_7045_plain : feasible7045 win704517 .plain 50000000000 := by
  refine ⟨path7045W17, path7045W17_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W17
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w17_7045_plain

theorem w17_7045_sizes : sizeOK7045 win704517 ∧ win704517.ones 4 = win704517.ones 5 ∧
    common (xPlan win704517) ∧ win704517.h0.A ≤ 25000 :=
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

private def path7045W17pencil : List Stage := [
    ⟨⟨151, 205, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 138⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 138⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 25, 154⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 153⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 20, 163⟩, 20, 8, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 16, 152⟩, 17, 9, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 139⟩, 18, 10, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 12, 141⟩, 15, 11, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 10, 142⟩, 14, 14, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 118⟩, 15, 15, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 126⟩, 15, 16, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 7, 135⟩, 17, 17, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 124⟩, 14, 18, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 6, 131⟩, 14, 19, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 121⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 128⟩, 13, 22, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 137⟩, 12, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 11, 26, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 128⟩, 12, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 137⟩, 14, 29, true⟩,
    ⟨⟨65, 89, 26, 26, 12, 4, 142⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 145⟩, 12, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 149⟩, 11, 32, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 4, 155⟩, 12, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 163⟩, 13, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 173⟩, 12, 42, true⟩]

private theorem path7045W17pencil_ready : ∀ s ∈ path7045W17pencil, ready7045 win704517 s := by
  intro s hs
  simp only [path7045W17pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w17_7045_stage0, by decide +kernel⟩
  · exact ⟨w17_7045_stage1, by decide +kernel⟩
  · exact ⟨w17_7045_stage2, by decide +kernel⟩
  · exact ⟨w17_7045_stage3, by decide +kernel⟩
  · exact ⟨w17_7045_stage4, by decide +kernel⟩
  · exact ⟨w17_7045_stage5, by decide +kernel⟩
  · exact ⟨w17_7045_stage6, by decide +kernel⟩
  · exact ⟨w17_7045_stage7, by decide +kernel⟩
  · exact ⟨w17_7045_stage8, by decide +kernel⟩
  · exact ⟨w17_7045_stage9, by decide +kernel⟩
  · exact ⟨w17_7045_stage10, by decide +kernel⟩
  · exact ⟨w17_7045_stage11, by decide +kernel⟩
  · exact ⟨w17_7045_stage12, by decide +kernel⟩
  · exact ⟨w17_7045_stage13, by decide +kernel⟩
  · exact ⟨w17_7045_stage14, by decide +kernel⟩
  · exact ⟨w17_7045_stage15, by decide +kernel⟩
  · exact ⟨w17_7045_stage16, by decide +kernel⟩
  · exact ⟨w17_7045_stage17, by decide +kernel⟩
  · exact ⟨w17_7045_stage18, by decide +kernel⟩
  · exact ⟨w17_7045_stage19, by decide +kernel⟩
  · exact ⟨w17_7045_stage20, by decide +kernel⟩
  · exact ⟨w17_7045_stage21, by decide +kernel⟩
  · exact ⟨w17_7045_stage22, by decide +kernel⟩
  · exact ⟨w17_7045_stage23, by decide +kernel⟩
  · exact ⟨w17_7045_stage24, by decide +kernel⟩
  · exact ⟨w17_7045_stage25, by decide +kernel⟩
  · exact ⟨w17_7045_stage26, by decide +kernel⟩
  · exact ⟨w17_7045_stage27, by decide +kernel⟩
  · exact ⟨w17_7045_stage28, by decide +kernel⟩
  · exact ⟨w17_7045_stage29, by decide +kernel⟩

theorem w17_7045_pencil : feasible7045 win704517 (.custom 1 1 2) 25700000000000000 := by
  refine ⟨path7045W17pencil, path7045W17pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W17pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w17_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W17triad38 : List Stage := [
    ⟨⟨151, 205, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 138⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 138⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 25, 154⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 153⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 20, 163⟩, 20, 8, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 16, 152⟩, 17, 9, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 139⟩, 18, 10, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 12, 141⟩, 15, 11, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 10, 142⟩, 14, 14, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 118⟩, 15, 15, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 126⟩, 15, 16, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 7, 135⟩, 17, 17, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 124⟩, 14, 18, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 6, 131⟩, 14, 19, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 121⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 128⟩, 13, 22, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 137⟩, 12, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 11, 26, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 128⟩, 12, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 137⟩, 14, 29, true⟩,
    ⟨⟨65, 89, 26, 26, 12, 4, 142⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 145⟩, 12, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 149⟩, 11, 32, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 4, 155⟩, 12, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 163⟩, 13, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 173⟩, 12, 42, true⟩]

private theorem path7045W17triad38_ready : ∀ s ∈ path7045W17triad38, ready7045 win704517 s := by
  intro s hs
  simp only [path7045W17triad38, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w17_7045_stage0, by decide +kernel⟩
  · exact ⟨w17_7045_stage1, by decide +kernel⟩
  · exact ⟨w17_7045_stage2, by decide +kernel⟩
  · exact ⟨w17_7045_stage3, by decide +kernel⟩
  · exact ⟨w17_7045_stage4, by decide +kernel⟩
  · exact ⟨w17_7045_stage5, by decide +kernel⟩
  · exact ⟨w17_7045_stage6, by decide +kernel⟩
  · exact ⟨w17_7045_stage7, by decide +kernel⟩
  · exact ⟨w17_7045_stage8, by decide +kernel⟩
  · exact ⟨w17_7045_stage9, by decide +kernel⟩
  · exact ⟨w17_7045_stage10, by decide +kernel⟩
  · exact ⟨w17_7045_stage11, by decide +kernel⟩
  · exact ⟨w17_7045_stage12, by decide +kernel⟩
  · exact ⟨w17_7045_stage13, by decide +kernel⟩
  · exact ⟨w17_7045_stage14, by decide +kernel⟩
  · exact ⟨w17_7045_stage15, by decide +kernel⟩
  · exact ⟨w17_7045_stage16, by decide +kernel⟩
  · exact ⟨w17_7045_stage17, by decide +kernel⟩
  · exact ⟨w17_7045_stage18, by decide +kernel⟩
  · exact ⟨w17_7045_stage19, by decide +kernel⟩
  · exact ⟨w17_7045_stage20, by decide +kernel⟩
  · exact ⟨w17_7045_stage21, by decide +kernel⟩
  · exact ⟨w17_7045_stage22, by decide +kernel⟩
  · exact ⟨w17_7045_stage23, by decide +kernel⟩
  · exact ⟨w17_7045_stage24, by decide +kernel⟩
  · exact ⟨w17_7045_stage25, by decide +kernel⟩
  · exact ⟨w17_7045_stage26, by decide +kernel⟩
  · exact ⟨w17_7045_stage27, by decide +kernel⟩
  · exact ⟨w17_7045_stage28, by decide +kernel⟩
  · exact ⟨w17_7045_stage29, by decide +kernel⟩

theorem w17_7045_triad38 : feasible7045 win704517 (.custom 5 2 3) 38000000000000000 := by
  refine ⟨path7045W17triad38, path7045W17triad38_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W17triad38
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w17_7045_triad38

end Koala7039

end BundlePiece2
