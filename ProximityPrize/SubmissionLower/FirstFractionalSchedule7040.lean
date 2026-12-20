import ProximityPrize.SubmissionLower.FirstFractionalDimensions7040
import ProximityPrize.SubmissionLower.FractionalDimensions7040W2
import ProximityPrize.SubmissionLower.FractionalDimensions7040W3
import ProximityPrize.SubmissionLower.Mount7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def stages : List Stage :=
  [⟨⟨146, 198, 64, 64, 30, 17, 197⟩, 31, 36, true⟩]

theorem first_window_sizes :
    sizeOK win704001 ∧ win704001.ones 4 = win704001.ones 5 ∧
      common (xPlan win704001) ∧ win704001.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem first_window_schedule : feasible win704001 .plain 50000000000 := by
  refine ⟨stages, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact ⟨first_stage0, by decide +kernel⟩
  · unfold stages
    refine ⟨by decide +kernel, ?_⟩
    rw [listOK]
    decide +kernel

private def stages2 : List Stage :=
  [⟨⟨144, 196, 62, 62, 29, 18, 206⟩, 31, 33, true⟩]

private def stages3 : List Stage :=
  [⟨⟨150, 204, 65, 65, 31, 24, 199⟩, 32, 36, true⟩]

theorem second_window_sizes :
    sizeOK win704002 ∧ win704002.ones 4 = win704002.ones 5 ∧
      common (xPlan win704002) ∧ win704002.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem third_window_sizes :
    sizeOK win704003 ∧ win704003.ones 4 = win704003.ones 5 ∧
      common (xPlan win704003) ∧ win704003.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem second_window_schedule : feasible win704002 .plain 50000000000 := by
  refine ⟨stages2, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact ⟨w2_stage0, by decide +kernel⟩
  · unfold stages2
    refine ⟨by decide +kernel, ?_⟩
    rw [listOK]
    decide +kernel

theorem third_window_schedule : feasible win704003 .plain 50000000000 := by
  refine ⟨stages3, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro s hs
    simp only [stages3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact ⟨w3_stage0, by decide +kernel⟩
  · unfold stages3
    refine ⟨by decide +kernel, ?_⟩
    rw [listOK]
    decide +kernel

#print axioms first_window_schedule
#print axioms second_window_schedule
#print axioms third_window_schedule

end Koala7039
