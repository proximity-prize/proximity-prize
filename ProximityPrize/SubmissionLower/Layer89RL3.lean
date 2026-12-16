import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer89Reg30
import ProximityPrize.SubmissionLower.Layer89Reg31
import ProximityPrize.SubmissionLower.Layer89Reg32
import ProximityPrize.SubmissionLower.Layer89Reg33
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg30
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 379 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 4209⟩, ⟨27, 370370371, 4209⟩, ⟨36, 277777778, 4827⟩, ⟨47, 212765958, 6024⟩, ⟨61, 163934427, 7221⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 7696 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 86932⟩, ⟨27, 370370371, 91720⟩, ⟨36, 277777778, 106882⟩, ⟨47, 212765958, 122044⟩, ⟨61, 163934427, 153141⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 32618 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 338997⟩, ⟨27, 370370371, 353517⟩, ⟨36, 277777778, 403664⟩, ⟨47, 212765958, 484666⟩, ⟨61, 163934427, 628520⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 281110 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 2875040⟩, ⟨27, 370370371, 3121472⟩, ⟨36, 277777778, 3696480⟩, ⟨47, 212765958, 4846496⟩, ⟨61, 163934427, 7064384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨379, 7696, 32618, 281110⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 332 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 4209⟩, ⟨27, 370370371, 4209⟩, ⟨36, 277777778, 4827⟩, ⟨47, 212765958, 6024⟩, ⟨61, 163934427, 7221⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 12254 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 86932⟩, ⟨27, 370370371, 91720⟩, ⟨36, 277777778, 106882⟩, ⟨47, 212765958, 122044⟩, ⟨61, 163934427, 153141⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 53460 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 338997⟩, ⟨27, 370370371, 353517⟩, ⟨36, 277777778, 403664⟩, ⟨47, 212765958, 484666⟩, ⟨61, 163934427, 628520⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 812962 := by
  refine ⟨⟨10000000000, 476190477, [⟨24, 416666667, 2875040⟩, ⟨27, 370370371, 3121472⟩, ⟨36, 277777778, 3696480⟩, ⟨47, 212765958, 4846496⟩, ⟨61, 163934427, 7064384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨332, 12254, 53460, 812962⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg30
namespace Reg31
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 299 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3012⟩, ⟨61, 163934427, 4209⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5263 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 37795⟩, ⟨36, 277777778, 44977⟩, ⟨47, 212765958, 56548⟩, ⟨61, 163934427, 76498⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 20590 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 53371⟩, ⟨36, 277777778, 102033⟩, ⟨47, 212765958, 162664⟩, ⟨61, 163934427, 273036⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 164518 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 367466⟩, ⟨36, 277777778, 968774⟩, ⟨47, 212765958, 1937548⟩, ⟨61, 163934427, 3607848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨299, 5263, 20590, 164518⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 252 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3012⟩, ⟨61, 163934427, 4209⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 9935 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 37795⟩, ⟨36, 277777778, 44977⟩, ⟨47, 212765958, 56548⟩, ⟨61, 163934427, 76498⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 41929 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 53371⟩, ⟨36, 277777778, 102033⟩, ⟨47, 212765958, 162664⟩, ⟨61, 163934427, 273036⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 597101 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 367466⟩, ⟨36, 277777778, 968774⟩, ⟨47, 212765958, 1937548⟩, ⟨61, 163934427, 3607848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨252, 9935, 41929, 597101⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg31
namespace Reg32
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 304 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3411⟩, ⟨61, 163934427, 4608⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 4591 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 31139⟩, ⟨36, 277777778, 36725⟩, ⟨47, 212765958, 46301⟩, ⟨61, 163934427, 63458⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 18249 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 43883⟩, ⟨36, 277777778, 84459⟩, ⟨47, 212765958, 141370⟩, ⟨61, 163934427, 238211⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 129163 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 247932⟩, ⟨36, 277777778, 633604⟩, ⟨47, 212765958, 1294756⟩, ⟨61, 163934427, 2479320⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨304, 4591, 18249, 129163⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 257 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3411⟩, ⟨61, 163934427, 4608⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 9349 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 31139⟩, ⟨36, 277777778, 36725⟩, ⟨47, 212765958, 46301⟩, ⟨61, 163934427, 63458⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 39967 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 43883⟩, ⟨36, 277777778, 84459⟩, ⟨47, 212765958, 141370⟩, ⟨61, 163934427, 238211⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 485889 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 247932⟩, ⟨36, 277777778, 633604⟩, ⟨47, 212765958, 1294756⟩, ⟨61, 163934427, 2479320⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨257, 9349, 39967, 485889⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg32
namespace Reg33
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 306 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3411⟩, ⟨61, 163934427, 5007⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 3825 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 23086⟩, ⟨36, 277777778, 27874⟩, ⟨47, 212765958, 35455⟩, ⟨61, 163934427, 50218⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 15542 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 31582⟩, ⟨36, 277777778, 65706⟩, ⟨47, 212765958, 114350⟩, ⟨61, 163934427, 206193⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 92441 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 124152⟩, ⟨36, 277777778, 372456⟩, ⟨47, 212765958, 765604⟩, ⟨61, 163934427, 1531208⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨306, 3825, 15542, 92441⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 259 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1815⟩, ⟨36, 277777778, 2613⟩, ⟨47, 212765958, 3411⟩, ⟨61, 163934427, 5007⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 8685 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 23086⟩, ⟨36, 277777778, 27874⟩, ⟨47, 212765958, 35455⟩, ⟨61, 163934427, 50218⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 37704 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 31582⟩, ⟨36, 277777778, 65706⟩, ⟨47, 212765958, 114350⟩, ⟨61, 163934427, 206193⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 360387 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 124152⟩, ⟨36, 277777778, 372456⟩, ⟨47, 212765958, 765604⟩, ⟨61, 163934427, 1531208⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨259, 8685, 37704, 360387⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg33

end Layer89
end
