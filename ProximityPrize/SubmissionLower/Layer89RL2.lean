import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer89Reg20
import ProximityPrize.SubmissionLower.Layer89Reg21
import ProximityPrize.SubmissionLower.Layer89Reg22
import ProximityPrize.SubmissionLower.Layer89Reg23
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg20
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 688 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2057⟩, ⟨12, 833333334, 2359⟩, ⟨16, 625000000, 2749⟩, ⟨24, 416666667, 3529⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 13859 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 42085⟩, ⟨12, 833333334, 48325⟩, ⟨16, 625000000, 54760⟩, ⟨24, 416666667, 67905⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 57578 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 162472⟩, ⟨12, 833333334, 182159⟩, ⟨16, 625000000, 207168⟩, ⟨24, 416666667, 280075⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 513128 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1391200⟩, ⟨12, 833333334, 1616800⟩, ⟨16, 625000000, 1955200⟩, ⟨24, 416666667, 3008000⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨688, 13859, 57578, 513128⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 803 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2057⟩, ⟨12, 833333334, 2359⟩, ⟨16, 625000000, 2749⟩, ⟨24, 416666667, 3529⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 14475 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 42085⟩, ⟨12, 833333334, 48325⟩, ⟨16, 625000000, 54760⟩, ⟨24, 416666667, 67905⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 59933 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 162472⟩, ⟨12, 833333334, 182159⟩, ⟨16, 625000000, 207168⟩, ⟨24, 416666667, 280075⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 434962 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1391200⟩, ⟨12, 833333334, 1616800⟩, ⟨16, 625000000, 1955200⟩, ⟨24, 416666667, 3008000⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨803, 14475, 59933, 434962⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg20
namespace Reg21
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 490 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1082⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2057⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 8862 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17404⟩, ⟨12, 833333334, 20524⟩, ⟨16, 625000000, 24229⟩, ⟨24, 416666667, 34369⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 32206 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 24324⟩, ⟨12, 833333334, 42439⟩, ⟨16, 625000000, 65364⟩, ⟨24, 416666667, 121108⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 269709 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 154540⟩, ⟨12, 833333334, 401804⟩, ⟨16, 625000000, 695430⟩, ⟨24, 416666667, 1499038⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨490, 8862, 32206, 269709⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 605 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1082⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2057⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 9224 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17404⟩, ⟨12, 833333334, 20524⟩, ⟨16, 625000000, 24229⟩, ⟨24, 416666667, 34369⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 33486 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 24324⟩, ⟨12, 833333334, 42439⟩, ⟨16, 625000000, 65364⟩, ⟨24, 416666667, 121108⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 205455 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 154540⟩, ⟨12, 833333334, 401804⟩, ⟨16, 625000000, 695430⟩, ⟨24, 416666667, 1499038⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨605, 9224, 33486, 205455⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg21
namespace Reg22
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 494 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1082⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2252⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 7735 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 14298⟩, ⟨12, 833333334, 16833⟩, ⟨16, 625000000, 19953⟩, ⟨24, 416666667, 28533⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 28693 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 19834⟩, ⟨12, 833333334, 35233⟩, ⟨16, 625000000, 56274⟩, ⟨24, 416666667, 106019⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 211374 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 101904⟩, ⟨12, 833333334, 267498⟩, ⟨16, 625000000, 471306⟩, ⟨24, 416666667, 1031778⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨494, 7735, 28693, 211374⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 609 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1082⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2252⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 7891 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 14298⟩, ⟨12, 833333334, 16833⟩, ⟨16, 625000000, 19953⟩, ⟨24, 416666667, 28533⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 29099 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 19834⟩, ⟨12, 833333334, 35233⟩, ⟨16, 625000000, 56274⟩, ⟨24, 416666667, 106019⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 158413 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 101904⟩, ⟨12, 833333334, 267498⟩, ⟨16, 625000000, 471306⟩, ⟨24, 416666667, 1031778⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨609, 7891, 29099, 158413⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg22
namespace Reg23
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 506 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1277⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2447⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 6486 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 10812⟩, ⟨12, 833333334, 12762⟩, ⟨16, 625000000, 15297⟩, ⟨24, 416666667, 22902⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 24852 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 14964⟩, ⟨12, 833333334, 29813⟩, ⟨16, 625000000, 43890⟩, ⟨24, 416666667, 92215⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 152326 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 57852⟩, ⟨12, 833333334, 154272⟩, ⟨16, 625000000, 279618⟩, ⟨24, 416666667, 655656⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨506, 6486, 24852, 152326⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 621 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 887⟩, ⟨12, 833333334, 1277⟩, ⟨16, 625000000, 1472⟩, ⟨24, 416666667, 2447⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 6407 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 10812⟩, ⟨12, 833333334, 12762⟩, ⟨16, 625000000, 15297⟩, ⟨24, 416666667, 22902⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 24263 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 14964⟩, ⟨12, 833333334, 29813⟩, ⟨16, 625000000, 43890⟩, ⟨24, 416666667, 92215⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 112237 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 57852⟩, ⟨12, 833333334, 154272⟩, ⟨16, 625000000, 279618⟩, ⟨24, 416666667, 655656⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨621, 6407, 24263, 112237⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg23

end Layer89
end
