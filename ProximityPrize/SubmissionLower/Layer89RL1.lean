import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg10
abbrev u : Bank := ⟨bankAt 1 20742,20742⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨68, 0, 1⟩, 14666, 14666, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 1886⟩, 14666, 14666, [2659]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨1730, 46896, 175034, 1659360⟩
def ps5 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 81⟩, 41, 2106, 19202, [2436, 2533, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 68⟩, 34, 2754, 18959, [2454, 2633, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 41⟩, 21, 14747, 15233, [2418, 2436, 2516, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 14585, 14747, [2435, 2529, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 34⟩, 17, 14747, 14747, [2420, 2446, 2561, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 14585, 14747, [2450, 2611, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 14666, 14666, [2659]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 11 3 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨2312, 56900, 222632, 2323104⟩
def ps11 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 113⟩, 57, 2511, 18959, [2433, 2517, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 104⟩, 52, 3078, 18716, [2514, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 77⟩, 39, 16529, 17744, [2420, 2446, 2561, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 49⟩, 25, 14747, 14909, [2458, 2655, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 21⟩, 11, 14585, 14747, [2509, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 14585, 14747, [2588, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 95⟩, 48, 2997, 18797, [2422, 2458, 2617, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 14585, 14747, [2493, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 14666, 14666, [2659]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 15 4 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg10

end Layer89
end

end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg11
abbrev u : Bank := ⟨bankAt 1 16198,16198⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨68, 0, 1⟩, 11453, 11453, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 1473⟩, 11453, 11453, [2659]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨746, 18330, 25896, 210574⟩
def ps5 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 14⟩, 7, 11453, 11453, [2420, 2446, 2561, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 11453, 11453, [2437, 2540, 2659]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1074, 24562, 62022, 826098⟩
def ps11 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 52⟩, 26, 11706, 11706, [2418, 2436, 2516, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 40⟩, 20, 11579, 11579, [2431, 2507, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 19⟩, 10, 11453, 11453, [2416, 2425, 2464, 2636, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 11453, 11453, [2421, 2452, 2589, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11453, 11453, [2659]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 7 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg11

end Layer89
end

end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg12
abbrev u : Bank := ⟨bankAt 1 13332,13332⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨68, 0, 1⟩, 9427, 9427, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 1213⟩, 9427, 9427, [2659]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨746, 14972, 20792, 133320⟩
def ps5 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 6, 9479, 9479, [2418, 2436, 2515, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 11⟩, 6, 9427, 9427, [2450, 2611, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 11⟩, 6, 9427, 9427, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 9427, 9427, [2435, 2529, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 1⟩, 1, 9427, 9427, [2439, 2550, 2659]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1238, 20056, 54074, 546612⟩
def ps11 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 42⟩, 21, 9791, 9791, [2417, 2431, 2492, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 42⟩, 21, 9583, 9583, [2442, 2567, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 42⟩, 21, 9479, 9479, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 37⟩, 19, 9583, 9583, [2417, 2430, 2487, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 37⟩, 19, 9479, 9479, [2625, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 19⟩, 10, 9479, 9479, [2426, 2479, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 19⟩, 10, 9427, 9427, [2430, 2502, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 2⟩, 1, 9427, 9427, [2417, 2430, 2488, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 2⟩, 1, 9427, 9427, [2433, 2517, 2659]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 9427, 9427, [2437, 2539, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 9427, 9427, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9427, 9427, [2659]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 8 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg12

end Layer89
end

end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg13
abbrev u : Bank := ⟨bankAt 1 9868,9868⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨68, 0, 1⟩, 6977, 6977, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 898⟩, 6977, 6977, [2659]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨746, 11016, 15090, 69076⟩
def ps5 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 8⟩, 4, 7169, 7169, [2420, 2446, 2561, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 8⟩, 4, 7054, 7054, [2425, 2474, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 8⟩, 4, 7015, 7015, [2416, 2425, 2464, 2636, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 8⟩, 4, 6977, 6977, [2493, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 7092, 7092, [2431, 2507, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 7016, 7016, [2444, 2578, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 6977, 6977, [2443, 2573, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 6977, 6977, [2538, 2659]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1238, 14788, 42456, 296040⟩
def ps11 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 31⟩, 16, 7671, 7671, [2423, 2463, 2639, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 31⟩, 16, 7323, 7323, [2419, 2441, 2539, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 31⟩, 16, 7169, 7169, [2440, 2556, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 31⟩, 16, 7054, 7054, [2441, 2561, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 31⟩, 16, 7015, 7015, [2554, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 18⟩, 9, 7246, 7246, [2437, 2540, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 18⟩, 9, 7093, 7093, [2448, 2600, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 18⟩, 9, 7016, 7016, [2448, 2600, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 18⟩, 9, 6977, 6977, [2542, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 5⟩, 3, 7092, 7092, [2419, 2441, 2538, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 5⟩, 3, 7016, 7016, [2438, 2545, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 5⟩, 3, 6977, 6977, [2417, 2430, 2488, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 5⟩, 3, 6977, 6977, [2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 7054, 7054, [2453, 2628, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 7015, 7015, [2440, 2556, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 6977, 6977, [2523, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 6977, 6977, [2478, 2659]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 8 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg13

end Layer89
end

end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg10
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3426 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 79695 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 346946 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 3019658 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3426, 79695, 346946, 3019658⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 2140 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 50741 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 214518 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1885636 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨2140, 50741, 214518, 1885636⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2738 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 63638 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 273482 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 2340200 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2738, 63638, 273482, 2340200⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1912 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 47164 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 198391 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1886390 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1912, 47164, 198391, 1886390⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 2126 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 48544 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 203713 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 1623658 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨2126, 48544, 203713, 1623658⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1468 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1730⟩, ⟨11, 909090910, 2312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 37571 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 46896⟩, ⟨11, 909090910, 56900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 155127 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 175034⟩, ⟨11, 909090910, 222632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 1555524 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1659360⟩, ⟨11, 909090910, 2323104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1468, 37571, 155127, 1555524⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg10
namespace Reg11
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 2995 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 58510 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 243374 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1924764 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨2995, 58510, 243374, 1924764⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1710 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 33934 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 131023 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1039175 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1710, 33934, 131023, 1039175⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2308 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 44793 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 180651 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1394156 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2308, 44793, 180651, 1394156⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1482 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 31142 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 118435 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1039764 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1482, 31142, 118435, 1039764⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1695 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 31765 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 120521 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 834589 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1695, 31765, 120521, 834589⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1038 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 23078 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18330⟩, ⟨11, 909090910, 24562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 82042 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 25896⟩, ⟨11, 909090910, 62022⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 781381 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 210574⟩, ⟨11, 909090910, 826098⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1038, 23078, 82042, 781381⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg11
namespace Reg12
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3013 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 51279 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 214921 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1557662 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3013, 51279, 214921, 1557662⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1728 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 29465 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 115232 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 828765 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1728, 29465, 115232, 828765⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2326 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 39038 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 158972 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1120938 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2326, 39038, 158972, 1120938⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1500 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 27168 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 104877 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 829250 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1500, 27168, 104877, 829250⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1713 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 27313 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 104921 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 660378 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1713, 27313, 104921, 660378⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1056 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 20068 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14972⟩, ⟨11, 909090910, 20056⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 72817 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20792⟩, ⟨11, 909090910, 54074⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 616584 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 133320⟩, ⟨11, 909090910, 546612⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1056, 20068, 72817, 616584⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg12
namespace Reg13
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3013 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 42589 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 180452 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1132218 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3013, 42589, 180452, 1132218⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1728 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 24114 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 96068 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 592707 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1728, 24114, 96068, 592707⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2326 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 32133 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 132691 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 808966 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2326, 32133, 132691, 808966⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1500 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 22415 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 88410 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 593066 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1500, 22415, 88410, 593066⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1713 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 21983 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 85988 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 468072 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1713, 21983, 85988, 468072⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1056 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 746⟩, ⟨11, 909090910, 1238⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 16480 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 11016⟩, ⟨11, 909090910, 14788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 61589 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15090⟩, ⟨11, 909090910, 42456⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 435657 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 69076⟩, ⟨11, 909090910, 296040⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1056, 16480, 61589, 435657⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg13

end Layer89
end

end
