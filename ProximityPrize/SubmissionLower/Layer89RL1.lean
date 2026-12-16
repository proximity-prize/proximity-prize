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
abbrev u : Bank := ⟨bankAt 1 16698,16698⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 11807, 11807, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1519⟩, 11807, 11807, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨1762, 37905, 145028, 1269048⟩
def ps5 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 77⟩, 39, 2152, 15197, [2435, 2582, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 60⟩, 30, 15002, 15002, [2406, 2427, 2517, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 38⟩, 19, 12067, 12067, [2433, 2571, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 11742, 11872, [2417, 2486, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 28⟩, 14, 11872, 11872, [2408, 2437, 2562, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 11742, 11872, [2432, 2566, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 11807, 11807, [2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 11 3 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨2355, 47591, 179206, 1703196⟩
def ps11 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 103⟩, 52, 2478, 15067, [2407, 2433, 2544, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 83⟩, 42, 3261, 14807, [2414, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 61⟩, 31, 12263, 12655, [2406, 2428, 2522, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 39⟩, 20, 11807, 12002, [2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 17⟩, 9, 11742, 11872, [2493, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 11742, 11872, [2568, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 86⟩, 43, 14807, 14807, [2410, 2448, 2611, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 11742, 11872, [2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 11807, 11807, [2619]⟩]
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
abbrev u : Bank := ⟨bankAt 1 13452,13452⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 9511, 9511, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1223⟩, 9511, 9511, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 15456, 22572, 161424⟩
def ps5 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 13⟩, 7, 9511, 9511, [2403, 2411, 2445, 2591, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 9511, 9511, [2411, 2454, 2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 20633, 54568, 578436⟩
def ps11 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 44⟩, 22, 9668, 9668, [2403, 2412, 2450, 2613, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 37⟩, 19, 9616, 9616, [2428, 2545, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 19⟩, 10, 9511, 9511, [2408, 2438, 2567, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 2⟩, 1, 9511, 9511, [2403, 2411, 2445, 2591, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 9511, 9511, [2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9511, 9511, [2619]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 8 2 ps11 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 1 11088,11088⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 7840, 7840, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1009⟩, 7840, 7840, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 12758, 18688, 110880⟩
def ps5 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 6, 7883, 7883, [2406, 2427, 2517, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 11⟩, 6, 7840, 7840, [2424, 2523, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 11⟩, 6, 7840, 7840, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 7840, 7840, [2409, 2443, 2589, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 1⟩, 1, 7840, 7840, [2435, 2582, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 1⟩, 1, 7840, 7840, [2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 16933, 46632, 388080⟩
def ps11 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 36⟩, 18, 8100, 8100, [2405, 2422, 2494, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 36⟩, 18, 7970, 7970, [2416, 2480, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 36⟩, 18, 7883, 7883, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 33⟩, 17, 7970, 7970, [2402, 2406, 2423, 2496, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 33⟩, 17, 7883, 7883, [2582, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 18⟩, 9, 7926, 7926, [2414, 2470, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 18⟩, 9, 7883, 7883, [2440, 2609, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 18⟩, 9, 7840, 7840, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 4⟩, 2, 7840, 7840, [2404, 2417, 2472, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 4⟩, 2, 7840, 7840, [2439, 2604, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 4⟩, 2, 7840, 7840, [2619]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 7840, 7840, [2402, 2406, 2423, 2496, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 7840, 7840, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 7840, 7840, [2619]⟩]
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
abbrev u : Bank := ⟨bankAt 1 8372,8372⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 5919, 5919, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 762⟩, 5919, 5919, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 9708, 14452, 66976⟩
def ps5 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 9⟩, 5, 6115, 6115, [2421, 2507, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 9⟩, 5, 6016, 6016, [2410, 2449, 2616, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 9⟩, 5, 5984, 5984, [2426, 2533, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 9⟩, 5, 5951, 5951, [2416, 2481, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 9⟩, 5, 5919, 5919, [2521, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 6017, 6017, [2411, 2454, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 5952, 5952, [2409, 2443, 2588, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨2, 1, 1⟩, 1, 5951, 5951, [2432, 2566, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨2, 1, 1⟩, 1, 5919, 5919, [2433, 2571, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 1⟩, 1, 5919, 5919, [2556, 2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 5 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 12881, 37288, 226044⟩
def ps11 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 28⟩, 14, 6442, 6442, [2422, 2512, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 28⟩, 14, 6213, 6213, [2404, 2416, 2468, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 28⟩, 14, 6082, 6082, [2412, 2459, 2619]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 28⟩, 14, 6016, 6016, [2436, 2588, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 28⟩, 14, 5951, 5951, [2408, 2438, 2567, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 17⟩, 9, 6148, 6148, [2429, 2550, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 17⟩, 9, 6049, 6049, [2425, 2528, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 17⟩, 9, 5952, 5952, [2407, 2433, 2544, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 17⟩, 9, 5919, 5919, [2475, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 6⟩, 3, 6049, 6049, [2408, 2438, 2566, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 6⟩, 3, 5984, 5984, [2413, 2464, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 6⟩, 3, 5951, 5951, [2406, 2428, 2522, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 6⟩, 3, 5919, 5919, [2495, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 5984, 5984, [2428, 2545, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 1⟩, 1, 5952, 5952, [2440, 2609, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 1⟩, 1, 5919, 5919, [2409, 2444, 2594, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 5919, 5919, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 5919, 5919, [2410, 2449, 2616, 2619]⟩]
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
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3489 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 66856 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 291756 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 2256051 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3489, 66856, 291756, 2256051⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 2128 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 42066 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 178120 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1446957 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨2128, 42066, 178120, 1446957⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2713 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 53006 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 228963 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1832529 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2713, 53006, 228963, 1832529⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1993 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 39248 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 166167 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1342215 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1993, 39248, 166167, 1342215⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 2105 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 39880 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 167956 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 1253665 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨2105, 39880, 167956, 1253665⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1495 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 31156 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 37905⟩, ⟨11, 909090910, 47591⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 129176 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 145028⟩, ⟨11, 909090910, 179206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 1145381 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1269048⟩, ⟨11, 909090910, 1703196⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1495, 31156, 129176, 1145381⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg10
namespace Reg11
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3069 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 50689 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 211913 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1472627 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 50689, 211913, 1472627⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1708 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 29145 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 113208 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 820816 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 29145, 113208, 820816⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2293 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 38708 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 157580 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1131435 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 38708, 157580, 1131435⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1573 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 26670 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 102653 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 736435 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 26670, 102653, 736435⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1685 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 27008 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 103310 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 665099 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 27008, 103310, 665099⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1076 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 19769 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15456⟩, ⟨11, 909090910, 20633⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 71111 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 22572⟩, ⟨11, 909090910, 54568⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 577865 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 161424⟩, ⟨11, 909090910, 578436⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 19769, 71111, 577865⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg11
namespace Reg12
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3069 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 44748 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 188391 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1197504 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 44748, 188391, 1197504⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1708 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 25568 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 100561 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 660240 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 25568, 100561, 660240⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2293 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 34128 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 140219 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 916272 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 34128, 140219, 916272⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1573 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 23344 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 91022 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 590688 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 23344, 91022, 590688⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1685 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 23466 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 90856 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 531888 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 23466, 90856, 531888⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1076 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 17310 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12758⟩, ⟨11, 909090910, 16933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 63449 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 18688⟩, ⟨11, 909090910, 46632⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 459984 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 110880⟩, ⟨11, 909090910, 388080⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 17310, 63449, 459984⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg12
namespace Reg13
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3069 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 37958 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 161410 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 891846 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 37958, 161410, 891846⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1708 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 21495 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 86074 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 486184 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 21495, 86074, 486184⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2293 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 28902 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 120316 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 679501 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 28902, 120316, 679501⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1573 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 19559 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 77704 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 433669 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 19559, 77704, 433669⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1685 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 19435 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 76591 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 389272 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 19435, 76591, 389272⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1076 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 760⟩, ⟨11, 909090910, 1261⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 14521 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 9708⟩, ⟨11, 909090910, 12881⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 54690 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 14452⟩, ⟨11, 909090910, 37288⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 334981 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 66976⟩, ⟨11, 909090910, 226044⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 14521, 54690, 334981⟩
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
