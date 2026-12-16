import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg10
abbrev u : Bank := ⟨bankAt 1 15796,15796⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 11169, 11169, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1437⟩, 11169, 11169, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨2021, 40777, 153892, 1421640⟩
def ps5 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 91⟩, 46, 2482, 11169, [2418, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 73⟩, 37, 3309, 11169, [2396, 2409, 2468, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 58⟩, 29, 11169, 11169, [2394, 2398, 2416, 2498, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 30⟩, 15, 11169, 11169, [2396, 2410, 2473, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 11169, 11169, [2420, 2544, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 56⟩, 28, 11169, 11169, [2397, 2415, 2497, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 11169, 11169, [2434, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 11169, 11169, [2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 9 3 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨2689, 48960, 195528, 2006092⟩
def ps11 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 128⟩, 64, 2482, 11169, [2403, 2448, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 101⟩, 51, 3159, 14216, [2396, 2409, 2468, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 92⟩, 46, 14216, 14216, [2397, 2416, 2502, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 68⟩, 34, 11169, 11169, [2395, 2404, 2445, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 38⟩, 19, 11169, 11169, [2395, 2404, 2445, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 3⟩, 2, 11169, 11169, [2394, 2399, 2422, 2526, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 11169, 11169, [2501, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 105⟩, 53, 3159, 14216, [2396, 2410, 2473, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 27⟩, 14, 11169, 11169, [2396, 2410, 2473, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 11169, 11169, [2483, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 11169, 11169, [2458, 2619]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 12 3 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg10

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg11
abbrev u : Bank := ⟨bankAt 1 15266,15266⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 10795, 10795, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1388⟩, 10795, 10795, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨927, 20109, 41932, 442714⟩
def ps5 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 30⟩, 15, 10795, 10795, [2394, 2399, 2421, 2521, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 16⟩, 8, 10795, 10795, [2397, 2416, 2502, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 10795, 10795, [2405, 2459, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10795, 10795, [2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 3 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1428, 26622, 79370, 1038088⟩
def ps11 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 69⟩, 35, 10795, 10795, [2397, 2415, 2497, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 55⟩, 28, 10795, 10795, [2394, 2398, 2416, 2498, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 41⟩, 21, 10795, 10795, [2397, 2415, 2497, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 24⟩, 12, 10795, 10795, [2396, 2410, 2473, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 5⟩, 3, 10795, 10795, [2397, 2415, 2497, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 10795, 10795, [2459, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10795, 10795, [2619]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 6 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg11

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg12
abbrev u : Bank := ⟨bankAt 1 12762,12762⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 9024, 9024, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 1161⟩, 9024, 9024, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨927, 16770, 34644, 306288⟩
def ps5 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 25⟩, 13, 9024, 9024, [2399, 2426, 2548, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 25⟩, 13, 9024, 9024, [2422, 2555, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 25⟩, 13, 9024, 9024, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 13⟩, 7, 9024, 9024, [2396, 2410, 2473, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 13⟩, 7, 9024, 9024, [2428, 2589, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 13⟩, 7, 9024, 9024, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 1⟩, 1, 9024, 9024, [2402, 2443, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 1⟩, 1, 9024, 9024, [2407, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9024, 9024, [2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 3 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1428, 21947, 67610, 701910⟩
def ps11 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 56⟩, 28, 9024, 9024, [2394, 2399, 2422, 2526, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 56⟩, 28, 9024, 9024, [2411, 2493, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 56⟩, 28, 9024, 9024, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 34⟩, 17, 9024, 9024, [2394, 2399, 2421, 2521, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 34⟩, 17, 9024, 9024, [2425, 2571, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 34⟩, 17, 9024, 9024, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 21⟩, 11, 9024, 9024, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 21⟩, 11, 9024, 9024, [2399, 2426, 2549, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 6⟩, 3, 9024, 9024, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 6⟩, 3, 9024, 9024, [2411, 2493, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨6, 1, 1⟩, 1, 9024, 9024, [2399, 2426, 2549, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 1⟩, 1, 9024, 9024, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9024, 9024, [2562, 2619]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 6 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg12

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg13
abbrev u : Bank := ⟨bankAt 1 9730,9730⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 6880, 6880, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 885⟩, 6880, 6880, [2619]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨927, 12569, 26300, 165410⟩
def ps5 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 18⟩, 9, 6880, 6880, [2399, 2427, 2554, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 18⟩, 9, 6880, 6880, [2399, 2426, 2549, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 18⟩, 9, 6880, 6880, [2421, 2550, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 18⟩, 9, 6880, 6880, [2422, 2555, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 18⟩, 9, 6880, 6880, [2536, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 10⟩, 5, 6880, 6880, [2398, 2421, 2525, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 10⟩, 5, 6880, 6880, [2405, 2460, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 10⟩, 5, 6880, 6880, [2399, 2426, 2548, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 10⟩, 5, 6880, 6880, [2480, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 6880, 6880, [2397, 2416, 2502, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 6880, 6880, [2412, 2499, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 1⟩, 1, 6880, 6880, [2416, 2521, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 1⟩, 1, 6880, 6880, [2517, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 6880, 6880, [2597, 2619]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 3 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1428, 16744, 54730, 408660⟩
def ps11 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 43⟩, 22, 6880, 6880, [2405, 2460, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 43⟩, 22, 6880, 6880, [2397, 2415, 2497, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 43⟩, 22, 6880, 6880, [2412, 2499, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 43⟩, 22, 6880, 6880, [2406, 2465, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 43⟩, 22, 6880, 6880, [2503, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 27⟩, 14, 6880, 6880, [2396, 2409, 2468, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 27⟩, 14, 6880, 6880, [2401, 2437, 2600, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 27⟩, 14, 6880, 6880, [2394, 2399, 2421, 2521, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 27⟩, 14, 6880, 6880, [2474, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 19⟩, 10, 6880, 6880, [2399, 2426, 2548, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 19⟩, 10, 6880, 6880, [2411, 2493, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 19⟩, 10, 6880, 6880, [2413, 2505, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 19⟩, 10, 6880, 6880, [2511, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 9⟩, 5, 6880, 6880, [2398, 2420, 2520, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 9⟩, 5, 6880, 6880, [2418, 2533, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 9⟩, 5, 6880, 6880, [2401, 2437, 2601, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 9⟩, 5, 6880, 6880, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 1⟩, 1, 6880, 6880, [2413, 2505, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨6, 1, 1⟩, 1, 6880, 6880, [2405, 2460, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 6880, 6880, [2490, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 6880, 6880, [2419, 2538, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 6880, 6880, [2619]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 6 2 ps11 e := by decide +kernel
theorem go11 : u.Fit 11 := by decide +kernel
end Reg13

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg10
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3508 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 71129 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 307857 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 2790722 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3508, 71129, 307857, 2790722⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 2210 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 44694 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 189266 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1743591 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨2210, 44694, 189266, 1743591⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2763 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 56667 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 243328 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 2260359 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2763, 56667, 243328, 2260359⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 2073 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 41652 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 175651 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1609851 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨2073, 41652, 175651, 1609851⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 2155 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 41142 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 173281 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 1471038 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨2155, 41142, 173281, 1471038⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1635 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 2021⟩, ⟨11, 909090910, 2689⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 32959 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 40777⟩, ⟨11, 909090910, 48960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 136546 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 153892⟩, ⟨11, 909090910, 195528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 1276604 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1421640⟩, ⟨11, 909090910, 2006092⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1635, 32959, 136546, 1276604⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg10
namespace Reg11
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3042 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 61456 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 256996 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 2319460 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3042, 61456, 256996, 2319460⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1744 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 35536 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 140694 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1307463 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1744, 35536, 140694, 1307463⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2297 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 47291 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 193776 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1806893 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2297, 47291, 193776, 1806893⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1607 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 32549 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 127320 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1178211 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1607, 32549, 127320, 1178211⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1689 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 32007 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 124805 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 1044055 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1689, 32007, 124805, 1044055⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1169 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 24030 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 20109⟩, ⟨11, 909090910, 26622⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 88989 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41932⟩, ⟨11, 909090910, 79370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 856145 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 442714⟩, ⟨11, 909090910, 1038088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1169, 24030, 88989, 856145⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg11
namespace Reg12
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3042 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 55050 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 231788 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1901770 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3042, 55050, 231788, 1901770⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1744 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 31566 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 126298 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1055765 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1744, 31566, 126298, 1055765⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2297 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 42289 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 174752 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1473276 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2297, 42289, 174752, 1473276⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1607 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 28837 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 114062 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 947713 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1607, 28837, 114062, 947713⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1689 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 28143 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 110864 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 835562 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1689, 28143, 110864, 835562⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1169 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 21137 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16770⟩, ⟨11, 909090910, 21947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 79388 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 34644⟩, ⟨11, 909090910, 67610⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 678474 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 306288⟩, ⟨11, 909090910, 701910⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1169, 21137, 79388, 678474⟩
theorem L6 (j:Fin 4): Ledger u 2 11 es j 15 (freeShape 6) (N6.get j) := by
  fin_cases j
  · exact L6_0
  · exact L6_1
  · exact L6_2
  · exact L6_3
end Reg12
namespace Reg13
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3042 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 47296 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 201556 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1415715 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3042, 47296, 201556, 1415715⟩
theorem L1 (j:Fin 4): Ledger u 2 11 es j 2 (freeShape 1) (N1.get j) := by
  fin_cases j
  · exact L1_0
  · exact L1_1
  · exact L1_2
  · exact L1_3
theorem L2_0 : Ledger u 2 11 es 0 5 (freeShape 2) 1744 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 26761 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 109159 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 770704 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1744, 26761, 109159, 770704⟩
theorem L2 (j:Fin 4): Ledger u 2 11 es j 5 (freeShape 2) (N2.get j) := by
  fin_cases j
  · exact L2_0
  · exact L2_1
  · exact L2_2
  · exact L2_3
theorem L3_0 : Ledger u 2 11 es 0 3 (freeShape 3) 2297 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 36234 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 152008 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1089022 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2297, 36234, 152008, 1089022⟩
theorem L3 (j:Fin 4): Ledger u 2 11 es j 3 (freeShape 3) (N3.get j) := by
  fin_cases j
  · exact L3_0
  · exact L3_1
  · exact L3_2
  · exact L3_3
theorem L4_0 : Ledger u 2 11 es 0 6 (freeShape 4) 1607 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 24345 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 98302 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 688323 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1607, 24345, 98302, 688323⟩
theorem L4 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 4) (N4.get j) := by
  fin_cases j
  · exact L4_0
  · exact L4_1
  · exact L4_2
  · exact L4_3
theorem L5_0 : Ledger u 2 11 es 0 6 (freeShape 5) 1689 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 23467 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 94276 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 602817 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1689, 23467, 94276, 602817⟩
theorem L5 (j:Fin 4): Ledger u 2 11 es j 6 (freeShape 5) (N5.get j) := by
  fin_cases j
  · exact L5_0
  · exact L5_1
  · exact L5_2
  · exact L5_3
theorem L6_0 : Ledger u 2 11 es 0 15 (freeShape 6) 1169 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 927⟩, ⟨11, 909090910, 1428⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 17637 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 12569⟩, ⟨11, 909090910, 16744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 68056 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 26300⟩, ⟨11, 909090910, 54730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 483050 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 165410⟩, ⟨11, 909090910, 408660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1169, 17637, 68056, 483050⟩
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
