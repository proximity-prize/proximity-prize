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
abbrev u : Bank := ⟨bankAt 1 18276,18276⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 12923, 12923, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 1662⟩, 12923, 12923, [2599]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨1762, 41562, 156776, 1388976⟩
def ps5 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 77⟩, 39, 2166, 16448, [2407, 2412, 2434, 2529, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 63⟩, 32, 2872, 12923, [2411, 2433, 2528, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 37⟩, 19, 12923, 12923, [2409, 2422, 2479, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 12923, 12923, [2418, 2470, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 31⟩, 16, 12923, 12923, [2410, 2428, 2506, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 12923, 12923, [2433, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 12923, 12923, [2599]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 8 3 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨2355, 51415, 196368, 1973808⟩
def ps11 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 109⟩, 55, 2437, 16448, [2429, 2530, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 89⟩, 45, 4308, 12923, [2409, 2422, 2478, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 67⟩, 34, 12923, 12923, [2408, 2417, 2456, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 32⟩, 16, 12923, 12923, [2407, 2412, 2433, 2524, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 12923, 12923, [2439, 2584, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 90⟩, 45, 3249, 16448, [2407, 2411, 2428, 2502, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 12923, 12923, [2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 12923, 12923, [2599]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 10 3 ps11 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 1 14692,14692⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 10389, 10389, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 1336⟩, 10389, 10389, [2599]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 16863, 24572, 190996⟩
def ps5 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 14⟩, 7, 10389, 10389, [2410, 2427, 2501, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 10389, 10389, [2419, 2476, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10389, 10389, [2599]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 2 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 22374, 59528, 675832⟩
def ps11 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 47⟩, 24, 10389, 10389, [2407, 2411, 2429, 2507, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 34⟩, 17, 10389, 10389, [2409, 2422, 2479, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 19⟩, 10, 10389, 10389, [2410, 2427, 2501, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 2⟩, 1, 10389, 10389, [2410, 2428, 2506, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 10389, 10389, [2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10389, 10389, [2599]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 5 2 ps11 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 1 12106,12106⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 8560, 8560, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 1101⟩, 8560, 8560, [2599]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 13776, 19706, 121060⟩
def ps5 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 6, 8560, 8560, [2408, 2416, 2451, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 11⟩, 6, 8560, 8560, [2432, 2546, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 11⟩, 6, 8560, 8560, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 8560, 8560, [2417, 2465, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 1⟩, 1, 8560, 8560, [2410, 2427, 2501, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8560, 8560, [2599]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 2 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 18452, 49944, 460028⟩
def ps11 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 39⟩, 20, 8560, 8560, [2411, 2433, 2528, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 39⟩, 20, 8560, 8560, [2428, 2525, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 39⟩, 20, 8560, 8560, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 28⟩, 14, 8560, 8560, [2408, 2416, 2451, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 28⟩, 14, 8560, 8560, [2432, 2546, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 28⟩, 14, 8560, 8560, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 17⟩, 9, 8560, 8560, [2411, 2433, 2528, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 17⟩, 9, 8560, 8560, [2443, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 17⟩, 9, 8560, 8560, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 3⟩, 2, 8560, 8560, [2407, 2411, 2429, 2507, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 3⟩, 2, 8560, 8560, [2412, 2438, 2551, 2599]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 8560, 8560, [2416, 2459, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 8560, 8560, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8560, 8560, [2599]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 5 2 ps11 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 1 9012,9012⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨70, 0, 1⟩, 6372, 6372, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 820⟩, 6372, 6372, [2599]⟩
theorem ordok : OrdinaryOK u 11 prA prB := by decide +kernel
abbrev c5 : Four := ⟨760, 10348, 15092, 72096⟩
def ps5 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 9⟩, 5, 6372, 6372, [2417, 2465, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 9⟩, 5, 6372, 6372, [2413, 2444, 2579, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 9⟩, 5, 6372, 6372, [2434, 2557, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 9⟩, 5, 6372, 6372, [2431, 2541, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 9⟩, 5, 6372, 6372, [2545, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 6372, 6372, [2413, 2444, 2579, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 6372, 6372, [2417, 2465, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 6372, 6372, [2407, 2411, 2429, 2507, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 6372, 6372, [2486, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 6372, 6372, [2599]⟩]
theorem ok5 : Entries4 u 5 2 ps5 := by decide +kernel
theorem guard5 : ∀e∈es, Guard4 u c5 2 2 ps5 e := by decide +kernel
theorem go5 : u.Fit 5 := by decide +kernel
abbrev c11 : Four := ⟨1261, 13855, 39848, 261348⟩
def ps11 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 30⟩, 15, 6372, 6372, [2421, 2486, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 30⟩, 15, 6372, 6372, [2410, 2427, 2501, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 30⟩, 15, 6372, 6372, [2424, 2502, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 30⟩, 15, 6372, 6372, [2415, 2454, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 30⟩, 15, 6372, 6372, [2514, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 22⟩, 11, 6372, 6372, [2411, 2433, 2529, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 22⟩, 11, 6372, 6372, [2408, 2416, 2451, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨2, 1, 22⟩, 11, 6372, 6372, [2428, 2524, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨2, 1, 22⟩, 11, 6372, 6372, [2428, 2524, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 22⟩, 11, 6372, 6372, [2542, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 14⟩, 7, 6372, 6372, [2408, 2416, 2451, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 14⟩, 7, 6372, 6372, [2411, 2433, 2528, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨3, 1, 14⟩, 7, 6372, 6372, [2439, 2584, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨3, 1, 14⟩, 7, 6372, 6372, [2447, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 14⟩, 7, 6372, 6372, [2579, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 6⟩, 3, 6372, 6372, [2410, 2427, 2501, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 6⟩, 3, 6372, 6372, [2421, 2486, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 6⟩, 3, 6372, 6372, [2421, 2487, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 6⟩, 3, 6372, 6372, [2521, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 6372, 6372, [2434, 2557, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 6372, 6372, [2410, 2427, 2501, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 6372, 6372, [2475, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 6372, 6372, [2434, 2557, 2599]⟩]
theorem ok11 : Entries4 u 11 2 ps11 := by decide +kernel
theorem guard11 : ∀e∈es, Guard4 u c11 5 2 ps11 e := by decide +kernel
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
theorem L1_0 : Ledger u 2 11 es 0 2 (freeShape 1) 3489 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1762⟩, ⟨11, 909090910, 2355⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 72407 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 315505 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 2577580 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3489, 72407, 315505, 2577580⟩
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
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 45650 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 192841 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 1649492 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨2128, 45650, 192841, 1649492⟩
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
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 57456 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 247725 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 2092989 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2713, 57456, 247725, 2092989⟩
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
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 42593 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 179883 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 1526987 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1993, 42593, 179883, 1526987⟩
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
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 43252 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 181692 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 1417331 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨2105, 43252, 181692, 1417331⟩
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
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 33918 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 41562⟩, ⟨11, 909090910, 51415⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 140220 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 156776⟩, ⟨11, 909090910, 196368⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 1310998 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 1388976⟩, ⟨11, 909090910, 1973808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1495, 33918, 140220, 1310998⟩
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
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 54661 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 228334 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1695056 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 54661, 228334, 1695056⟩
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
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 31489 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 122157 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 948969 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 31489, 122157, 948969⟩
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
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 41774 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 169894 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1305495 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 41774, 169894, 1305495⟩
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
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 28811 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 110740 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 850488 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 28811, 110740, 850488⟩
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
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 29145 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 111300 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 762336 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 29145, 111300, 762336⟩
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
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 21450 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 16863⟩, ⟨11, 909090910, 22374⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 77094 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 24572⟩, ⟨11, 909090910, 59528⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 676855 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 190996⟩, ⟨11, 909090910, 675832⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 21450, 77094, 676855⟩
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
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 48135 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 202320 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1375241 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 48135, 202320, 1375241⟩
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
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 27549 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 108038 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 760476 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 27549, 108038, 760476⟩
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
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 36737 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 150619 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 1054249 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 36737, 150619, 1054249⟩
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
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 25145 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 97734 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 679330 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 25145, 97734, 679330⟩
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
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 25244 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 97393 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 606694 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 25244, 97393, 606694⟩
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
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 18733 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 13776⟩, ⟨11, 909090910, 18452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 68429 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 19706⟩, ⟨11, 909090910, 49944⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 536259 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 121060⟩, ⟨11, 909090910, 460028⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 18733, 68429, 536259⟩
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
theorem L1_1 : Ledger u 2 11 es 1 2 (freeShape 1) 40417 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_2 : Ledger u 2 11 es 2 2 (freeShape 1) 171707 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L1_3 : Ledger u 2 11 es 3 2 (freeShape 1) 1009507 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N1 : Four := ⟨3069, 40417, 171707, 1009507⟩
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
theorem L2_1 : Ledger u 2 11 es 1 5 (freeShape 2) 22925 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_2 : Ledger u 2 11 es 2 5 (freeShape 2) 91658 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L2_3 : Ledger u 2 11 es 3 5 (freeShape 2) 551862 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N2 : Four := ⟨1708, 22925, 91658, 551862⟩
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
theorem L3_1 : Ledger u 2 11 es 1 3 (freeShape 3) 30801 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_2 : Ledger u 2 11 es 2 3 (freeShape 3) 128070 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L3_3 : Ledger u 2 11 es 3 3 (freeShape 3) 770553 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N3 : Four := ⟨2293, 30801, 128070, 770553⟩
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
theorem L4_1 : Ledger u 2 11 es 1 6 (freeShape 4) 20849 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_2 : Ledger u 2 11 es 2 6 (freeShape 4) 82685 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L4_3 : Ledger u 2 11 es 3 6 (freeShape 4) 491454 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N4 : Four := ⟨1573, 20849, 82685, 491454⟩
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
theorem L5_1 : Ledger u 2 11 es 1 6 (freeShape 5) 20667 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_2 : Ledger u 2 11 es 2 6 (freeShape 5) 81266 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L5_3 : Ledger u 2 11 es 3 6 (freeShape 5) 437382 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N5 : Four := ⟨1685, 20667, 81266, 437382⟩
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
theorem L6_1 : Ledger u 2 11 es 1 15 (freeShape 6) 15571 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 10348⟩, ⟨11, 909090910, 13855⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_2 : Ledger u 2 11 es 2 15 (freeShape 6) 58574 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 15092⟩, ⟨11, 909090910, 39848⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
theorem L6_3 : Ledger u 2 11 es 3 15 (freeShape 6) 384948 := by
  refine ⟨⟨10000000000, 5000000000, [⟨5, 2000000000, 72096⟩, ⟨11, 909090910, 261348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl
  · exact ⟨by decide +kernel, c5, ps5, _, _, rfl, ok5, guard5, go5, by decide, by decide⟩
  · exact ⟨by decide +kernel, c11, ps11, _, _, rfl, ok11, guard11, go11, by decide, by decide⟩
def N6 : Four := ⟨1076, 15571, 58574, 384948⟩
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
