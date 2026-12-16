import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89AxisRound
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace AX3
abbrev u : Bank := ⟨helperBank 4,77174⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def ps114 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 14⟩, 14, 32945, 77174, [2406, 2417, 2456, 2595, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 14⟩, 14, 32945, 77174, [2404, 2408, 2422, 2472, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 14⟩, 14, 32945, 77174, [2576, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 32945, 77174, [2599]⟩]
theorem ok114 : Entries u 32945 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 32945 47427 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps150 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 33⟩, 33, 32945, 77174, [2404, 2408, 2422, 2472, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 33⟩, 33, 32945, 77174, [2417, 2467, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 33⟩, 33, 32945, 77174, [2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 3⟩, 3, 32945, 77174, [2528, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 32945, 77174, [2599]⟩]
theorem ok150 : Entries u 32945 150 81 ps150 := by decide +kernel
theorem guard150 : ∀e∈es, Guard u 32945 68593 3 ps150 e := by decide +kernel
theorem go150 : u.Fit 150 := by decide +kernel
def ps186 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 59⟩, 59, 32945, 77174, [2405, 2413, 2441, 2541, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 59⟩, 59, 32945, 77174, [2404, 2407, 2418, 2457, 2595, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 59⟩, 59, 32945, 77174, [2531, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 29⟩, 29, 32945, 77174, [2445, 2596, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 32945, 77174, [2581, 2599]⟩]
theorem ok186 : Entries u 32945 186 81 ps186 := by decide +kernel
theorem guard186 : ∀e∈es, Guard u 32945 97557 3 ps186 e := by decide +kernel
theorem go186 : u.Fit 186 := by decide +kernel
def ps222 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 95⟩, 95, 31143, 77174, [2406, 2416, 2452, 2580, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 95⟩, 95, 31015, 77174, [2404, 2408, 2422, 2472, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 95⟩, 95, 32945, 77174, [2494, 2599]⟩, ⟨⟨2, 1, 19⟩, ⟨2, 2, 65⟩, 65, 32945, 77174, [2404, 2407, 2418, 2457, 2595, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 65⟩, 65, 32945, 77174, [2478, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 35⟩, 35, 32945, 77174, [2450, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 6⟩, 6, 32945, 77174, [2526, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 32945, 77174, [2599]⟩]
theorem ok222 : Entries u 32945 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 32945 137661 5 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
end AX3

end Layer89
end
