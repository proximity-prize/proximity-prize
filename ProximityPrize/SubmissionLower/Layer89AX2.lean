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
namespace AX2
abbrev u : Bank := ⟨helperBank 4,77174⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def ps102 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 11, 40745, 77174, [2409, 2430, 2505, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 11⟩, 11, 40745, 77174, [2428, 2518, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 40745, 77174, [2599]⟩]
theorem ok102 : Entries u 40745 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 40745 51885 2 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps126 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 24⟩, 24, 40745, 77174, [2407, 2421, 2471, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 24⟩, 24, 40745, 77174, [2426, 2508, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 40745, 77174, [2599]⟩]
theorem ok126 : Entries u 40745 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 40745 66367 2 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps156 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 44⟩, 44, 40745, 77174, [2406, 2416, 2452, 2580, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 44⟩, 44, 40745, 77174, [2422, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 7⟩, 7, 40745, 77174, [2582, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 40745, 77174, [2599]⟩]
theorem ok156 : Entries u 40745 156 81 ps156 := by decide +kernel
theorem guard156 : ∀e∈es, Guard u 40745 88647 3 ps156 e := by decide +kernel
theorem go156 : u.Fit 156 := by decide +kernel
def ps192 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 71⟩, 71, 26420, 77174, [2405, 2412, 2437, 2526, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 71⟩, 71, 27374, 77174, [2415, 2457, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 34⟩, 34, 40745, 77174, [2480, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 40745, 77174, [2599]⟩]
theorem ok192 : Entries u 40745 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 40745 118725 3 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps228 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 112⟩, 112, 30081, 77174, [2405, 2412, 2437, 2526, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 112⟩, 112, 30717, 77174, [2413, 2448, 2573, 2599]⟩, ⟨⟨2, 1, 7⟩, ⟨2, 2, 75⟩, 75, 40745, 77174, [2407, 2421, 2471, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 75⟩, 75, 40745, 77174, [2591, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 38⟩, 38, 40745, 77174, [2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 2⟩, 2, 40745, 77174, [2560, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 40745, 77174, [2599]⟩]
theorem ok228 : Entries u 40745 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 40745 164399 5 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
end AX2

end Layer89
end
