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
namespace AX1
abbrev u : Bank := ⟨helperBank 4,77174⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def ps96 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 9⟩, 9, 49945, 77174, [2405, 2412, 2437, 2526, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49945, 77174, [2599]⟩]
theorem ok96 : Entries u 49945 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 49945 58857 2 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps114 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 21⟩, 21, 49945, 77174, [2409, 2430, 2505, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49945, 77174, [2599]⟩]
theorem ok114 : Entries u 49945 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 49945 72225 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps138 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 38⟩, 38, 49945, 77174, [2408, 2426, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49945, 77174, [2599]⟩]
theorem ok138 : Entries u 49945 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 49945 91163 2 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps174 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 62⟩, 62, 23997, 77174, [2406, 2416, 2452, 2580, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 17⟩, 17, 49945, 77174, [2572, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 49945, 77174, [2599]⟩]
theorem ok174 : Entries u 49945 174 81 ps174 := by decide +kernel
theorem guard174 : ∀e∈es, Guard u 49945 117899 3 ps174 e := by decide +kernel
theorem go174 : u.Fit 174 := by decide +kernel
def ps204 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 87⟩, 87, 26142, 77174, [2407, 2421, 2471, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 42⟩, 42, 49945, 77174, [2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 49945, 77174, [2599]⟩]
theorem ok204 : Entries u 49945 204 81 ps204 := by decide +kernel
theorem guard204 : ∀e∈es, Guard u 49945 145749 3 ps204 e := by decide +kernel
theorem go204 : u.Fit 204 := by decide +kernel
def ps234 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 130⟩, 130, 30435, 77174, [2408, 2426, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 85⟩, 85, 49945, 77174, [2406, 2417, 2456, 2595, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 40⟩, 40, 49945, 77174, [2497, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 49945, 77174, [2581, 2599]⟩]
theorem ok234 : Entries u 49945 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 49945 193651 4 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
end AX1

end Layer89
end
