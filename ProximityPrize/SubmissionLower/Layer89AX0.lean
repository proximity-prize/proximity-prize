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
namespace AX0
abbrev u : Bank := ⟨helperBank 4,77174⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def ps90 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 83⟩, 83, 18992, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 14⟩, 14, 77174, 77174, [2404, 2408, 2422, 2472, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok90 : Entries u 77174 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 77174 168830 3 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps96 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 93⟩, 93, 19895, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 24⟩, 24, 77174, 77174, [2406, 2417, 2456, 2595, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok96 : Entries u 77174 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 77174 179970 3 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps120 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 113⟩, 113, 21705, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 44⟩, 44, 18389, 77174, [2406, 2417, 2456, 2595, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok120 : Entries u 77174 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 77174 202250 3 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps144 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 126⟩, 126, 22910, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 57⟩, 57, 18992, 77174, [2414, 2453, 2593, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 77174, 77174, [2576, 2599]⟩]
theorem ok144 : Entries u 77174 144 81 ps144 := by decide +kernel
theorem guard144 : ∀e∈es, Guard u 77174 216732 3 ps144 e := by decide +kernel
theorem go144 : u.Fit 144 := by decide +kernel
def ps168 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 142⟩, 142, 24116, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 73⟩, 73, 20498, 77174, [2408, 2425, 2486, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 3⟩, 3, 77174, 77174, [2423, 2495, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok168 : Entries u 77174 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 77174 234556 4 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps180 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 173⟩, 173, 26528, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 104⟩, 104, 23212, 77174, [2522, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 35⟩, 35, 77174, 77174, [2405, 2412, 2437, 2526, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok180 : Entries u 77174 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 77174 269398 4 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps198 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 229⟩, 229, 30147, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 160⟩, 160, 27434, 77174, [2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 91⟩, 91, 28037, 77174, [2408, 2426, 2490, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 21⟩, 21, 77174, 77174, [2534, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 77174, 77174, [2599]⟩]
theorem ok198 : Entries u 77174 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 77174 331782 5 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
end AX0

end Layer89
end
