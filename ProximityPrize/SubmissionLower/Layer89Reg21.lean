import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89Four
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg21
abbrev u : Bank := ⟨bankAt 2 15454,15454⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 10927, 10927, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 644⟩, 10927, 10927, [2599]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨887, 17404, 24324, 154540⟩
def ps8 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 11⟩, 6, 10927, 10927, [2405, 2413, 2445, 2575, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 10927, 10927, [2423, 2505, 2599]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1082, 20524, 42439, 401804⟩
def ps12 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 27⟩, 14, 10987, 10987, [2406, 2419, 2471, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 14⟩, 7, 10927, 10927, [2405, 2413, 2446, 2579, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 10927, 10927, [2412, 2448, 2594, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10927, 10927, [2599]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 6 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1472, 24229, 65364, 695430⟩
def ps16 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 46⟩, 23, 11108, 11108, [2406, 2418, 2467, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 39⟩, 20, 11047, 11047, [2428, 2530, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 22⟩, 11, 10927, 10927, [2412, 2449, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 5⟩, 3, 10927, 10927, [2405, 2413, 2446, 2579, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 10927, 10927, [2457, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10927, 10927, [2599]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 8 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2057, 34369, 121108, 1499038⟩
def ps24 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 98⟩, 49, 12375, 12375, [2408, 2428, 2509, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 85⟩, 43, 11591, 11591, [2433, 2556, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 67⟩, 34, 11168, 11168, [2414, 2459, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 50⟩, 25, 11047, 11047, [2406, 2418, 2467, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 33⟩, 17, 10987, 10987, [2404, 2408, 2425, 2494, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 15⟩, 8, 10927, 10927, [2408, 2428, 2510, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 10927, 10927, [2430, 2541, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 18⟩, 9, 10927, 10927, [2510, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 10927, 10927, [2530, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 10927, 10927, [2599]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 11 3 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg21

end Layer89
end
