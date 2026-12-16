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
namespace Reg31
abbrev u : Bank := ⟨bankAt 3 33406,33406⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨30, 0, 1⟩, 23621, 23621, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 548⟩, 23621, 23621, [2599]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1815, 37795, 53371, 367466⟩
def ps27 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 12⟩, 6, 23621, 23621, [2408, 2427, 2498, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 23621, 23621, [2423, 2498, 2599]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2613, 44977, 102033, 968774⟩
def ps36 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 30⟩, 15, 23751, 23751, [2406, 2417, 2458, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 20⟩, 10, 23621, 23621, [2421, 2488, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 2⟩, 1, 23621, 23621, [2408, 2427, 2498, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 23621, 23621, [2471, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23621, 23621, [2599]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 7 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3012, 56548, 162664, 1937548⟩
def ps47 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 59⟩, 30, 24404, 24404, [2407, 2422, 2478, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 53⟩, 27, 24142, 24142, [2430, 2532, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 35⟩, 18, 23751, 23751, [2415, 2460, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 17⟩, 9, 23621, 23621, [2406, 2418, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 23621, 23621, [2412, 2446, 2573, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23621, 23621, [2599]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4209, 76498, 273036, 3607848⟩
def ps61 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 109⟩, 55, 27274, 27274, [2410, 2436, 2533, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 96⟩, 48, 25578, 25578, [2433, 2546, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 77⟩, 39, 24403, 24403, [2415, 2460, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 59⟩, 30, 23882, 23882, [2407, 2422, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 41⟩, 21, 23751, 23751, [2404, 2408, 2423, 2479, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 22⟩, 11, 23621, 23621, [2407, 2422, 2478, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 23621, 23621, [2413, 2450, 2589, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 25⟩, 13, 23621, 23621, [2497, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 23621, 23621, [2504, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 23621, 23621, [2599]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 11 3 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg31

end Layer89
end
