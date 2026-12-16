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
namespace Reg41
abbrev u : Bank := ⟨bankAt 4 102954,77174⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨26, 0, 1⟩, 72798, 72798, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 515⟩, 72798, 72798, [2599]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5069, 117436, 168851, 1338402⟩
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 14⟩, 7, 72798, 72798, [2407, 2422, 2475, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 72798, 72798, [2418, 2472, 2599]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6183, 136374, 287012, 3088620⟩
def ps121 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 31⟩, 16, 73400, 73400, [2405, 2412, 2437, 2525, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 17⟩, 9, 72798, 72798, [2408, 2426, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 72798, 72798, [2410, 2435, 2524, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 72798, 72798, [2599]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨8411, 170908, 482782, 6280194⟩
def ps151 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 62⟩, 31, 75366, 75366, [2407, 2421, 2471, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 55⟩, 28, 74305, 74305, [2428, 2518, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 35⟩, 18, 73099, 73099, [2413, 2449, 2577, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 15⟩, 8, 72798, 72798, [2405, 2413, 2441, 2541, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 72798, 72798, [2422, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 72798, 72798, [2599]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 8 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11753, 217696, 744449, 10604262⟩
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 104⟩, 52, 77174, 77174, [2406, 2417, 2456, 2595, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 86⟩, 43, 76873, 76873, [2425, 2503, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 66⟩, 33, 74305, 74305, [2412, 2444, 2558, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 46⟩, 23, 73400, 73400, [2405, 2413, 2441, 2541, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 26⟩, 13, 72798, 72798, [2405, 2413, 2441, 2541, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 5⟩, 3, 72798, 72798, [2410, 2435, 2524, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 72798, 72798, [2455, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 11⟩, 6, 72798, 72798, [2511, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 72798, 72798, [2546, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 72798, 72798, [2599]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 11 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨12867, 250002, 926933, 13589928⟩
def ps200 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 133⟩, 67, 77174, 77174, [2408, 2426, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 122⟩, 61, 77174, 77174, [2436, 2554, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 102⟩, 51, 77174, 77174, [2420, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 82⟩, 41, 74908, 74908, [2410, 2435, 2524, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 62⟩, 31, 73702, 73702, [2406, 2416, 2452, 2580, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 41⟩, 21, 73099, 73099, [2406, 2416, 2452, 2580, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 21⟩, 11, 72798, 72798, [2414, 2453, 2593, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨9, 1, 1⟩, 1, 72798, 72798, [2429, 2522, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 40⟩, 20, 72798, 72798, [2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 2, 1⟩, 1, 72798, 72798, [2489, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 72798, 72798, [2599]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 12 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg41

end Layer89
end
