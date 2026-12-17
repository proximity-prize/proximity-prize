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
namespace Reg20
abbrev u : Bank := ⟨bankAt 2 26508,26508⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨40, 0, 1⟩, 18743, 18743, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 1105⟩, 18743, 18743, [2659]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨2194, 58216, 217720, 2067624⟩
def ps8 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 79⟩, 40, 2692, 24540, [2439, 2545, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 63⟩, 32, 3520, 24230, [2431, 2503, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 35⟩, 18, 18743, 19260, [2419, 2441, 2533, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 18640, 18846, [2465, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 26⟩, 13, 18846, 18846, [2416, 2425, 2463, 2623, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 18640, 18846, [2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 18743, 18743, [2659]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 11 3 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨2516, 66328, 249884, 2438736⟩
def ps12 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 93⟩, 47, 2899, 24437, [2433, 2514, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 69⟩, 35, 23609, 23919, [2419, 2440, 2529, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 40⟩, 20, 18950, 18950, [2456, 2636, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 18640, 18846, [2479, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 65⟩, 33, 19881, 21124, [2418, 2435, 2506, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 18640, 18846, [2493, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 18743, 18743, [2659]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 13 3 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨2724, 72152, 280176, 2915880⟩
def ps16 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 111⟩, 56, 3106, 24333, [2429, 2493, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 101⟩, 51, 3934, 24022, [2507, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 73⟩, 37, 20192, 21435, [2418, 2434, 2502, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 44⟩, 22, 18950, 18950, [2454, 2625, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 18640, 18846, [2465, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 93⟩, 47, 3727, 24126, [2420, 2445, 2551, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 2, 1⟩, 1, 18640, 18846, [2419, 2440, 2528, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 18743, 18743, [2659]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 14 3 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨3556, 88468, 367248, 4347312⟩
def ps24 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 165⟩, 83, 3727, 23919, [2419, 2440, 2529, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 137⟩, 69, 4867, 23608, [2441, 2556, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 109⟩, 55, 20814, 21539, [2417, 2429, 2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 80⟩, 40, 19157, 19157, [2437, 2535, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 52⟩, 26, 18846, 18846, [2467, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 24⟩, 12, 18743, 18743, [2501, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 18743, 18743, [2546, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 2, 1⟩, 1, 18743, 18743, [2436, 2530, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 44⟩, 22, 18846, 18846, [2416, 2424, 2458, 2602, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 3, 1⟩, 1, 18743, 18743, [2487, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 18743, 18743, [2659]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 18 4 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg20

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
namespace Reg21
abbrev u : Bank := ⟨bankAt 2 20674,20674⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨40, 0, 1⟩, 14618, 14618, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 862⟩, 14618, 14618, [2659]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨946, 22546, 29188, 186066⟩
def ps8 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 10⟩, 5, 14618, 14618, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 14618, 14618, [2453, 2620, 2659]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1154, 26290, 51754, 558198⟩
def ps12 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 28⟩, 14, 14698, 14698, [2416, 2425, 2463, 2623, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 12⟩, 6, 14618, 14618, [2417, 2430, 2485, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 14618, 14618, [2447, 2588, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 14618, 14618, [2659]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 6 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1362, 30866, 77158, 1013026⟩
def ps16 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 50⟩, 25, 14861, 14861, [2418, 2435, 2507, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 38⟩, 19, 14699, 14699, [2431, 2503, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 17⟩, 9, 14618, 14618, [2417, 2430, 2485, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 14618, 14618, [2430, 2498, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 14618, 14618, [2659]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 7 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨1986, 42722, 143102, 2191444⟩
def ps24 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 107⟩, 54, 17363, 17363, [2420, 2446, 2556, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 86⟩, 43, 15425, 15425, [2437, 2535, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 64⟩, 32, 14861, 14861, [2421, 2451, 2578, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 43⟩, 22, 14699, 14699, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 21⟩, 11, 14618, 14618, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 1⟩, 1, 14618, 14618, [2429, 2493, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 7⟩, 4, 14618, 14618, [2552, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 2, 1⟩, 1, 14618, 14618, [2571, 2659]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 10 3 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg21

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
namespace Reg22
abbrev u : Bank := ⟨bankAt 2 17024,17024⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨40, 0, 1⟩, 12037, 12037, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 710⟩, 12037, 12037, [2659]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨946, 18480, 23646, 119168⟩
def ps8 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 8⟩, 4, 12103, 12103, [2415, 2420, 2441, 2529, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 8⟩, 4, 12037, 12037, [2447, 2588, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 8⟩, 4, 12037, 12037, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 1⟩, 1, 12037, 12037, [2420, 2445, 2551, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 1⟩, 1, 12037, 12037, [2646, 2659]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1154, 21600, 42562, 374528⟩
def ps12 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 23⟩, 12, 12170, 12170, [2418, 2435, 2507, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 23⟩, 12, 12104, 12104, [2447, 2588, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 23⟩, 12, 12037, 12037, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 10⟩, 5, 12103, 12103, [2417, 2429, 2480, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 10⟩, 5, 12037, 12037, [2418, 2435, 2507, 2659]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 1⟩, 1, 12037, 12037, [2418, 2435, 2507, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 1⟩, 1, 12037, 12037, [2549, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 12037, 12037, [2659]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 6 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1362, 25136, 64316, 663936⟩
def ps16 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 40⟩, 20, 12502, 12502, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 40⟩, 20, 12237, 12237, [2440, 2551, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 40⟩, 20, 12103, 12103, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 32⟩, 16, 12303, 12303, [2433, 2514, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 32⟩, 16, 12104, 12104, [2429, 2493, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 15⟩, 8, 12104, 12104, [2417, 2430, 2485, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 15⟩, 8, 12037, 12037, [2423, 2461, 2622, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 1⟩, 1, 12037, 12037, [2422, 2456, 2600, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 1⟩, 1, 12037, 12037, [2438, 2540, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 12037, 12037, [2659]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 7 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2194, 35120, 122956, 1481088⟩
def ps24 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 88⟩, 44, 14098, 14098, [2421, 2450, 2573, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 88⟩, 44, 13367, 13367, [2433, 2513, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 88⟩, 44, 12303, 12303, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 1, 76⟩, 38, 12968, 12968, [2419, 2441, 2534, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 76⟩, 38, 12237, 12237, [2592, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 58⟩, 29, 12503, 12503, [2429, 2492, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 58⟩, 29, 12170, 12170, [2429, 2493, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 40⟩, 20, 12236, 12236, [2417, 2430, 2484, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 40⟩, 20, 12103, 12103, [2428, 2487, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 23⟩, 12, 12104, 12104, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 23⟩, 12, 12037, 12037, [2437, 2534, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 5⟩, 3, 12037, 12037, [2420, 2445, 2551, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 5⟩, 3, 12037, 12037, [2452, 2615, 2659]⟩, ⟨⟨2, 1, 7⟩, ⟨8, 1, 1⟩, 1, 12037, 12037, [2431, 2504, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 1⟩, 1, 12037, 12037, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 6⟩, 3, 12037, 12037, [2458, 2647, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 12037, 12037, [2506, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 12037, 12037, [2659]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 11 3 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg22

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
namespace Reg23
abbrev u : Bank := ⟨bankAt 2 12604,12604⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨40, 0, 1⟩, 8912, 8912, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 526⟩, 8912, 8912, [2659]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨946, 13644, 17334, 63020⟩
def ps8 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 6⟩, 3, 9109, 9109, [2418, 2435, 2507, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 6⟩, 3, 9010, 9010, [2424, 2467, 2649, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 6⟩, 3, 8961, 8961, [2417, 2430, 2484, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 6⟩, 3, 8912, 8912, [2492, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 9010, 9010, [2444, 2572, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 8961, 8961, [2457, 2641, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨2, 1, 1⟩, 1, 8912, 8912, [2423, 2461, 2622, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 1⟩, 1, 8912, 8912, [2648, 2659]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1154, 15724, 31830, 189060⟩
def ps12 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 16⟩, 8, 9306, 9306, [2416, 2425, 2463, 2623, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 16⟩, 8, 9108, 9108, [2419, 2440, 2529, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 16⟩, 8, 9010, 9010, [2445, 2577, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 16⟩, 8, 8961, 8961, [2450, 2604, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 16⟩, 8, 8912, 8912, [2568, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 8⟩, 4, 9109, 9109, [2418, 2435, 2507, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 8⟩, 4, 9010, 9010, [2428, 2487, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 8⟩, 4, 8961, 8961, [2426, 2477, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 8⟩, 4, 8912, 8912, [2512, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 9010, 9010, [2432, 2508, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 8961, 8961, [2449, 2598, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 8912, 8912, [2423, 2461, 2621, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 8912, 8912, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8912, 8912, [2604, 2659]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 6 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1570, 18428, 52308, 352912⟩
def ps16 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 29⟩, 15, 9700, 9700, [2418, 2435, 2507, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 29⟩, 15, 9305, 9305, [2416, 2425, 2462, 2619, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 29⟩, 15, 9109, 9109, [2437, 2535, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 29⟩, 15, 9010, 9010, [2439, 2545, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 29⟩, 15, 8961, 8961, [2549, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 16⟩, 8, 9207, 9207, [2434, 2519, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 16⟩, 8, 9059, 9059, [2446, 2582, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 16⟩, 8, 8961, 8961, [2447, 2587, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 16⟩, 8, 8912, 8912, [2539, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 3⟩, 2, 9059, 9059, [2417, 2430, 2485, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 3⟩, 2, 8961, 8961, [2437, 2535, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 3⟩, 2, 8912, 8912, [2418, 2435, 2507, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 3⟩, 2, 8912, 8912, [2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 9010, 9010, [2461, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨5, 1, 1⟩, 1, 8912, 8912, [2419, 2440, 2528, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 1⟩, 1, 8912, 8912, [2630, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8912, 8912, [2489, 2659]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 8 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2402, 26748, 101778, 857072⟩
def ps24 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 69⟩, 35, 10093, 10093, [2434, 2519, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 69⟩, 35, 9896, 9896, [2422, 2456, 2600, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 69⟩, 35, 9650, 9650, [2432, 2508, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 69⟩, 35, 9305, 9305, [2423, 2461, 2622, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 69⟩, 35, 9059, 9059, [2505, 2659]⟩, ⟨⟨2, 1, 25⟩, ⟨3, 1, 68⟩, 34, 9798, 9798, [2423, 2462, 2627, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 68⟩, 34, 9256, 9256, [2428, 2487, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 68⟩, 34, 9010, 9010, [2585, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 55⟩, 28, 9749, 9749, [2455, 2631, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 1, 55⟩, 28, 9306, 9306, [2419, 2440, 2529, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 1, 55⟩, 28, 9010, 9010, [2446, 2583, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 41⟩, 21, 9453, 9453, [2432, 2509, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 41⟩, 21, 9207, 9207, [2442, 2562, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 41⟩, 21, 9010, 9010, [2418, 2435, 2507, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 41⟩, 21, 8912, 8912, [2611, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 28⟩, 14, 9207, 9207, [2420, 2446, 2556, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 28⟩, 14, 9059, 9059, [2439, 2545, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 28⟩, 14, 8961, 8961, [2426, 2477, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 28⟩, 14, 8912, 8912, [2630, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 15⟩, 8, 9059, 9059, [2416, 2424, 2458, 2601, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 15⟩, 8, 8961, 8961, [2443, 2566, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 15⟩, 8, 8912, 8912, [2440, 2551, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 15⟩, 8, 8912, 8912, [2650, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 2⟩, 1, 9010, 9010, [2418, 2435, 2507, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 2⟩, 1, 8912, 8912, [2423, 2462, 2627, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 2⟩, 1, 8912, 8912, [2508, 2659]⟩, ⟨⟨2, 1, 25⟩, ⟨9, 1, 1⟩, 1, 8961, 8961, [2420, 2445, 2551, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨9, 1, 1⟩, 1, 8912, 8912, [2471, 2659]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 8⟩, 4, 8961, 8961, [2418, 2435, 2506, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨2, 2, 8⟩, 4, 8912, 8912, [2434, 2519, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 8⟩, 4, 8912, 8912, [2558, 2659]⟩, ⟨⟨2, 1, 14⟩, ⟨5, 2, 1⟩, 1, 8912, 8912, [2420, 2445, 2551, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 2, 1⟩, 1, 8912, 8912, [2579, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 8912, 8912, [2525, 2659]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 12 3 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg23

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
namespace Reg20
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 757 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2194⟩, ⟨12, 833333334, 2516⟩, ⟨16, 625000000, 2724⟩, ⟨24, 416666667, 3556⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 18693 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 58216⟩, ⟨12, 833333334, 66328⟩, ⟨16, 625000000, 72152⟩, ⟨24, 416666667, 88468⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 77172 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 217720⟩, ⟨12, 833333334, 249884⟩, ⟨16, 625000000, 280176⟩, ⟨24, 416666667, 367248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 731384 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2067624⟩, ⟨12, 833333334, 2438736⟩, ⟨16, 625000000, 2915880⟩, ⟨24, 416666667, 4347312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨757, 18693, 77172, 731384⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 706 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2194⟩, ⟨12, 833333334, 2516⟩, ⟨16, 625000000, 2724⟩, ⟨24, 416666667, 3556⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 19713 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 58216⟩, ⟨12, 833333334, 66328⟩, ⟨16, 625000000, 72152⟩, ⟨24, 416666667, 88468⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 82029 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 217720⟩, ⟨12, 833333334, 249884⟩, ⟨16, 625000000, 280176⟩, ⟨24, 416666667, 367248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 966958 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2067624⟩, ⟨12, 833333334, 2438736⟩, ⟨16, 625000000, 2915880⟩, ⟨24, 416666667, 4347312⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨706, 19713, 82029, 966958⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg20
namespace Reg21
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 546 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1362⟩, ⟨24, 416666667, 1986⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 11287 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 22546⟩, ⟨12, 833333334, 26290⟩, ⟨16, 625000000, 30866⟩, ⟨24, 416666667, 42722⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 40287 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 29188⟩, ⟨12, 833333334, 51754⟩, ⟨16, 625000000, 77158⟩, ⟨24, 416666667, 143102⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 356183 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 186066⟩, ⟨12, 833333334, 558198⟩, ⟨16, 625000000, 1013026⟩, ⟨24, 416666667, 2191444⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨546, 11287, 40287, 356183⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 495 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1362⟩, ⟨24, 416666667, 1986⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 12489 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 22546⟩, ⟨12, 833333334, 26290⟩, ⟨16, 625000000, 30866⟩, ⟨24, 416666667, 42722⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 45925 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 29188⟩, ⟨12, 833333334, 51754⟩, ⟨16, 625000000, 77158⟩, ⟨24, 416666667, 143102⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 539911 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 186066⟩, ⟨12, 833333334, 558198⟩, ⟨16, 625000000, 1013026⟩, ⟨24, 416666667, 2191444⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨495, 12489, 45925, 539911⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg21
namespace Reg22
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 550 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1362⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 9726 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 18480⟩, ⟨12, 833333334, 21600⟩, ⟨16, 625000000, 25136⟩, ⟨24, 416666667, 35120⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 35303 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 23646⟩, ⟨12, 833333334, 42562⟩, ⟨16, 625000000, 64316⟩, ⟨24, 416666667, 122956⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 276913 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 119168⟩, ⟨12, 833333334, 374528⟩, ⟨16, 625000000, 663936⟩, ⟨24, 416666667, 1481088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨550, 9726, 35303, 276913⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 499 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1362⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 11043 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 18480⟩, ⟨12, 833333334, 21600⟩, ⟨16, 625000000, 25136⟩, ⟨24, 416666667, 35120⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 41430 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 23646⟩, ⟨12, 833333334, 42562⟩, ⟨16, 625000000, 64316⟩, ⟨24, 416666667, 122956⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 428204 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 119168⟩, ⟨12, 833333334, 374528⟩, ⟨16, 625000000, 663936⟩, ⟨24, 416666667, 1481088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨499, 11043, 41430, 428204⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg22
namespace Reg23
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 559 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1570⟩, ⟨24, 416666667, 2402⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 7857 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 13644⟩, ⟨12, 833333334, 15724⟩, ⟨16, 625000000, 18428⟩, ⟨24, 416666667, 26748⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 29455 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17334⟩, ⟨12, 833333334, 31830⟩, ⟨16, 625000000, 52308⟩, ⟨24, 416666667, 101778⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 191573 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 63020⟩, ⟨12, 833333334, 189060⟩, ⟨16, 625000000, 352912⟩, ⟨24, 416666667, 857072⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨559, 7857, 29455, 191573⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 508 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 946⟩, ⟨12, 833333334, 1154⟩, ⟨16, 625000000, 1570⟩, ⟨24, 416666667, 2402⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 9312 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 13644⟩, ⟨12, 833333334, 15724⟩, ⟨16, 625000000, 18428⟩, ⟨24, 416666667, 26748⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 36174 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17334⟩, ⟨12, 833333334, 31830⟩, ⟨16, 625000000, 52308⟩, ⟨24, 416666667, 101778⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 303583 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 63020⟩, ⟨12, 833333334, 189060⟩, ⟨16, 625000000, 352912⟩, ⟨24, 416666667, 857072⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨508, 9312, 36174, 303583⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg23

end Layer89
end

end
