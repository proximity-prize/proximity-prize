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
abbrev u : Bank := ⟨bankAt 2 22170,22170⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 15676, 15676, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 924⟩, 15676, 15676, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨2004, 49660, 186588, 1729260⟩
def ps8 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 79⟩, 40, 2425, 20437, [2425, 2526, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 63⟩, 32, 3204, 20178, [2418, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 37⟩, 19, 15676, 16109, [2408, 2437, 2558, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 15590, 15762, [2428, 2541, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 29⟩, 15, 15590, 15935, [2402, 2407, 2427, 2511, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 15590, 15762, [2442, 2615, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 15676, 15676, [2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 11 3 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨2298, 57260, 215670, 2083980⟩
def ps12 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 95⟩, 48, 2684, 20265, [2423, 2516, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 71⟩, 36, 19745, 19918, [2405, 2422, 2493, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 45⟩, 23, 15763, 16108, [2437, 2589, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 15590, 15762, [2427, 2536, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 69⟩, 35, 17408, 18879, [2407, 2431, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 15590, 15762, [2439, 2600, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 15676, 15676, [2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 13 3 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨2678, 62580, 246480, 2527380⟩
def ps16 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 115⟩, 58, 2858, 20178, [2415, 2474, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 106⟩, 53, 3637, 19918, [2490, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 81⟩, 41, 18880, 19313, [2406, 2427, 2515, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 55⟩, 28, 15849, 16108, [2435, 2578, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 29⟩, 15, 15676, 15763, [2477, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 15590, 15762, [2521, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 97⟩, 49, 3464, 20005, [2406, 2427, 2515, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 15590, 15762, [2436, 2584, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 15676, 15676, [2592, 2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 15 4 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨3438, 82090, 335748, 3990600⟩
def ps24 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 181⟩, 91, 3637, 19746, [2409, 2443, 2585, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 158⟩, 79, 4589, 19486, [2445, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 133⟩, 67, 19139, 19225, [2406, 2427, 2514, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 107⟩, 54, 16455, 16715, [2414, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 81⟩, 41, 15849, 15936, [2434, 2573, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 56⟩, 28, 15762, 15762, [2461, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 30⟩, 15, 15676, 15676, [2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨15, 1, 1⟩, 1, 15676, 15676, [2514, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 1⟩, 1, 15676, 15676, [2413, 2463, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 83⟩, 42, 15849, 16022, [2403, 2412, 2449, 2603, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 3, 1⟩, 1, 15676, 15676, [2426, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 15676, 15676, [2573, 2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 19 4 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 17600,17600⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 12444, 12444, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 734⟩, 12444, 12444, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 19880, 27968, 211200⟩
def ps8 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 13⟩, 7, 12444, 12444, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 12444, 12444, [2420, 2500, 2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1054, 23490, 49024, 545600⟩
def ps12 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 32⟩, 16, 12513, 12513, [2403, 2411, 2445, 2586, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 17⟩, 9, 12444, 12444, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 12444, 12444, [2406, 2427, 2514, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 12444, 12444, [2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 6 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 27860, 76448, 950400⟩
def ps16 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 55⟩, 28, 12787, 12787, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 48⟩, 24, 12650, 12650, [2430, 2552, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 28⟩, 14, 12512, 12512, [2413, 2463, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 8⟩, 4, 12444, 12444, [2404, 2417, 2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 12444, 12444, [2449, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 12444, 12444, [2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 8 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2004, 40020, 143616, 2076800⟩
def ps24 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 119⟩, 60, 14713, 14713, [2408, 2437, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 106⟩, 53, 13887, 13887, [2437, 2589, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 85⟩, 43, 12926, 12926, [2417, 2484, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 65⟩, 33, 12650, 12650, [2407, 2432, 2537, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 45⟩, 23, 12513, 12513, [2405, 2421, 2488, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 24⟩, 12, 12444, 12444, [2408, 2437, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 12444, 12444, [2415, 2473, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 26⟩, 13, 12444, 12444, [2505, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 12444, 12444, [2517, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 12444, 12444, [2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 11 3 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 14494,14494⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 10248, 10248, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 604⟩, 10248, 10248, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 16394, 23134, 144940⟩
def ps8 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 6, 10305, 10305, [2405, 2422, 2493, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 11⟩, 6, 10248, 10248, [2431, 2558, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 11⟩, 6, 10248, 10248, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 10248, 10248, [2418, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 1⟩, 1, 10248, 10248, [2415, 2474, 2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1244, 19244, 44346, 362350⟩
def ps12 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 26⟩, 13, 10418, 10418, [2403, 2412, 2449, 2603, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 26⟩, 13, 10305, 10305, [2426, 2531, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 26⟩, 13, 10248, 10248, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 18⟩, 9, 10361, 10361, [2421, 2505, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 18⟩, 9, 10248, 10248, [2414, 2469, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 2⟩, 1, 10248, 10248, [2406, 2427, 2515, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 2⟩, 1, 10248, 10248, [2410, 2447, 2602, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨4, 1, 1⟩, 1, 10248, 10248, [2423, 2516, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 1⟩, 1, 10248, 10248, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10248, 10248, [2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 7 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 22854, 64888, 637736⟩
def ps16 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 45⟩, 23, 10758, 10758, [2404, 2416, 2466, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 45⟩, 23, 10474, 10474, [2422, 2510, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 45⟩, 23, 10305, 10305, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 42⟩, 21, 10530, 10530, [2407, 2432, 2536, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 42⟩, 21, 10305, 10305, [2590, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 25⟩, 13, 10361, 10361, [2416, 2478, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 25⟩, 13, 10304, 10304, [2413, 2463, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 9⟩, 5, 10304, 10304, [2406, 2426, 2510, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 9⟩, 5, 10248, 10248, [2413, 2463, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨5, 1, 1⟩, 1, 10248, 10248, [2408, 2437, 2558, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 10248, 10248, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 10248, 10248, [2613, 2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 8 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2194, 33114, 123922, 1420412⟩
def ps24 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 99⟩, 50, 11889, 11889, [2410, 2447, 2602, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 99⟩, 50, 11493, 11493, [2415, 2473, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 99⟩, 50, 10531, 10531, [2619]⟩, ⟨⟨2, 1, 7⟩, ⟨3, 1, 94⟩, 47, 11323, 11323, [2403, 2411, 2445, 2586, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 94⟩, 47, 10417, 10417, [2619]⟩, ⟨⟨2, 1, 11⟩, ⟨4, 1, 77⟩, 39, 10927, 10927, [2405, 2421, 2488, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨4, 1, 77⟩, 39, 10474, 10474, [2488, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 60⟩, 30, 10643, 10643, [2411, 2453, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 60⟩, 30, 10361, 10361, [2410, 2448, 2607, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 43⟩, 22, 10417, 10417, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 43⟩, 22, 10304, 10304, [2412, 2458, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 27⟩, 14, 10305, 10305, [2404, 2417, 2471, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 27⟩, 14, 10248, 10248, [2423, 2516, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨8, 1, 10⟩, 5, 10248, 10248, [2411, 2452, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨8, 1, 10⟩, 5, 10248, 10248, [2439, 2600, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨9, 1, 1⟩, 1, 10248, 10248, [2408, 2437, 2558, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨9, 1, 1⟩, 1, 10248, 10248, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 22⟩, 11, 10248, 10248, [2411, 2453, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 2, 1⟩, 1, 10248, 10248, [2448, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 10248, 10248, [2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 12 3 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 10750,10750⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 7601, 7601, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 448⟩, 7601, 7601, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 12080, 16798, 75250⟩
def ps8 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 8⟩, 4, 7810, 7810, [2405, 2422, 2493, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 8⟩, 4, 7685, 7685, [2406, 2427, 2514, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 8⟩, 4, 7643, 7643, [2429, 2547, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 8⟩, 4, 7601, 7601, [2430, 2553, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 8⟩, 4, 7601, 7601, [2544, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 7726, 7726, [2412, 2458, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 7643, 7643, [2420, 2499, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 7601, 7601, [2414, 2469, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 7601, 7601, [2495, 2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 5 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1244, 14360, 33978, 204250⟩
def ps12 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 20⟩, 10, 8062, 8062, [2412, 2458, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 20⟩, 10, 7811, 7811, [2408, 2437, 2559, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 20⟩, 10, 7726, 7726, [2427, 2537, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 20⟩, 10, 7643, 7643, [2426, 2531, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 20⟩, 10, 7601, 7601, [2532, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 15⟩, 8, 7894, 7894, [2427, 2537, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 15⟩, 8, 7727, 7727, [2429, 2547, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 15⟩, 8, 7643, 7643, [2419, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 15⟩, 8, 7601, 7601, [2490, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 3⟩, 2, 7726, 7726, [2404, 2417, 2471, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 3⟩, 2, 7643, 7643, [2415, 2474, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 3⟩, 2, 7601, 7601, [2415, 2473, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 3⟩, 2, 7601, 7601, [2507, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 1⟩, 1, 7685, 7685, [2447, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 1, 1⟩, 1, 7642, 7642, [2423, 2515, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 1, 1⟩, 1, 7601, 7601, [2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 7601, 7601, [2534, 2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 7 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 17210, 50776, 365500⟩
def ps16 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 35⟩, 18, 8440, 8440, [2418, 2489, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 35⟩, 18, 8062, 8062, [2408, 2437, 2559, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 35⟩, 18, 7853, 7853, [2423, 2515, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 35⟩, 18, 7726, 7726, [2416, 2479, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 35⟩, 18, 7642, 7642, [2512, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 34⟩, 17, 8272, 8272, [2449, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 34⟩, 17, 7978, 7978, [2444, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 34⟩, 17, 7768, 7768, [2427, 2536, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 34⟩, 17, 7642, 7642, [2485, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 22⟩, 11, 7937, 7937, [2423, 2515, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 22⟩, 11, 7769, 7769, [2426, 2531, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 22⟩, 11, 7684, 7684, [2419, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 22⟩, 11, 7601, 7601, [2496, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 10⟩, 5, 7769, 7769, [2404, 2417, 2471, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 10⟩, 5, 7684, 7684, [2417, 2484, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 10⟩, 5, 7642, 7642, [2420, 2499, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 10⟩, 5, 7601, 7601, [2516, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 7685, 7685, [2409, 2442, 2580, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 1⟩, 1, 7642, 7642, [2429, 2547, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 1⟩, 1, 7601, 7601, [2412, 2458, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 7601, 7601, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 7601, 7601, [2416, 2478, 2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 8 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2384, 25760, 105008, 849250⟩
def ps24 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 80⟩, 40, 8482, 8482, [2424, 2520, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 80⟩, 40, 8356, 8356, [2407, 2432, 2536, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 80⟩, 40, 8189, 8189, [2409, 2443, 2585, 2619]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 80⟩, 40, 8062, 8062, [2425, 2526, 2619]⟩, ⟨⟨6, 1, 9⟩, ⟨1, 1, 80⟩, 40, 7936, 7936, [2446, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 80⟩, 40, 7769, 7769, [2458, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 72⟩, 36, 8313, 8313, [2453, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 1, 72⟩, 36, 8063, 8063, [2408, 2437, 2558, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 1, 72⟩, 36, 7727, 7727, [2414, 2468, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 60⟩, 30, 8189, 8189, [2434, 2573, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 60⟩, 30, 7979, 7979, [2432, 2563, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 60⟩, 30, 7810, 7810, [2424, 2520, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 60⟩, 30, 7643, 7643, [2485, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 47⟩, 24, 8062, 8062, [2415, 2474, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 47⟩, 24, 7852, 7852, [2421, 2505, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 47⟩, 24, 7685, 7685, [2422, 2510, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 47⟩, 24, 7642, 7642, [2496, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 35⟩, 18, 7894, 7894, [2406, 2427, 2514, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 35⟩, 18, 7727, 7727, [2420, 2499, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 35⟩, 18, 7642, 7642, [2404, 2417, 2471, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 35⟩, 18, 7601, 7601, [2580, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 23⟩, 12, 7768, 7768, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨8, 1, 23⟩, 12, 7684, 7684, [2424, 2521, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨8, 1, 23⟩, 12, 7601, 7601, [2417, 2484, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 23⟩, 12, 7601, 7601, [2597, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 10⟩, 5, 7684, 7684, [2403, 2411, 2445, 2586, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 10⟩, 5, 7642, 7642, [2403, 2411, 2444, 2582, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 10⟩, 5, 7601, 7601, [2471, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨10, 1, 1⟩, 1, 7643, 7643, [2418, 2490, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨10, 1, 1⟩, 1, 7601, 7601, [2423, 2515, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨10, 1, 1⟩, 1, 7601, 7601, [2495, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 23⟩, 12, 7726, 7726, [2417, 2484, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 23⟩, 12, 7684, 7684, [2416, 2479, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 23⟩, 12, 7642, 7642, [2406, 2427, 2515, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 23⟩, 12, 7601, 7601, [2442, 2615, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨6, 2, 1⟩, 1, 7642, 7642, [2407, 2432, 2536, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 2, 1⟩, 1, 7601, 7601, [2432, 2562, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 2, 1⟩, 1, 7601, 7601, [2566, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 7601, 7601, [2423, 2515, 2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 13 3 ps24 e := by decide +kernel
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
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 703 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2004⟩, ⟨12, 833333334, 2298⟩, ⟨16, 625000000, 2678⟩, ⟨24, 416666667, 3438⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 16023 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 49660⟩, ⟨12, 833333334, 57260⟩, ⟨16, 625000000, 62580⟩, ⟨24, 416666667, 82090⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 65956 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 186588⟩, ⟨12, 833333334, 215670⟩, ⟨16, 625000000, 246480⟩, ⟨24, 416666667, 335748⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 595264 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1729260⟩, ⟨12, 833333334, 2083980⟩, ⟨16, 625000000, 2527380⟩, ⟨24, 416666667, 3990600⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨703, 16023, 65956, 595264⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 815 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2004⟩, ⟨12, 833333334, 2298⟩, ⟨16, 625000000, 2678⟩, ⟨24, 416666667, 3438⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 17241 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 49660⟩, ⟨12, 833333334, 57260⟩, ⟨16, 625000000, 62580⟩, ⟨24, 416666667, 82090⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 71221 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 186588⟩, ⟨12, 833333334, 215670⟩, ⟨16, 625000000, 246480⟩, ⟨24, 416666667, 335748⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 544986 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1729260⟩, ⟨12, 833333334, 2083980⟩, ⟨16, 625000000, 2527380⟩, ⟨24, 416666667, 3990600⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨815, 17241, 71221, 544986⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg20
namespace Reg21
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 509 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1054⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 9789 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 19880⟩, ⟨12, 833333334, 23490⟩, ⟨16, 625000000, 27860⟩, ⟨24, 416666667, 40020⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 35164 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 27968⟩, ⟨12, 833333334, 49024⟩, ⟨16, 625000000, 76448⟩, ⟨24, 416666667, 143616⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 294506 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 211200⟩, ⟨12, 833333334, 545600⟩, ⟨16, 625000000, 950400⟩, ⟨24, 416666667, 2076800⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨509, 9789, 35164, 294506⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 622 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1054⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 10668 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 19880⟩, ⟨12, 833333334, 23490⟩, ⟨16, 625000000, 27860⟩, ⟨24, 416666667, 40020⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 38940 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 27968⟩, ⟨12, 833333334, 49024⟩, ⟨16, 625000000, 76448⟩, ⟨24, 416666667, 143616⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 254592 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 211200⟩, ⟨12, 833333334, 545600⟩, ⟨16, 625000000, 950400⟩, ⟨24, 416666667, 2076800⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨622, 10668, 38940, 254592⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg21
namespace Reg22
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 521 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1244⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 8428 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16394⟩, ⟨12, 833333334, 19244⟩, ⟨16, 625000000, 22854⟩, ⟨24, 416666667, 33114⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 30960 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 23134⟩, ⟨12, 833333334, 44346⟩, ⟨16, 625000000, 64888⟩, ⟨24, 416666667, 123922⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 227676 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 144940⟩, ⟨12, 833333334, 362350⟩, ⟨16, 625000000, 637736⟩, ⟨24, 416666667, 1420412⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨521, 8428, 30960, 227676⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 633 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1244⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 9075 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16394⟩, ⟨12, 833333334, 19244⟩, ⟨16, 625000000, 22854⟩, ⟨24, 416666667, 33114⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 33724 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 23134⟩, ⟨12, 833333334, 44346⟩, ⟨16, 625000000, 64888⟩, ⟨24, 416666667, 123922⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 194806 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 144940⟩, ⟨12, 833333334, 362350⟩, ⟨16, 625000000, 637736⟩, ⟨24, 416666667, 1420412⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨633, 9075, 33724, 194806⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg22
namespace Reg23
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 525 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1244⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 6817 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 12080⟩, ⟨12, 833333334, 14360⟩, ⟨16, 625000000, 17210⟩, ⟨24, 416666667, 25760⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 25755 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16798⟩, ⟨12, 833333334, 33978⟩, ⟨16, 625000000, 50776⟩, ⟨24, 416666667, 105008⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 157263 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 75250⟩, ⟨12, 833333334, 204250⟩, ⟨16, 625000000, 365500⟩, ⟨24, 416666667, 849250⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨525, 6817, 25755, 157263⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 637 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1244⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 7186 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 12080⟩, ⟨12, 833333334, 14360⟩, ⟨16, 625000000, 17210⟩, ⟨24, 416666667, 25760⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 27299 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16798⟩, ⟨12, 833333334, 33978⟩, ⟨16, 625000000, 50776⟩, ⟨24, 416666667, 105008⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 132884 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 75250⟩, ⟨12, 833333334, 204250⟩, ⟨16, 625000000, 365500⟩, ⟨24, 416666667, 849250⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨637, 7186, 27299, 132884⟩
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
