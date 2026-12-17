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
namespace Reg40
abbrev u : Bank := ⟨bankAt 4 191648,95824⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 95824, 95824, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 959⟩, 95824, 95824, [2659]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨15403, 409576, 1548468, 14565248⟩
def ps99 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 77⟩, 39, 19090, 95824, [2422, 2452, 2563, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 61⟩, 31, 28448, 95824, [2426, 2471, 2637, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 32⟩, 16, 95824, 95824, [2437, 2522, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 95824, 95824, [2473, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 19⟩, 10, 95824, 95824, [2417, 2428, 2469, 2620, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 95824, 95824, [2490, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 95824, 95824, [2659]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 11 3 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨16863, 448996, 1680329, 16481728⟩
def ps121 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 87⟩, 44, 20213, 95824, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 80⟩, 40, 26202, 95824, [2491, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 52⟩, 26, 95824, 95824, [2417, 2428, 2469, 2621, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 23⟩, 12, 95824, 95824, [2448, 2575, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 95824, 95824, [2517, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 46⟩, 23, 95824, 95824, [2417, 2428, 2469, 2620, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 2, 1⟩, 1, 95824, 95824, [2454, 2604, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 95824, 95824, [2659]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 12 3 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨19126, 505936, 1898549, 20314688⟩
def ps151 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 107⟩, 54, 22459, 95824, [2430, 2489, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 84⟩, 42, 31442, 95824, [2416, 2424, 2453, 2560, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 56⟩, 28, 95824, 95824, [2419, 2437, 2504, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 27⟩, 14, 95824, 95824, [2446, 2566, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 95824, 95824, [2493, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 85⟩, 43, 95824, 95824, [2416, 2424, 2453, 2560, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 2, 1⟩, 1, 95824, 95824, [2454, 2604, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 95824, 95824, [2659]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 14 3 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨22046, 548276, 2210770, 25105888⟩
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 132⟩, 66, 24705, 95824, [2419, 2437, 2504, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 131⟩, 66, 31442, 95824, [2527, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 103⟩, 52, 37057, 95824, [2420, 2442, 2524, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 74⟩, 37, 95824, 95824, [2425, 2466, 2618, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 45⟩, 23, 95824, 95824, [2445, 2561, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 16⟩, 8, 95824, 95824, [2473, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 95824, 95824, [2534, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 114⟩, 57, 29571, 95824, [2418, 2433, 2488, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 1⟩, 1, 95824, 95824, [2444, 2556, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 95824, 95824, [2502, 2659]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 16 4 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨23506, 573096, 2395775, 28363904⟩
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 149⟩, 75, 26202, 95824, [2420, 2442, 2523, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 130⟩, 65, 34437, 95824, [2457, 2618, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 102⟩, 51, 95824, 95824, [2417, 2428, 2468, 2616, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 73⟩, 37, 95824, 95824, [2428, 2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 44⟩, 22, 95824, 95824, [2448, 2575, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 15⟩, 8, 95824, 95824, [2473, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 1⟩, 1, 95824, 95824, [2528, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 131⟩, 66, 30319, 95824, [2420, 2443, 2528, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 95824, 95824, [2433, 2504, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 95824, 95824, [2416, 2424, 2453, 2560, 2659]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 17 4 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg40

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
namespace Reg41
abbrev u : Bank := ⟨bankAt 4 133712,95824⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 94547, 94547, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 669⟩, 94547, 94547, [2659]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6643, 141012, 166927, 668560⟩
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 6⟩, 3, 94547, 94547, [2419, 2437, 2504, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 94547, 94547, [2467, 2659]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8103, 158532, 280710, 2273104⟩
def ps121 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 18⟩, 9, 94921, 94921, [2417, 2429, 2473, 2636, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 3⟩, 2, 94547, 94547, [2419, 2437, 2504, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 94547, 94547, [2479, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 94547, 94547, [2659]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9563, 187732, 440994, 4947344⟩
def ps151 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 38⟩, 19, 95450, 95450, [2418, 2433, 2488, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 27⟩, 14, 94921, 94921, [2431, 2494, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 7⟩, 4, 94547, 94547, [2417, 2428, 2469, 2621, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 94547, 94547, [2459, 2629, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 94547, 94547, [2659]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 7 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11023, 225692, 647779, 8423856⟩
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 64⟩, 32, 95824, 95824, [2418, 2433, 2488, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 58⟩, 29, 95824, 95824, [2442, 2547, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 38⟩, 19, 95076, 95076, [2426, 2470, 2634, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 18⟩, 9, 94547, 94547, [2417, 2428, 2469, 2620, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 94547, 94547, [2424, 2461, 2599, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 94547, 94547, [2655, 2659]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 8 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨12483, 249052, 781491, 10563248⟩
def ps200 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 80⟩, 40, 95824, 95824, [2417, 2428, 2468, 2616, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 78⟩, 39, 95824, 95824, [2450, 2585, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 58⟩, 29, 95824, 95824, [2432, 2499, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 38⟩, 19, 94921, 94921, [2421, 2447, 2543, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 18⟩, 9, 94547, 94547, [2417, 2428, 2469, 2621, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 94547, 94547, [2428, 2480, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 94547, 94547, [2589, 2659]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 9 2 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg41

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
namespace Reg42
abbrev u : Bank := ⟨bankAt 4 110298,95824⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 77991, 77991, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 552⟩, 77991, 77991, [2659]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6643, 116138, 136870, 441192⟩
def ps99 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 5⟩, 3, 78365, 78365, [2420, 2442, 2524, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 5⟩, 3, 77991, 77991, [2444, 2556, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 5⟩, 3, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 7⟩, ⟨2, 1, 1⟩, 1, 77991, 77991, [2419, 2437, 2504, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 1⟩, 1, 77991, 77991, [2659]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8103, 129278, 227239, 1433874⟩
def ps121 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 14⟩, 7, 78739, 78739, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 14⟩, 7, 78365, 78365, [2438, 2528, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 14⟩, 7, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 2⟩, 1, 77991, 77991, [2415, 2419, 2434, 2489, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 2⟩, 1, 77991, 77991, [2445, 2561, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 2⟩, 1, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 7⟩, ⟨3, 1, 1⟩, 1, 77991, 77991, [2429, 2485, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 77991, 77991, [2659]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9563, 154098, 370752, 3308940⟩
def ps151 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 31⟩, 16, 79862, 79862, [2420, 2442, 2523, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 31⟩, 16, 78740, 78740, [2439, 2532, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 31⟩, 16, 78365, 78365, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 23⟩, 12, 79114, 79114, [2434, 2508, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 23⟩, 12, 78365, 78365, [2425, 2466, 2618, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 7⟩, 4, 78365, 78365, [2419, 2438, 2508, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 7⟩, 4, 77991, 77991, [2420, 2442, 2524, 2659]⟩, ⟨⟨2, 1, 8⟩, ⟨4, 1, 1⟩, 1, 77991, 77991, [2415, 2419, 2433, 2485, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 1⟩, 1, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 77991, 77991, [2659]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 7 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨12483, 184758, 558133, 5625198⟩
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 52⟩, 26, 83231, 83231, [2418, 2433, 2488, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 52⟩, 26, 80237, 80237, [2432, 2499, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 52⟩, 26, 78739, 78739, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 51⟩, 26, 80985, 80985, [2424, 2461, 2599, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 51⟩, 26, 78740, 78740, [2580, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 35⟩, 18, 79488, 79488, [2435, 2514, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 35⟩, 18, 78365, 78365, [2430, 2489, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 18⟩, 9, 78365, 78365, [2421, 2447, 2543, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 18⟩, 9, 77991, 77991, [2425, 2465, 2614, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 2⟩, 1, 77991, 77991, [2418, 2433, 2488, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 2⟩, 1, 77991, 77991, [2431, 2494, 2659]⟩, ⟨⟨2, 1, 7⟩, ⟨6, 1, 1⟩, 1, 77991, 77991, [2430, 2490, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 1⟩, 1, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 77991, 77991, [2560, 2659]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 9 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13943, 205198, 668431, 7169370⟩
def ps200 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 66⟩, 33, 87349, 87349, [2420, 2442, 2524, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 66⟩, 33, 82109, 82109, [2431, 2494, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 66⟩, 33, 79114, 79114, [2659]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 51⟩, 26, 80237, 80237, [2416, 2424, 2453, 2560, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 51⟩, 26, 78740, 78740, [2499, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 35⟩, 18, 79114, 79114, [2425, 2466, 2618, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 35⟩, 18, 78365, 78365, [2425, 2465, 2614, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 18⟩, 9, 78365, 78365, [2416, 2424, 2453, 2560, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 18⟩, 9, 77991, 77991, [2425, 2466, 2618, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 2⟩, 1, 77991, 77991, [2418, 2432, 2484, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 2⟩, 1, 77991, 77991, [2436, 2518, 2659]⟩, ⟨⟨2, 1, 7⟩, ⟨7, 1, 1⟩, 1, 77991, 77991, [2430, 2490, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 1⟩, 1, 77991, 77991, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 77991, 77991, [2499, 2659]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 10 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg42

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
namespace Reg43
abbrev u : Bank := ⟨bankAt 4 82138,82138⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 58079, 58079, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 411⟩, 58079, 58079, [2659]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6643, 85058, 95424, 164276⟩
def ps99 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 3⟩, 2, 59042, 59042, [2418, 2433, 2488, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 3⟩, 2, 58720, 58720, [2419, 2438, 2508, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 3⟩, 2, 58399, 58399, [2441, 2542, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 3⟩, 2, 58079, 58079, [2444, 2556, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 3⟩, 2, 58079, 58079, [2547, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 59041, 59041, [2458, 2623, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 1, 1⟩, 1, 58399, 58399, [2424, 2461, 2598, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 1⟩, 1, 58079, 58079, [2452, 2594, 2659]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8103, 95278, 170919, 739242⟩
def ps121 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 10⟩, 5, 60003, 60003, [2418, 2433, 2489, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 10⟩, 5, 59041, 59041, [2418, 2432, 2484, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 10⟩, 5, 58400, 58400, [2437, 2523, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 10⟩, 5, 58079, 58079, [2438, 2528, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 10⟩, 5, 58079, 58079, [2538, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 2⟩, 1, 59041, 59041, [2417, 2428, 2469, 2621, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 2⟩, 1, 58400, 58400, [2423, 2456, 2579, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 2⟩, 1, 58079, 58079, [2417, 2428, 2469, 2620, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 2⟩, 1, 58079, 58079, [2489, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 58721, 58721, [2462, 2643, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 1, 1⟩, 1, 58399, 58399, [2433, 2504, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 1⟩, 1, 58079, 58079, [2472, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2606, 2659]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9563, 114258, 279629, 1807036⟩
def ps151 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 23⟩, 12, 62249, 62249, [2426, 2470, 2633, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 23⟩, 12, 60003, 60003, [2421, 2447, 2543, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 23⟩, 12, 59042, 59042, [2437, 2523, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 23⟩, 12, 58400, 58400, [2434, 2509, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 23⟩, 12, 58079, 58079, [2527, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 18⟩, 9, 60646, 60646, [2437, 2523, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 18⟩, 9, 59362, 59362, [2437, 2523, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 18⟩, 9, 58400, 58400, [2427, 2475, 2653, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 18⟩, 9, 58079, 58079, [2488, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 6⟩, 3, 59362, 59362, [2416, 2424, 2453, 2561, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 6⟩, 3, 58720, 58720, [2425, 2465, 2614, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 6⟩, 3, 58079, 58079, [2423, 2456, 2578, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 6⟩, 3, 58079, 58079, [2502, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 1⟩, 1, 58721, 58721, [2437, 2523, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 1⟩, 1, 58400, 58400, [2451, 2590, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 1⟩, 1, 58079, 58079, [2428, 2479, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 1⟩, 1, 58079, 58079, [2637, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2499, 2659]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 7 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨12483, 139078, 443905, 3203382⟩
def ps183 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 40⟩, 20, 64496, 64496, [2430, 2490, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 40⟩, 20, 62249, 62249, [2420, 2442, 2523, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 40⟩, 20, 60325, 60325, [2431, 2494, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 40⟩, 20, 59042, 59042, [2424, 2461, 2598, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 40⟩, 20, 58400, 58400, [2507, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 30⟩, 15, 61929, 61929, [2444, 2556, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 30⟩, 15, 60003, 60003, [2444, 2556, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 30⟩, 15, 58721, 58721, [2435, 2513, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 30⟩, 15, 58399, 58399, [2498, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 18⟩, 9, 60003, 60003, [2427, 2475, 2653, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 18⟩, 9, 59041, 59041, [2434, 2509, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 18⟩, 9, 58400, 58400, [2434, 2508, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 18⟩, 9, 58079, 58079, [2513, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 6⟩, 3, 59041, 59041, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 6⟩, 3, 58400, 58400, [2431, 2494, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 6⟩, 3, 58079, 58079, [2440, 2537, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 6⟩, 3, 58079, 58079, [2533, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 1⟩, 1, 58720, 58720, [2438, 2527, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨6, 1, 1⟩, 1, 58079, 58079, [2427, 2475, 2653, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 58079, 58079, [2493, 2659]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2430, 2490, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2626, 2659]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 9 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13943, 155138, 545972, 4106900⟩
def ps200 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 51⟩, 26, 65137, 65137, [2432, 2499, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 51⟩, 26, 63212, 63212, [2419, 2438, 2508, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 51⟩, 26, 61288, 61288, [2427, 2475, 2653, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 51⟩, 26, 59682, 59682, [2418, 2432, 2484, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 51⟩, 26, 58720, 58720, [2493, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 46⟩, 23, 63532, 63532, [2461, 2638, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 1, 46⟩, 23, 60645, 60645, [2418, 2433, 2488, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 46⟩, 23, 58720, 58720, [2429, 2484, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 33⟩, 17, 61608, 61608, [2437, 2523, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 33⟩, 17, 59683, 59683, [2440, 2537, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 33⟩, 17, 58721, 58721, [2434, 2509, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 33⟩, 17, 58079, 58079, [2503, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 21⟩, 11, 60003, 60003, [2423, 2457, 2583, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 21⟩, 11, 59041, 59041, [2433, 2504, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 21⟩, 11, 58400, 58400, [2437, 2523, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 21⟩, 11, 58079, 58079, [2519, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 9⟩, 5, 59042, 59042, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 9⟩, 5, 58400, 58400, [2434, 2508, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 9⟩, 5, 58079, 58079, [2422, 2451, 2559, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 9⟩, 5, 58079, 58079, [2613, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 1⟩, 1, 58720, 58720, [2428, 2480, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨7, 1, 1⟩, 1, 58079, 58079, [2422, 2452, 2563, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨7, 1, 1⟩, 1, 58079, 58079, [2491, 2659]⟩, ⟨⟨2, 1, 19⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2423, 2456, 2579, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 1⟩, 1, 58079, 58079, [2472, 2659]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 10 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg43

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
namespace Reg40
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 355 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15403⟩, ⟨121, 82644629, 16863⟩, ⟨151, 66225166, 19126⟩, ⟨183, 54644809, 22046⟩, ⟨200, 50000000, 23506⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 9157 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 409576⟩, ⟨121, 82644629, 448996⟩, ⟨151, 66225166, 505936⟩, ⟨183, 54644809, 548276⟩, ⟨200, 50000000, 573096⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 38909 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1548468⟩, ⟨121, 82644629, 1680329⟩, ⟨151, 66225166, 1898549⟩, ⟨183, 54644809, 2210770⟩, ⟨200, 50000000, 2395775⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 407619 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14565248⟩, ⟨121, 82644629, 16481728⟩, ⟨151, 66225166, 20314688⟩, ⟨183, 54644809, 25105888⟩, ⟨200, 50000000, 28363904⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨355, 9157, 38909, 407619⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 365 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15403⟩, ⟨121, 82644629, 16863⟩, ⟨151, 66225166, 19126⟩, ⟨183, 54644809, 22046⟩, ⟨200, 50000000, 23506⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 9764 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 409576⟩, ⟨121, 82644629, 448996⟩, ⟨151, 66225166, 505936⟩, ⟨183, 54644809, 548276⟩, ⟨200, 50000000, 573096⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 41613 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1548468⟩, ⟨121, 82644629, 1680329⟩, ⟨151, 66225166, 1898549⟩, ⟨183, 54644809, 2210770⟩, ⟨200, 50000000, 2395775⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 464597 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14565248⟩, ⟨121, 82644629, 16481728⟩, ⟨151, 66225166, 20314688⟩, ⟨183, 54644809, 25105888⟩, ⟨200, 50000000, 28363904⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨365, 9764, 41613, 464597⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 319 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15403⟩, ⟨121, 82644629, 16863⟩, ⟨151, 66225166, 19126⟩, ⟨183, 54644809, 22046⟩, ⟨200, 50000000, 23506⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 16595 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 409576⟩, ⟨121, 82644629, 448996⟩, ⟨151, 66225166, 505936⟩, ⟨183, 54644809, 548276⟩, ⟨200, 50000000, 573096⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 72934 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1548468⟩, ⟨121, 82644629, 1680329⟩, ⟨151, 66225166, 1898549⟩, ⟨183, 54644809, 2210770⟩, ⟨200, 50000000, 2395775⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 1463186 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14565248⟩, ⟨121, 82644629, 16481728⟩, ⟨151, 66225166, 20314688⟩, ⟨183, 54644809, 25105888⟩, ⟨200, 50000000, 28363904⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨319, 16595, 72934, 1463186⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg40
namespace Reg41
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 285 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 11023⟩, ⟨200, 50000000, 12483⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 5876 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 141012⟩, ⟨121, 82644629, 158532⟩, ⟨151, 66225166, 187732⟩, ⟨183, 54644809, 225692⟩, ⟨200, 50000000, 249052⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 23377 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166927⟩, ⟨121, 82644629, 280710⟩, ⟨151, 66225166, 440994⟩, ⟨183, 54644809, 647779⟩, ⟨200, 50000000, 781491⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 216176 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 668560⟩, ⟨121, 82644629, 2273104⟩, ⟨151, 66225166, 4947344⟩, ⟨183, 54644809, 8423856⟩, ⟨200, 50000000, 10563248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨285, 5876, 23377, 216176⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 296 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 11023⟩, ⟨200, 50000000, 12483⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 6431 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 141012⟩, ⟨121, 82644629, 158532⟩, ⟨151, 66225166, 187732⟩, ⟨183, 54644809, 225692⟩, ⟨200, 50000000, 249052⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 25861 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166927⟩, ⟨121, 82644629, 280710⟩, ⟨151, 66225166, 440994⟩, ⟨183, 54644809, 647779⟩, ⟨200, 50000000, 781491⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 255930 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 668560⟩, ⟨121, 82644629, 2273104⟩, ⟨151, 66225166, 4947344⟩, ⟨183, 54644809, 8423856⟩, ⟨200, 50000000, 10563248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨296, 6431, 25861, 255930⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 250 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 11023⟩, ⟨200, 50000000, 12483⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 13497 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 141012⟩, ⟨121, 82644629, 158532⟩, ⟨151, 66225166, 187732⟩, ⟨183, 54644809, 225692⟩, ⟨200, 50000000, 249052⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 58177 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166927⟩, ⟨121, 82644629, 280710⟩, ⟨151, 66225166, 440994⟩, ⟨183, 54644809, 647779⟩, ⟨200, 50000000, 781491⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 952641 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 668560⟩, ⟨121, 82644629, 2273104⟩, ⟨151, 66225166, 4947344⟩, ⟨183, 54644809, 8423856⟩, ⟨200, 50000000, 10563248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨250, 13497, 58177, 952641⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg41
namespace Reg42
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 288 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 5200 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 116138⟩, ⟨121, 82644629, 129278⟩, ⟨151, 66225166, 154098⟩, ⟨183, 54644809, 184758⟩, ⟨200, 50000000, 205198⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 20957 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136870⟩, ⟨121, 82644629, 227239⟩, ⟨151, 66225166, 370752⟩, ⟨183, 54644809, 558133⟩, ⟨200, 50000000, 668431⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 173747 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 441192⟩, ⟨121, 82644629, 1433874⟩, ⟨151, 66225166, 3308940⟩, ⟨183, 54644809, 5625198⟩, ⟨200, 50000000, 7169370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨288, 5200, 20957, 173747⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 298 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 5734 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 116138⟩, ⟨121, 82644629, 129278⟩, ⟨151, 66225166, 154098⟩, ⟨183, 54644809, 184758⟩, ⟨200, 50000000, 205198⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 23352 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136870⟩, ⟨121, 82644629, 227239⟩, ⟨151, 66225166, 370752⟩, ⟨183, 54644809, 558133⟩, ⟨200, 50000000, 668431⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 206539 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 441192⟩, ⟨121, 82644629, 1433874⟩, ⟨151, 66225166, 3308940⟩, ⟨183, 54644809, 5625198⟩, ⟨200, 50000000, 7169370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨298, 5734, 23352, 206539⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 252 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 12894 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 116138⟩, ⟨121, 82644629, 129278⟩, ⟨151, 66225166, 154098⟩, ⟨183, 54644809, 184758⟩, ⟨200, 50000000, 205198⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 56070 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136870⟩, ⟨121, 82644629, 227239⟩, ⟨151, 66225166, 370752⟩, ⟨183, 54644809, 558133⟩, ⟨200, 50000000, 668431⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 781250 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 441192⟩, ⟨121, 82644629, 1433874⟩, ⟨151, 66225166, 3308940⟩, ⟨183, 54644809, 5625198⟩, ⟨200, 50000000, 7169370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨252, 12894, 56070, 781250⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg42
namespace Reg43
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 288 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 4392 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 85058⟩, ⟨121, 82644629, 95278⟩, ⟨151, 66225166, 114258⟩, ⟨183, 54644809, 139078⟩, ⟨200, 50000000, 155138⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 18037 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 95424⟩, ⟨121, 82644629, 170919⟩, ⟨151, 66225166, 279629⟩, ⟨183, 54644809, 443905⟩, ⟨200, 50000000, 545972⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 125623 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 164276⟩, ⟨121, 82644629, 739242⟩, ⟨151, 66225166, 1807036⟩, ⟨183, 54644809, 3203382⟩, ⟨200, 50000000, 4106900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨288, 4392, 18037, 125623⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 298 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4901 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 85058⟩, ⟨121, 82644629, 95278⟩, ⟨151, 66225166, 114258⟩, ⟨183, 54644809, 139078⟩, ⟨200, 50000000, 155138⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 20324 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 95424⟩, ⟨121, 82644629, 170919⟩, ⟨151, 66225166, 279629⟩, ⟨183, 54644809, 443905⟩, ⟨200, 50000000, 545972⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 150043 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 164276⟩, ⟨121, 82644629, 739242⟩, ⟨151, 66225166, 1807036⟩, ⟨183, 54644809, 3203382⟩, ⟨200, 50000000, 4106900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨298, 4901, 20324, 150043⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 252 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6643⟩, ⟨121, 82644629, 8103⟩, ⟨151, 66225166, 9563⟩, ⟨183, 54644809, 12483⟩, ⟨200, 50000000, 13943⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 12175 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 85058⟩, ⟨121, 82644629, 95278⟩, ⟨151, 66225166, 114258⟩, ⟨183, 54644809, 139078⟩, ⟨200, 50000000, 155138⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 53527 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 95424⟩, ⟨121, 82644629, 170919⟩, ⟨151, 66225166, 279629⟩, ⟨183, 54644809, 443905⟩, ⟨200, 50000000, 545972⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 578026 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 164276⟩, ⟨121, 82644629, 739242⟩, ⟨151, 66225166, 1807036⟩, ⟨183, 54644809, 3203382⟩, ⟨200, 50000000, 4106900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨252, 12175, 53527, 578026⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg43

end Layer89
end

end
