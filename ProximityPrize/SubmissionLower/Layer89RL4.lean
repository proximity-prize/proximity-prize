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
abbrev u : Bank := ⟨bankAt 4 162596,81298⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 81298, 81298, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 813⟩, 81298, 81298, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨13240, 356567, 1329596, 12682488⟩
def ps99 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 79⟩, 40, 16830, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 63⟩, 32, 23500, 81298, [2408, 2433, 2524, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 34⟩, 17, 81298, 81298, [2406, 2424, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 81298, 81298, [2430, 2536, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 26⟩, 13, 81298, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 81298, 81298, [2446, 2611, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 81298, 81298, [2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 11 3 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨15185, 395472, 1486482, 14958832⟩
def ps121 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 93⟩, 47, 18101, 81298, [2413, 2456, 2612, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 90⟩, 45, 22865, 81298, [2512, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 62⟩, 31, 81298, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 33⟩, 17, 81298, 81298, [2426, 2517, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 81298, 81298, [2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 57⟩, 29, 81298, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 81298, 81298, [2468, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 81298, 81298, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 13 3 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨17695, 448182, 1723308, 18861136⟩
def ps151 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 117⟩, 59, 20007, 81298, [2415, 2465, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 103⟩, 52, 25723, 81298, [2460, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 75⟩, 38, 81298, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 46⟩, 23, 81298, 81298, [2421, 2493, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 18⟩, 9, 81298, 81298, [2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 81298, 81298, [2514, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 99⟩, 50, 25405, 81298, [2414, 2461, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 81298, 81298, [2443, 2598, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 81298, 81298, [2579, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 15 4 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨20205, 496573, 2057204, 24389400⟩
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 151⟩, 76, 22865, 81298, [2406, 2424, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 133⟩, 67, 29535, 81298, [2448, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 105⟩, 53, 81298, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 76⟩, 38, 81298, 81298, [2412, 2451, 2593, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 48⟩, 24, 81298, 81298, [2431, 2541, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 19⟩, 10, 81298, 81298, [2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 1⟩, 1, 81298, 81298, [2499, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 137⟩, 69, 26358, 81298, [2423, 2504, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 81298, 81298, [2408, 2433, 2523, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 8⟩, 4, 81298, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 3, 1⟩, 1, 81298, 81298, [2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 81298, 81298, [2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 17 4 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨22715, 561833, 2276900, 28616896⟩
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 177⟩, 89, 24770, 81298, [2408, 2433, 2524, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 171⟩, 86, 31122, 81298, [2482, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 143⟩, 72, 33981, 81298, [2414, 2461, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 115⟩, 58, 81298, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 86⟩, 43, 81298, 81298, [2411, 2447, 2578, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 58⟩, 29, 81298, 81298, [2427, 2522, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 29⟩, 15, 81298, 81298, [2446, 2611, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 81298, 81298, [2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 1⟩, 1, 81298, 81298, [2443, 2597, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 60⟩, 30, 81298, 81298, [2403, 2410, 2435, 2526, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 3, 1⟩, 1, 81298, 81298, [2456, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 81298, 81298, [2586, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 19 4 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 114692,81298⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 81098, 81098, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 574⟩, 81098, 81098, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 125987, 166082, 1032228⟩
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 10⟩, 5, 81098, 81098, [2406, 2424, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 81098, 81098, [2434, 2555, 2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 143557, 275064, 2637916⟩
def ps121 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 24⟩, 12, 81298, 81298, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 9⟩, 5, 81098, 81098, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 81098, 81098, [2435, 2560, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 81098, 81098, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 174932, 464478, 5505216⟩
def ps151 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 49⟩, 25, 81298, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 42⟩, 21, 81298, 81298, [2427, 2522, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 22⟩, 11, 81298, 81298, [2412, 2452, 2597, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 2⟩, 1, 81098, 81098, [2405, 2420, 2474, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 81098, 81098, [2463, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 81098, 81098, [2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 8 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨10730, 217602, 687660, 9404744⟩
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 83⟩, 42, 81298, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 81⟩, 41, 81298, 81298, [2435, 2560, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 61⟩, 31, 81298, 81298, [2418, 2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 41⟩, 21, 81298, 81298, [2407, 2428, 2505, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 21⟩, 11, 81298, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 81098, 81098, [2406, 2424, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 81098, 81098, [2560, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 9 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13240, 245212, 842322, 11927968⟩
def ps200 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 105⟩, 53, 81298, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 88⟩, 44, 81298, 81298, [2425, 2513, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 68⟩, 34, 81298, 81298, [2412, 2452, 2597, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 48⟩, 24, 81298, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 28⟩, 14, 81298, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 7⟩, 4, 81098, 81098, [2408, 2434, 2528, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 81098, 81098, [2449, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 13⟩, 7, 81098, 81098, [2509, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 81098, 81098, [2541, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 81098, 81098, [2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 11 3 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 94602,81298⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 66893, 66893, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 474⟩, 66893, 66893, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 103387, 134572, 662214⟩
def ps99 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 8⟩, 4, 67210, 67210, [2406, 2424, 2489, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 8⟩, 4, 66893, 66893, [2428, 2527, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 8⟩, 4, 66893, 66893, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 1⟩, 1, 66893, 66893, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 1⟩, 1, 66893, 66893, [2588, 2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 118447, 229174, 1797438⟩
def ps121 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 20⟩, 10, 67845, 67845, [2406, 2424, 2489, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 20⟩, 10, 67211, 67211, [2426, 2517, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 20⟩, 10, 66893, 66893, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 8⟩, 4, 67210, 67210, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 8⟩, 4, 66893, 66893, [2431, 2541, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 8⟩, 4, 66893, 66893, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 1, 1⟩, 1, 66893, 66893, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 1⟩, 1, 66893, 66893, [2601, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 66893, 66893, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 143547, 389828, 3689478⟩
def ps151 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 40⟩, 20, 69434, 69434, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 40⟩, 20, 68163, 68163, [2421, 2493, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 40⟩, 20, 67211, 67211, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 36⟩, 18, 68163, 68163, [2404, 2414, 2451, 2584, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 36⟩, 18, 67211, 67211, [2564, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 19⟩, 10, 67528, 67528, [2412, 2452, 2597, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 19⟩, 10, 66893, 66893, [2409, 2438, 2544, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 3⟩, 2, 66893, 66893, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 3⟩, 2, 66893, 66893, [2410, 2443, 2562, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 66893, 66893, [2412, 2452, 2597, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 66893, 66893, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 66893, 66893, [2605, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 8 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11985, 178687, 590452, 6338334⟩
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 68⟩, 34, 75265, 75265, [2405, 2420, 2474, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 68⟩, 34, 70704, 70704, [2415, 2466, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 68⟩, 34, 67845, 67845, [2619]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 54⟩, 27, 69433, 69433, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 54⟩, 27, 67845, 67845, [2482, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 38⟩, 19, 68163, 68163, [2412, 2452, 2597, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 38⟩, 19, 67211, 67211, [2411, 2447, 2577, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 21⟩, 11, 67211, 67211, [2403, 2410, 2435, 2526, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 21⟩, 11, 66893, 66893, [2410, 2443, 2562, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 5⟩, 3, 66893, 66893, [2403, 2411, 2439, 2541, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 5⟩, 3, 66893, 66893, [2420, 2489, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨7, 1, 1⟩, 1, 66893, 66893, [2407, 2429, 2509, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 1⟩, 1, 66893, 66893, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 66893, 66893, [2473, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 10 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13240, 202532, 727492, 8135772⟩
def ps200 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 87⟩, 44, 77169, 77169, [2409, 2438, 2543, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 87⟩, 44, 73562, 73562, [2415, 2466, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 87⟩, 44, 68480, 68480, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 1, 78⟩, 39, 72292, 72292, [2410, 2442, 2558, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 78⟩, 39, 68163, 68163, [2545, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 62⟩, 31, 70069, 70069, [2420, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 62⟩, 31, 67846, 67846, [2413, 2457, 2617, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 45⟩, 23, 68163, 68163, [2408, 2433, 2524, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 45⟩, 23, 67211, 67211, [2409, 2438, 2543, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 29⟩, 15, 67528, 67528, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 29⟩, 15, 66893, 66893, [2415, 2466, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 12⟩, 6, 67210, 67210, [2405, 2419, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 12⟩, 6, 66893, 66893, [2425, 2512, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨8, 1, 1⟩, 1, 66893, 66893, [2406, 2424, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 1⟩, 1, 66893, 66893, [2618, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 11⟩, 6, 66893, 66893, [2426, 2517, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 66893, 66893, [2455, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 66893, 66893, [2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 11 3 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 70448,70448⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 49813, 49813, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 353⟩, 49813, 49813, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 76723, 98998, 352240⟩
def ps99 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 6⟩, 3, 50914, 50914, [2408, 2434, 2528, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 6⟩, 3, 50363, 50363, [2409, 2438, 2543, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 6⟩, 3, 50088, 50088, [2429, 2531, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 6⟩, 3, 49813, 49813, [2430, 2536, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 6⟩, 3, 49813, 49813, [2528, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 50638, 50638, [2427, 2522, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 50088, 50088, [2433, 2550, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 49813, 49813, [2427, 2522, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 49813, 49813, [2497, 2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 5 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 86763, 169446, 915824⟩
def ps121 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 14⟩, 7, 51739, 51739, [2405, 2419, 2470, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 14⟩, 7, 50913, 50913, [2403, 2410, 2435, 2526, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 14⟩, 7, 50363, 50363, [2421, 2494, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 14⟩, 7, 50088, 50088, [2420, 2489, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 14⟩, 7, 49813, 49813, [2514, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 6⟩, 3, 50913, 50913, [2403, 2410, 2435, 2526, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 6⟩, 3, 50363, 50363, [2407, 2428, 2504, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨2, 1, 6⟩, 3, 50088, 50088, [2431, 2540, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨2, 1, 6⟩, 3, 49813, 49813, [2438, 2573, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 6⟩, 3, 49813, 49813, [2546, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 50363, 50363, [2422, 2498, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 50088, 50088, [2432, 2545, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 49813, 49813, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 49813, 49813, [2597, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 49813, 49813, [2552, 2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 6 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 106843, 310342, 2042992⟩
def ps151 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 30⟩, 15, 54491, 54491, [2411, 2447, 2578, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 30⟩, 15, 52015, 52015, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 30⟩, 15, 51189, 51189, [2417, 2476, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 30⟩, 15, 50363, 50363, [2413, 2456, 2613, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 30⟩, 15, 50088, 50088, [2498, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 18⟩, 9, 51739, 51739, [2422, 2498, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 18⟩, 9, 50638, 50638, [2426, 2517, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 18⟩, 9, 50088, 50088, [2420, 2489, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 18⟩, 9, 49813, 49813, [2489, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 6⟩, 3, 50638, 50638, [2407, 2428, 2504, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 6⟩, 3, 50088, 50088, [2418, 2480, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 6⟩, 3, 49813, 49813, [2421, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 6⟩, 3, 49813, 49813, [2507, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 50363, 50363, [2428, 2526, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 50088, 50088, [2411, 2447, 2578, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 49813, 49813, [2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 49813, 49813, [2435, 2559, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 8 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11985, 135708, 485498, 3663296⟩
def ps183 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 53⟩, 27, 55867, 55867, [2418, 2480, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 53⟩, 27, 54216, 54216, [2405, 2419, 2470, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 53⟩, 27, 52840, 52840, [2412, 2452, 2597, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 53⟩, 27, 51189, 51189, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 53⟩, 27, 50363, 50363, [2474, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 49⟩, 25, 54491, 54491, [2449, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 1, 49⟩, 25, 52290, 52290, [2407, 2429, 2508, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 49⟩, 25, 50363, 50363, [2415, 2466, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 36⟩, 18, 53115, 53115, [2425, 2513, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 36⟩, 18, 51464, 51464, [2427, 2522, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 36⟩, 18, 50638, 50638, [2421, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 36⟩, 18, 50088, 50088, [2484, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 24⟩, 12, 51739, 51739, [2411, 2448, 2582, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 24⟩, 12, 50638, 50638, [2420, 2489, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 24⟩, 12, 50088, 50088, [2422, 2499, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 24⟩, 12, 49813, 49813, [2499, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 12⟩, 6, 50638, 50638, [2403, 2411, 2440, 2544, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 12⟩, 6, 50363, 50363, [2420, 2489, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 12⟩, 6, 49813, 49813, [2407, 2429, 2508, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 12⟩, 6, 49813, 49813, [2588, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 1⟩, 1, 50363, 50363, [2405, 2419, 2470, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 1⟩, 1, 50088, 50088, [2429, 2531, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 1⟩, 1, 49813, 49813, [2425, 2512, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 1⟩, 1, 49813, 49813, [2610, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 1⟩, 1, 50088, 50088, [2427, 2522, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 2, 1⟩, 1, 49813, 49813, [2403, 2410, 2435, 2525, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 10 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨14495, 155788, 609264, 4790464⟩
def ps200 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 69⟩, 35, 55592, 55592, [2420, 2490, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 69⟩, 35, 54766, 54766, [2406, 2424, 2489, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 69⟩, 35, 53666, 53666, [2410, 2442, 2558, 2619]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 69⟩, 35, 52565, 52565, [2425, 2513, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 69⟩, 35, 50914, 50914, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 58⟩, 29, 54216, 54216, [2441, 2588, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 1, 58⟩, 29, 52290, 52290, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 1, 58⟩, 29, 50363, 50363, [2414, 2461, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 46⟩, 23, 53116, 53116, [2424, 2508, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 46⟩, 23, 51739, 51739, [2426, 2517, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 46⟩, 23, 50638, 50638, [2422, 2498, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 46⟩, 23, 50088, 50088, [2483, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 33⟩, 17, 52014, 52014, [2409, 2438, 2543, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 33⟩, 17, 50913, 50913, [2418, 2480, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 33⟩, 17, 50088, 50088, [2423, 2503, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 33⟩, 17, 49813, 49813, [2494, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 21⟩, 11, 50914, 50914, [2403, 2411, 2440, 2544, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 21⟩, 11, 50363, 50363, [2420, 2489, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 21⟩, 11, 49813, 49813, [2409, 2438, 2543, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 21⟩, 11, 49813, 49813, [2573, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 9⟩, 5, 50363, 50363, [2403, 2411, 2439, 2541, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨8, 1, 9⟩, 5, 50088, 50088, [2426, 2517, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨8, 1, 9⟩, 5, 49813, 49813, [2423, 2503, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 9⟩, 5, 49813, 49813, [2590, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 1⟩, 1, 50088, 50088, [2418, 2480, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 1⟩, 1, 49813, 49813, [2420, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 1⟩, 1, 49813, 49813, [2484, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 12⟩, 6, 50363, 50363, [2428, 2526, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 12⟩, 6, 50088, 50088, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 12⟩, 6, 49813, 49813, [2408, 2434, 2528, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨5, 2, 1⟩, 1, 50088, 50088, [2424, 2508, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨5, 2, 1⟩, 1, 49813, 49813, [2411, 2448, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 49813, 49813, [2459, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 12 3 ps200 e := by decide +kernel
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
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 275 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 13240⟩, ⟨121, 82644629, 15185⟩, ⟨151, 66225166, 17695⟩, ⟨183, 54644809, 20205⟩, ⟨200, 50000000, 22715⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 15198 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 356567⟩, ⟨121, 82644629, 395472⟩, ⟨151, 66225166, 448182⟩, ⟨183, 54644809, 496573⟩, ⟨200, 50000000, 561833⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 66931 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1329596⟩, ⟨121, 82644629, 1486482⟩, ⟨151, 66225166, 1723308⟩, ⟨183, 54644809, 2057204⟩, ⟨200, 50000000, 2276900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 1373007 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12682488⟩, ⟨121, 82644629, 14958832⟩, ⟨151, 66225166, 18861136⟩, ⟨183, 54644809, 24389400⟩, ⟨200, 50000000, 28616896⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨275, 15198, 66931, 1373007⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 304 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 13240⟩, ⟨121, 82644629, 15185⟩, ⟨151, 66225166, 17695⟩, ⟨183, 54644809, 20205⟩, ⟨200, 50000000, 22715⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 7679 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 356567⟩, ⟨121, 82644629, 395472⟩, ⟨151, 66225166, 448182⟩, ⟨183, 54644809, 496573⟩, ⟨200, 50000000, 561833⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 32690 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1329596⟩, ⟨121, 82644629, 1486482⟩, ⟨151, 66225166, 1723308⟩, ⟨183, 54644809, 2057204⟩, ⟨200, 50000000, 2276900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 339184 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12682488⟩, ⟨121, 82644629, 14958832⟩, ⟨151, 66225166, 18861136⟩, ⟨183, 54644809, 24389400⟩, ⟨200, 50000000, 28616896⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨304, 7679, 32690, 339184⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 273 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 13240⟩, ⟨121, 82644629, 15185⟩, ⟨151, 66225166, 17695⟩, ⟨183, 54644809, 20205⟩, ⟨200, 50000000, 22715⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 14228 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 356567⟩, ⟨121, 82644629, 395472⟩, ⟨151, 66225166, 448182⟩, ⟨183, 54644809, 496573⟩, ⟨200, 50000000, 561833⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 62510 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1329596⟩, ⟨121, 82644629, 1486482⟩, ⟨151, 66225166, 1723308⟩, ⟨183, 54644809, 2057204⟩, ⟨200, 50000000, 2276900⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 1252264 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12682488⟩, ⟨121, 82644629, 14958832⟩, ⟨151, 66225166, 18861136⟩, ⟨183, 54644809, 24389400⟩, ⟨200, 50000000, 28616896⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨273, 14228, 62510, 1252264⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg40
namespace Reg41
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 214 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 10730⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 12565 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 125987⟩, ⟨121, 82644629, 143557⟩, ⟨151, 66225166, 174932⟩, ⟨183, 54644809, 217602⟩, ⟨200, 50000000, 245212⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 54463 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166082⟩, ⟨121, 82644629, 275064⟩, ⟨151, 66225166, 464478⟩, ⟨183, 54644809, 687660⟩, ⟨200, 50000000, 842322⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 910521 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1032228⟩, ⟨121, 82644629, 2637916⟩, ⟨151, 66225166, 5505216⟩, ⟨183, 54644809, 9404744⟩, ⟨200, 50000000, 11927968⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨214, 12565, 54463, 910521⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 243 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 10730⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4909 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 125987⟩, ⟨121, 82644629, 143557⟩, ⟨151, 66225166, 174932⟩, ⟨183, 54644809, 217602⟩, ⟨200, 50000000, 245212⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 19614 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166082⟩, ⟨121, 82644629, 275064⟩, ⟨151, 66225166, 464478⟩, ⟨183, 54644809, 687660⟩, ⟨200, 50000000, 842322⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 181283 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1032228⟩, ⟨121, 82644629, 2637916⟩, ⟨151, 66225166, 5505216⟩, ⟨183, 54644809, 9404744⟩, ⟨200, 50000000, 11927968⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨243, 4909, 19614, 181283⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 212 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 10730⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 11605 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 125987⟩, ⟨121, 82644629, 143557⟩, ⟨151, 66225166, 174932⟩, ⟨183, 54644809, 217602⟩, ⟨200, 50000000, 245212⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 50096 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 166082⟩, ⟨121, 82644629, 275064⟩, ⟨151, 66225166, 464478⟩, ⟨183, 54644809, 687660⟩, ⟨200, 50000000, 842322⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 825352 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1032228⟩, ⟨121, 82644629, 2637916⟩, ⟨151, 66225166, 5505216⟩, ⟨183, 54644809, 9404744⟩, ⟨200, 50000000, 11927968⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨212, 11605, 50096, 825352⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg41
namespace Reg42
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 216 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 12043 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 103387⟩, ⟨121, 82644629, 118447⟩, ⟨151, 66225166, 143547⟩, ⟨183, 54644809, 178687⟩, ⟨200, 50000000, 202532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 52631 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 134572⟩, ⟨121, 82644629, 229174⟩, ⟨151, 66225166, 389828⟩, ⟨183, 54644809, 590452⟩, ⟨200, 50000000, 727492⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 746078 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 662214⟩, ⟨121, 82644629, 1797438⟩, ⟨151, 66225166, 3689478⟩, ⟨183, 54644809, 6338334⟩, ⟨200, 50000000, 8135772⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨216, 12043, 52631, 746078⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 244 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4331 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 103387⟩, ⟨121, 82644629, 118447⟩, ⟨151, 66225166, 143547⟩, ⟨183, 54644809, 178687⟩, ⟨200, 50000000, 202532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 17526 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 134572⟩, ⟨121, 82644629, 229174⟩, ⟨151, 66225166, 389828⟩, ⟨183, 54644809, 590452⟩, ⟨200, 50000000, 727492⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 144577 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 662214⟩, ⟨121, 82644629, 1797438⟩, ⟨151, 66225166, 3689478⟩, ⟨183, 54644809, 6338334⟩, ⟨200, 50000000, 8135772⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨244, 4331, 17526, 144577⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 213 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 11089 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 103387⟩, ⟨121, 82644629, 118447⟩, ⟨151, 66225166, 143547⟩, ⟨183, 54644809, 178687⟩, ⟨200, 50000000, 202532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 48285 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 134572⟩, ⟨121, 82644629, 229174⟩, ⟨151, 66225166, 389828⟩, ⟨183, 54644809, 590452⟩, ⟨200, 50000000, 727492⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 675827 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 662214⟩, ⟨121, 82644629, 1797438⟩, ⟨151, 66225166, 3689478⟩, ⟨183, 54644809, 6338334⟩, ⟨200, 50000000, 8135772⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨213, 11089, 48285, 675827⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg42
namespace Reg43
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 216 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 11423 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 76723⟩, ⟨121, 82644629, 86763⟩, ⟨151, 66225166, 106843⟩, ⟨183, 54644809, 135708⟩, ⟨200, 50000000, 155788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 50464 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98998⟩, ⟨121, 82644629, 169446⟩, ⟨151, 66225166, 310342⟩, ⟨183, 54644809, 485498⟩, ⟨200, 50000000, 609264⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 551526 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 352240⟩, ⟨121, 82644629, 915824⟩, ⟨151, 66225166, 2042992⟩, ⟨183, 54644809, 3663296⟩, ⟨200, 50000000, 4790464⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨216, 11423, 50464, 551526⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 245 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 3643 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 76723⟩, ⟨121, 82644629, 86763⟩, ⟨151, 66225166, 106843⟩, ⟨183, 54644809, 135708⟩, ⟨200, 50000000, 155788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 15053 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98998⟩, ⟨121, 82644629, 169446⟩, ⟨151, 66225166, 310342⟩, ⟨183, 54644809, 485498⟩, ⟨200, 50000000, 609264⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 103601 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 352240⟩, ⟨121, 82644629, 915824⟩, ⟨151, 66225166, 2042992⟩, ⟨183, 54644809, 3663296⟩, ⟨200, 50000000, 4790464⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨245, 3643, 15053, 103601⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 214 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 10474 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 76723⟩, ⟨121, 82644629, 86763⟩, ⟨151, 66225166, 106843⟩, ⟨183, 54644809, 135708⟩, ⟨200, 50000000, 155788⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 46146 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98998⟩, ⟨121, 82644629, 169446⟩, ⟨151, 66225166, 310342⟩, ⟨183, 54644809, 485498⟩, ⟨200, 50000000, 609264⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 499211 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 352240⟩, ⟨121, 82644629, 915824⟩, ⟨151, 66225166, 2042992⟩, ⟨183, 54644809, 3663296⟩, ⟨200, 50000000, 4790464⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨214, 10474, 46146, 499211⟩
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
