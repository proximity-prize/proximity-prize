import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg40
abbrev u : Bank := ⟨bankAt 4 160000,80000⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 80000, 80000, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 801⟩, 80000, 80000, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨15185, 389025, 1462600, 14560000⟩
def ps99 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 92⟩, 46, 17778, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 75⟩, 38, 22353, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 61⟩, 31, 80000, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 26⟩, 13, 80000, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 80000, 80000, [2449, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 56⟩, 28, 80000, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 80000, 80000, [2464, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 80000, 80000, [2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 9 3 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨16440, 430440, 1616890, 17280000⟩
def ps121 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 109⟩, 55, 17778, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 87⟩, 44, 26667, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 60⟩, 30, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 24⟩, 12, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 80000, 80000, [2448, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 89⟩, 45, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 2, 1⟩, 1, 80000, 80000, [2409, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 80000, 80000, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 10 3 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨20205, 468090, 1902510, 21760000⟩
def ps151 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 137⟩, 69, 22093, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 109⟩, 55, 26667, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 82⟩, 41, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 47⟩, 24, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 7⟩, 4, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 80000, 80000, [2474, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 119⟩, 60, 26667, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 33⟩, 17, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 80000, 80000, [2460, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 80000, 80000, [2442, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 12 3 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨22715, 571615, 2313750, 29120000⟩
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 183⟩, 92, 26667, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 153⟩, 77, 30946, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 126⟩, 63, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 94⟩, 47, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 59⟩, 30, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 18⟩, 9, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 80000, 80000, [2435, 2597, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 165⟩, 83, 26667, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 88⟩, 44, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 1⟩, 1, 80000, 80000, [2408, 2465, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 74⟩, 37, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 3, 1⟩, 1, 80000, 80000, [2422, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 80000, 80000, [2555, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 14 4 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨25915, 644405, 2587950, 34560000⟩
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 217⟩, 109, 26667, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 180⟩, 90, 34568, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 171⟩, 86, 38518, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 146⟩, 73, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 115⟩, 58, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 81⟩, 41, 80000, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 42⟩, 21, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨15, 1, 1⟩, 1, 80000, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 197⟩, 99, 29629, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 114⟩, 57, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 2, 19⟩, 10, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 2, 1⟩, 1, 80000, 80000, [2422, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 132⟩, 66, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 3, 1⟩, 1, 80000, 80000, [2423, 2538, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 80000, 80000, [2448, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 15 4 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg40

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg41
abbrev u : Bank := ⟨bankAt 4 130412,80000⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 80000, 80000, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 653⟩, 80000, 80000, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6965, 168062, 335054, 3912360⟩
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 31⟩, 16, 80000, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 14⟩, 7, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 80000, 80000, [2415, 2500, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 80000, 80000, [2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 3 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8220, 190652, 471176, 6259776⟩
def ps121 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 49⟩, 25, 80000, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 33⟩, 17, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 15⟩, 8, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 80000, 80000, [2413, 2490, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 80000, 80000, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 4 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨10730, 229557, 697740, 10302548⟩
def ps151 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 80⟩, 40, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 65⟩, 33, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 49⟩, 25, 80000, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 30⟩, 15, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 9⟩, 5, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 80000, 80000, [2437, 2607, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 80000, 80000, [2609, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 6 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨13240, 283522, 988032, 15910264⟩
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 123⟩, 62, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 95⟩, 48, 80000, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 78⟩, 39, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 59⟩, 30, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 37⟩, 19, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 12⟩, 6, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 80000, 80000, [2430, 2573, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 80000, 80000, [2470, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 8 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨14495, 318662, 1187882, 19561800⟩
def ps200 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 151⟩, 76, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 125⟩, 63, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 109⟩, 55, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 92⟩, 46, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 72⟩, 36, 80000, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 48⟩, 24, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 21⟩, 11, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨9, 1, 1⟩, 1, 80000, 80000, [2414, 2494, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 80000, 80000, [2400, 2427, 2530, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 9 2 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg41

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg42
abbrev u : Bank := ⟨bankAt 4 106530,80000⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 75328, 75328, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 533⟩, 75328, 75328, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6965, 136650, 275870, 2556720⟩
def ps99 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 25⟩, 13, 75328, 75328, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 25⟩, 13, 75328, 75328, [2422, 2533, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 25⟩, 13, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 12⟩, 6, 75328, 75328, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 12⟩, 6, 75328, 75328, [2400, 2427, 2530, 2619]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 1⟩, 1, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 1⟩, 1, 75328, 75328, [2506, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 75328, 75328, [2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 3 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8220, 155475, 388110, 4154670⟩
def ps121 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 40⟩, 20, 75328, 75328, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 40⟩, 20, 75328, 75328, [2419, 2519, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 40⟩, 20, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 27⟩, 14, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 27⟩, 14, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 13⟩, 7, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 13⟩, 7, 75328, 75328, [2403, 2441, 2585, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 1⟩, 1, 75328, 75328, [2409, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 1⟩, 1, 75328, 75328, [2425, 2548, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 75328, 75328, [2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 4 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨10730, 186850, 584040, 6817920⟩
def ps151 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 65⟩, 33, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 65⟩, 33, 75328, 75328, [2413, 2489, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 65⟩, 33, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 41⟩, 21, 75328, 75328, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 41⟩, 21, 75328, 75328, [2398, 2417, 2489, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 26⟩, 13, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 26⟩, 13, 75328, 75328, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 10⟩, 5, 75328, 75328, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 10⟩, 5, 75328, 75328, [2415, 2499, 2619]⟩, ⟨⟨2, 1, 8⟩, ⟨6, 1, 1⟩, 1, 75328, 75328, [2397, 2412, 2469, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 1⟩, 1, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 75328, 75328, [2530, 2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 6 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨13240, 229520, 833320, 10439940⟩
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 99⟩, 50, 80000, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 99⟩, 50, 75328, 75328, [2403, 2442, 2590, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 99⟩, 50, 75328, 75328, [2618, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 79⟩, 40, 75328, 75328, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 79⟩, 40, 75328, 75328, [2417, 2508, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 79⟩, 40, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 66⟩, 33, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 66⟩, 33, 75328, 75328, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 52⟩, 26, 75328, 75328, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 52⟩, 26, 75328, 75328, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 35⟩, 18, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 35⟩, 18, 75328, 75328, [2412, 2484, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 16⟩, 8, 75328, 75328, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 16⟩, 8, 75328, 75328, [2423, 2538, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨8, 1, 1⟩, 1, 75328, 75328, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 1⟩, 1, 75328, 75328, [2618, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 75328, 75328, [2399, 2421, 2505, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 8 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨15750, 258385, 1008370, 12890130⟩
def ps200 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 122⟩, 61, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 122⟩, 61, 75328, 75328, [2400, 2426, 2525, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 122⟩, 61, 75328, 75328, [2594, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 103⟩, 52, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 103⟩, 52, 75328, 75328, [2409, 2470, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 103⟩, 52, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 92⟩, 46, 80000, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 92⟩, 46, 75328, 75328, [2415, 2499, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 92⟩, 46, 75328, 75328, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 79⟩, 40, 80000, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 79⟩, 40, 75328, 75328, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 65⟩, 33, 75328, 75328, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 65⟩, 33, 75328, 75328, [2406, 2456, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 47⟩, 24, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 47⟩, 24, 75328, 75328, [2413, 2490, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨8, 1, 26⟩, 13, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨8, 1, 26⟩, 13, 75328, 75328, [2421, 2529, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨9, 1, 2⟩, 1, 75328, 75328, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨9, 1, 2⟩, 1, 75328, 75328, [2430, 2572, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨10, 1, 1⟩, 1, 75328, 75328, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 10⟩, 5, 75328, 75328, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 2, 10⟩, 5, 75328, 75328, [2413, 2489, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 10⟩, 5, 75328, 75328, [2594, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 2, 1⟩, 1, 75328, 75328, [2402, 2436, 2566, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 2, 1⟩, 1, 75328, 75328, [2403, 2442, 2590, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 75328, 75328, [2559, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 10 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg42

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace Reg43
abbrev u : Bank := ⟨bankAt 4 81212,80000⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 57426, 57426, [2595, 2619]⟩
def prB : Probe := ⟨⟨1, 0, 407⟩, 57426, 57426, [2619]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨6965, 102547, 208104, 1380604⟩
def ps99 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 18⟩, 9, 57426, 57426, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 18⟩, 9, 57426, 57426, [2404, 2446, 2606, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 18⟩, 9, 57426, 57426, [2399, 2422, 2509, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 18⟩, 9, 57426, 57426, [2462, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 9⟩, 5, 57426, 57426, [2397, 2413, 2473, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 9⟩, 5, 57426, 57426, [2410, 2475, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 9⟩, 5, 57426, 57426, [2412, 2485, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 9⟩, 5, 57426, 57426, [2490, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 57426, 57426, [2409, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 1, 1⟩, 1, 57426, 57426, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 1⟩, 1, 57426, 57426, [2448, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2605, 2619]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 3 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨8220, 116352, 300736, 2273936⟩
def ps121 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 29⟩, 15, 57426, 57426, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 29⟩, 15, 57426, 57426, [2400, 2427, 2530, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 29⟩, 15, 57426, 57426, [2422, 2534, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 29⟩, 15, 57426, 57426, [2427, 2558, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 29⟩, 15, 57426, 57426, [2524, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 20⟩, 10, 57426, 57426, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 20⟩, 10, 57426, 57426, [2404, 2446, 2606, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 20⟩, 10, 57426, 57426, [2403, 2441, 2586, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 20⟩, 10, 57426, 57426, [2475, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 11⟩, 6, 57426, 57426, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 11⟩, 6, 57426, 57426, [2413, 2489, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 11⟩, 6, 57426, 57426, [2420, 2523, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 11⟩, 6, 57426, 57426, [2506, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 1⟩, 1, 57426, 57426, [2401, 2431, 2545, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 1⟩, 1, 57426, 57426, [2423, 2538, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 1⟩, 1, 57426, 57426, [2414, 2494, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 1⟩, 1, 57426, 57426, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2511, 2619]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 4 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨10730, 140197, 463160, 3816964⟩
def ps151 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 48⟩, 24, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 48⟩, 24, 57426, 57426, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 48⟩, 24, 57426, 57426, [2412, 2485, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 48⟩, 24, 57426, 57426, [2414, 2494, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 48⟩, 24, 57426, 57426, [2500, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 32⟩, 16, 57426, 57426, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 32⟩, 16, 57426, 57426, [2406, 2455, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 32⟩, 16, 57426, 57426, [2407, 2461, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 32⟩, 16, 57426, 57426, [2481, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 22⟩, 11, 57426, 57426, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 22⟩, 11, 57426, 57426, [2411, 2479, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 22⟩, 11, 57426, 57426, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 22⟩, 11, 57426, 57426, [2586, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 11⟩, 6, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 11⟩, 6, 57426, 57426, [2418, 2514, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 11⟩, 6, 57426, 57426, [2412, 2484, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 11⟩, 6, 57426, 57426, [2616, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 1⟩, 1, 57426, 57426, [2405, 2451, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨6, 1, 1⟩, 1, 57426, 57426, [2406, 2456, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 57426, 57426, [2487, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2424, 2543, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2619]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 6 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨14495, 176592, 688394, 6172112⟩
def ps183 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 77⟩, 39, 57426, 57426, [2399, 2422, 2509, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 77⟩, 39, 57426, 57426, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 77⟩, 39, 57426, 57426, [2405, 2451, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 77⟩, 39, 57426, 57426, [2401, 2432, 2550, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 77⟩, 39, 57426, 57426, [2473, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 54⟩, 27, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 54⟩, 27, 57426, 57426, [2403, 2441, 2585, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 54⟩, 27, 57426, 57426, [2403, 2441, 2586, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 54⟩, 27, 57426, 57426, [2471, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 45⟩, 23, 57426, 57426, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 45⟩, 23, 57426, 57426, [2409, 2470, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 45⟩, 23, 57426, 57426, [2415, 2500, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 45⟩, 23, 57426, 57426, [2493, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 34⟩, 17, 57426, 57426, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 34⟩, 17, 57426, 57426, [2413, 2490, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 34⟩, 17, 57426, 57426, [2407, 2460, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 34⟩, 17, 57426, 57426, [2582, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 22⟩, 11, 57426, 57426, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨7, 1, 22⟩, 11, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨7, 1, 22⟩, 11, 57426, 57426, [2463, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 7⟩, 4, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 7⟩, 4, 57426, 57426, [2403, 2441, 2586, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 7⟩, 4, 57426, 57426, [2480, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 1⟩, 1, 57426, 57426, [2422, 2533, 2619]⟩, ⟨⟨3, 1, 9⟩, ⟨9, 1, 1⟩, 1, 57426, 57426, [2396, 2408, 2453, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨9, 1, 1⟩, 1, 57426, 57426, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2402, 2436, 2565, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2409, 2470, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2408, 2465, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 1⟩, 1, 57426, 57426, [2451, 2619]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 9 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨17005, 202947, 843836, 7877564⟩
def ps200 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 98⟩, 49, 57426, 57426, [2403, 2441, 2586, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 98⟩, 49, 57426, 57426, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 98⟩, 49, 57426, 57426, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 98⟩, 49, 57426, 57426, [2397, 2412, 2469, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 98⟩, 49, 57426, 57426, [2459, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 76⟩, 38, 57426, 57426, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 76⟩, 38, 57426, 57426, [2399, 2422, 2509, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 76⟩, 38, 57426, 57426, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 76⟩, 38, 57426, 57426, [2450, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 58⟩, 29, 57426, 57426, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 58⟩, 29, 57426, 57426, [2406, 2456, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 58⟩, 29, 57426, 57426, [2414, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 58⟩, 29, 57426, 57426, [2485, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 47⟩, 24, 57426, 57426, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 47⟩, 24, 57426, 57426, [2411, 2480, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 47⟩, 24, 57426, 57426, [2406, 2455, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 47⟩, 24, 57426, 57426, [2563, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 35⟩, 18, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 35⟩, 18, 57426, 57426, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 35⟩, 18, 57426, 57426, [2456, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 20⟩, 10, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 20⟩, 10, 57426, 57426, [2402, 2436, 2565, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 20⟩, 10, 57426, 57426, [2469, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨10, 1, 2⟩, 1, 57426, 57426, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨10, 1, 2⟩, 1, 57426, 57426, [2407, 2460, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨10, 1, 2⟩, 1, 57426, 57426, [2480, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨11, 1, 1⟩, 1, 57426, 57426, [2399, 2421, 2505, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨11, 1, 1⟩, 1, 57426, 57426, [2449, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 28⟩, 14, 57426, 57426, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 28⟩, 14, 57426, 57426, [2398, 2417, 2489, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 28⟩, 14, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 28⟩, 14, 57426, 57426, [2433, 2587, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 2, 1⟩, 1, 57426, 57426, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 2, 1⟩, 1, 57426, 57426, [2408, 2465, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 2, 1⟩, 1, 57426, 57426, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 2, 1⟩, 1, 57426, 57426, [2515, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 57426, 57426, [2416, 2505, 2619]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 11 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
end Reg43

end Layer89
end
end

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg40
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 303 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15185⟩, ⟨121, 82644629, 16440⟩, ⟨151, 66225166, 20205⟩, ⟨183, 54644809, 22715⟩, ⟨200, 50000000, 25915⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 11228 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 389025⟩, ⟨121, 82644629, 430440⟩, ⟨151, 66225166, 468090⟩, ⟨183, 54644809, 571615⟩, ⟨200, 50000000, 644405⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 48728 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1462600⟩, ⟨121, 82644629, 1616890⟩, ⟨151, 66225166, 1902510⟩, ⟨183, 54644809, 2313750⟩, ⟨200, 50000000, 2587950⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 808834 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14560000⟩, ⟨121, 82644629, 17280000⟩, ⟨151, 66225166, 21760000⟩, ⟨183, 54644809, 29120000⟩, ⟨200, 50000000, 34560000⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨303, 11228, 48728, 808834⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 319 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15185⟩, ⟨121, 82644629, 16440⟩, ⟨151, 66225166, 20205⟩, ⟨183, 54644809, 22715⟩, ⟨200, 50000000, 25915⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 8448 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 389025⟩, ⟨121, 82644629, 430440⟩, ⟨151, 66225166, 468090⟩, ⟨183, 54644809, 571615⟩, ⟨200, 50000000, 644405⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 36138 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1462600⟩, ⟨121, 82644629, 1616890⟩, ⟨151, 66225166, 1902510⟩, ⟨183, 54644809, 2313750⟩, ⟨200, 50000000, 2587950⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 424192 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14560000⟩, ⟨121, 82644629, 17280000⟩, ⟨151, 66225166, 21760000⟩, ⟨183, 54644809, 29120000⟩, ⟨200, 50000000, 34560000⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨319, 8448, 36138, 424192⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 301 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 15185⟩, ⟨121, 82644629, 16440⟩, ⟨151, 66225166, 20205⟩, ⟨183, 54644809, 22715⟩, ⟨200, 50000000, 25915⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 10916 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 389025⟩, ⟨121, 82644629, 430440⟩, ⟨151, 66225166, 468090⟩, ⟨183, 54644809, 571615⟩, ⟨200, 50000000, 644405⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 47361 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1462600⟩, ⟨121, 82644629, 1616890⟩, ⟨151, 66225166, 1902510⟩, ⟨183, 54644809, 2313750⟩, ⟨200, 50000000, 2587950⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 775297 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14560000⟩, ⟨121, 82644629, 17280000⟩, ⟨151, 66225166, 21760000⟩, ⟨183, 54644809, 29120000⟩, ⟨200, 50000000, 34560000⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨301, 10916, 47361, 775297⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg40
namespace Reg41
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 238 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 8922 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168062⟩, ⟨121, 82644629, 190652⟩, ⟨151, 66225166, 229557⟩, ⟨183, 54644809, 283522⟩, ⟨200, 50000000, 318662⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 37718 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 335054⟩, ⟨121, 82644629, 471176⟩, ⟨151, 66225166, 697740⟩, ⟨183, 54644809, 988032⟩, ⟨200, 50000000, 1187882⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 601769 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 3912360⟩, ⟨121, 82644629, 6259776⟩, ⟨151, 66225166, 10302548⟩, ⟨183, 54644809, 15910264⟩, ⟨200, 50000000, 19561800⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨238, 8922, 37718, 601769⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 253 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 6098 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168062⟩, ⟨121, 82644629, 190652⟩, ⟨151, 66225166, 229557⟩, ⟨183, 54644809, 283522⟩, ⟨200, 50000000, 318662⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 24918 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 335054⟩, ⟨121, 82644629, 471176⟩, ⟨151, 66225166, 697740⟩, ⟨183, 54644809, 988032⟩, ⟨200, 50000000, 1187882⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 288257 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 3912360⟩, ⟨121, 82644629, 6259776⟩, ⟨151, 66225166, 10302548⟩, ⟨183, 54644809, 15910264⟩, ⟨200, 50000000, 19561800⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨253, 6098, 24918, 288257⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 235 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 8619 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168062⟩, ⟨121, 82644629, 190652⟩, ⟨151, 66225166, 229557⟩, ⟨183, 54644809, 283522⟩, ⟨200, 50000000, 318662⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 36383 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 335054⟩, ⟨121, 82644629, 471176⟩, ⟨151, 66225166, 697740⟩, ⟨183, 54644809, 988032⟩, ⟨200, 50000000, 1187882⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 574433 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 3912360⟩, ⟨121, 82644629, 6259776⟩, ⟨151, 66225166, 10302548⟩, ⟨183, 54644809, 15910264⟩, ⟨200, 50000000, 19561800⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨235, 8619, 36383, 574433⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg41
namespace Reg42
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 239 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 15750⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 8228 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136650⟩, ⟨121, 82644629, 155475⟩, ⟨151, 66225166, 186850⟩, ⟨183, 54644809, 229520⟩, ⟨200, 50000000, 258385⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 35199 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 275870⟩, ⟨121, 82644629, 388110⟩, ⟨151, 66225166, 584040⟩, ⟨183, 54644809, 833320⟩, ⟨200, 50000000, 1008370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 481353 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 2556720⟩, ⟨121, 82644629, 4154670⟩, ⟨151, 66225166, 6817920⟩, ⟨183, 54644809, 10439940⟩, ⟨200, 50000000, 12890130⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨239, 8228, 35199, 481353⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 254 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 15750⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 5369 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136650⟩, ⟨121, 82644629, 155475⟩, ⟨151, 66225166, 186850⟩, ⟨183, 54644809, 229520⟩, ⟨200, 50000000, 258385⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 22229 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 275870⟩, ⟨121, 82644629, 388110⟩, ⟨151, 66225166, 584040⟩, ⟨183, 54644809, 833320⟩, ⟨200, 50000000, 1008370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 225254 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 2556720⟩, ⟨121, 82644629, 4154670⟩, ⟨151, 66225166, 6817920⟩, ⟨183, 54644809, 10439940⟩, ⟨200, 50000000, 12890130⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨254, 5369, 22229, 225254⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 236 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 15750⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 7932 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136650⟩, ⟨121, 82644629, 155475⟩, ⟨151, 66225166, 186850⟩, ⟨183, 54644809, 229520⟩, ⟨200, 50000000, 258385⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 33889 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 275870⟩, ⟨121, 82644629, 388110⟩, ⟨151, 66225166, 584040⟩, ⟨183, 54644809, 833320⟩, ⟨200, 50000000, 1008370⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 459024 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 2556720⟩, ⟨121, 82644629, 4154670⟩, ⟨151, 66225166, 6817920⟩, ⟨183, 54644809, 10439940⟩, ⟨200, 50000000, 12890130⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨236, 7932, 33889, 459024⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg42
namespace Reg43
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 241 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 14495⟩, ⟨200, 50000000, 17005⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 7494 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 102547⟩, ⟨121, 82644629, 116352⟩, ⟨151, 66225166, 140197⟩, ⟨183, 54644809, 176592⟩, ⟨200, 50000000, 202947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 32552 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 208104⟩, ⟨121, 82644629, 300736⟩, ⟨151, 66225166, 463160⟩, ⟨183, 54644809, 688394⟩, ⟨200, 50000000, 843836⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 358797 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1380604⟩, ⟨121, 82644629, 2273936⟩, ⟨151, 66225166, 3816964⟩, ⟨183, 54644809, 6172112⟩, ⟨200, 50000000, 7877564⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨241, 7494, 32552, 358797⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 256 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 14495⟩, ⟨200, 50000000, 17005⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4597 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 102547⟩, ⟨121, 82644629, 116352⟩, ⟨151, 66225166, 140197⟩, ⟨183, 54644809, 176592⟩, ⟨200, 50000000, 202947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 19402 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 208104⟩, ⟨121, 82644629, 300736⟩, ⟨151, 66225166, 463160⟩, ⟨183, 54644809, 688394⟩, ⟨200, 50000000, 843836⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 163562 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1380604⟩, ⟨121, 82644629, 2273936⟩, ⟨151, 66225166, 3816964⟩, ⟨183, 54644809, 6172112⟩, ⟨200, 50000000, 7877564⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨256, 4597, 19402, 163562⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 238 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 6965⟩, ⟨121, 82644629, 8220⟩, ⟨151, 66225166, 10730⟩, ⟨183, 54644809, 14495⟩, ⟨200, 50000000, 17005⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 7206 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 102547⟩, ⟨121, 82644629, 116352⟩, ⟨151, 66225166, 140197⟩, ⟨183, 54644809, 176592⟩, ⟨200, 50000000, 202947⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 31269 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 208104⟩, ⟨121, 82644629, 300736⟩, ⟨151, 66225166, 463160⟩, ⟨183, 54644809, 688394⟩, ⟨200, 50000000, 843836⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 341774 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1380604⟩, ⟨121, 82644629, 2273936⟩, ⟨151, 66225166, 3816964⟩, ⟨183, 54644809, 6172112⟩, ⟨200, 50000000, 7877564⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨238, 7206, 31269, 341774⟩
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
