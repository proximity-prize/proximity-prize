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
abbrev u : Bank := ⟨bankAt 4 183800,91900⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 91900, 91900, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 920⟩, 91900, 91900, [2599]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨13240, 401485, 1492160, 14704000⟩
def ps99 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 81⟩, 41, 17145, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 66⟩, 33, 20423, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 37⟩, 19, 91900, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 91900, 91900, [2437, 2552, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 28⟩, 14, 91900, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 91900, 91900, [2454, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 91900, 91900, [2599]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 8 3 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨15185, 446665, 1674880, 17277200⟩
def ps121 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 95⟩, 48, 18153, 91900, [2411, 2429, 2495, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 69⟩, 35, 91900, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 29⟩, 15, 91900, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 91900, 91900, [2461, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 64⟩, 32, 91900, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 91900, 91900, [2476, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 91900, 91900, [2599]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 9 3 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨17695, 494355, 1944330, 21688400⟩
def ps151 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 119⟩, 60, 20423, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 99⟩, 50, 30634, 91900, [2409, 2420, 2461, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 84⟩, 42, 91900, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 44⟩, 22, 91900, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 91900, 91900, [2415, 2448, 2569, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 102⟩, 51, 24456, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 91900, 91900, [2451, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 91900, 91900, [2590, 2599]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 10 3 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨20205, 558930, 2322270, 28672800⟩
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 157⟩, 79, 22691, 91900, [2412, 2434, 2514, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 129⟩, 65, 30634, 91900, [2411, 2429, 2495, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 118⟩, 59, 91900, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 80⟩, 40, 91900, 91900, [2407, 2411, 2425, 2476, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 37⟩, 19, 91900, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 91900, 91900, [2428, 2509, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 139⟩, 70, 29499, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 34⟩, 17, 91900, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 91900, 91900, [2415, 2448, 2569, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 7⟩, 4, 91900, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 3, 1⟩, 1, 91900, 91900, [2430, 2519, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 91900, 91900, [2599]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 12 4 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨22715, 632975, 2568880, 33451600⟩
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 183⟩, 92, 25717, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 148⟩, 74, 30634, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 129⟩, 65, 91900, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 91⟩, 46, 91900, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 48⟩, 24, 91900, 91900, [2408, 2415, 2440, 2532, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 1⟩, 1, 91900, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 165⟩, 83, 30634, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 85⟩, 43, 91900, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 1⟩, 1, 91900, 91900, [2450, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 66⟩, 33, 91900, 91900, [2407, 2411, 2426, 2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 3, 1⟩, 1, 91900, 91900, [2431, 2524, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 91900, 91900, [2597, 2599]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 13 4 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 122954,91900⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 86942, 86942, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 615⟩, 86942, 86942, [2599]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 136759, 185764, 1352494⟩
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 12⟩, 6, 86942, 86942, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 86942, 86942, [2430, 2519, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 86942, 86942, [2599]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 2 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 156839, 308718, 3319758⟩
def ps121 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 28⟩, 14, 86942, 86942, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 12⟩, 6, 86942, 86942, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 86942, 86942, [2432, 2528, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 86942, 86942, [2599]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 3 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 190724, 508946, 6639516⟩
def ps151 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 55⟩, 28, 86942, 86942, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 40⟩, 20, 86942, 86942, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 23⟩, 12, 86942, 86942, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 4⟩, 2, 86942, 86942, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 86942, 86942, [2459, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 86942, 86942, [2599]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 5 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11985, 235904, 757520, 11065860⟩
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 91⟩, 46, 91900, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 78⟩, 39, 86942, 86942, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 63⟩, 32, 86942, 86942, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 46⟩, 23, 86942, 86942, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 26⟩, 13, 86942, 86942, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 4⟩, 2, 86942, 86942, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 1⟩, 1, 86942, 86942, [2458, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 86942, 86942, [2558, 2599]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 7 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13240, 266024, 926154, 14016756⟩
def ps200 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 115⟩, 58, 91900, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 88⟩, 44, 91900, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 73⟩, 37, 86942, 86942, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 54⟩, 27, 86942, 86942, [2407, 2410, 2421, 2461, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 34⟩, 17, 86942, 86942, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 9⟩, 5, 86942, 86942, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 86942, 86942, [2446, 2594, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 86942, 86942, [2487, 2599]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 8 2 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 101378,91900⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 71685, 71685, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 507⟩, 71685, 71685, [2599]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 112673, 152768, 912402⟩
def ps99 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 10⟩, 5, 71685, 71685, [2409, 2420, 2460, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 10⟩, 5, 71685, 71685, [2435, 2542, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 10⟩, 5, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 11⟩, ⟨2, 1, 1⟩, 1, 71685, 71685, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 1, 1⟩, 1, 71685, 71685, [2508, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 71685, 71685, [2599]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 2 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 128988, 259856, 2230316⟩
def ps121 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 23⟩, 12, 71685, 71685, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 23⟩, 12, 71685, 71685, [2432, 2528, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 23⟩, 12, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 11⟩, 6, 71685, 71685, [2411, 2429, 2495, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 11⟩, 6, 71685, 71685, [2410, 2425, 2480, 2599]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 1⟩, 1, 71685, 71685, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 1⟩, 1, 71685, 71685, [2517, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 71685, 71685, [2599]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 3 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 156598, 434062, 4460632⟩
def ps151 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 45⟩, 23, 71685, 71685, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 45⟩, 23, 71685, 71685, [2428, 2509, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 45⟩, 23, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 33⟩, 17, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 33⟩, 17, 71685, 71685, [2432, 2528, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 33⟩, 17, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 20⟩, 10, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 20⟩, 10, 71685, 71685, [2410, 2424, 2476, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 6⟩, 3, 71685, 71685, [2409, 2420, 2461, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 6⟩, 3, 71685, 71685, [2421, 2476, 2599]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 71685, 71685, [2411, 2429, 2495, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 71685, 71685, [2599]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 5 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨11985, 195503, 648238, 7603350⟩
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 76⟩, 38, 71685, 71685, [2410, 2424, 2476, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 76⟩, 38, 71685, 71685, [2424, 2490, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 76⟩, 38, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 54⟩, 27, 71685, 71685, [2409, 2420, 2461, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 54⟩, 27, 71685, 71685, [2434, 2537, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 54⟩, 27, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 40⟩, 20, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 40⟩, 20, 71685, 71685, [2410, 2425, 2480, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 25⟩, 13, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 25⟩, 13, 71685, 71685, [2418, 2462, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 8⟩, 4, 71685, 71685, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 8⟩, 4, 71685, 71685, [2428, 2509, 2599]⟩, ⟨⟨2, 1, 7⟩, ⟨7, 1, 1⟩, 1, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 1⟩, 1, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 71685, 71685, [2475, 2599]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 7 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨13240, 219348, 796698, 9529532⟩
def ps200 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 95⟩, 48, 91240, 91240, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 95⟩, 48, 71685, 71685, [2417, 2458, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 95⟩, 48, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 75⟩, 38, 71685, 71685, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 75⟩, 38, 71685, 71685, [2427, 2505, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 75⟩, 38, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 63⟩, 32, 71685, 71685, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 63⟩, 32, 71685, 71685, [2433, 2533, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 63⟩, 32, 71685, 71685, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 49⟩, 25, 71685, 71685, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 49⟩, 25, 71685, 71685, [2413, 2438, 2530, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 34⟩, 17, 71685, 71685, [2409, 2420, 2460, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 34⟩, 17, 71685, 71685, [2423, 2485, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 15⟩, 8, 71685, 71685, [2407, 2411, 2426, 2480, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 15⟩, 8, 71685, 71685, [2431, 2523, 2599]⟩, ⟨⟨2, 1, 11⟩, ⟨8, 1, 1⟩, 1, 71685, 71685, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨8, 1, 1⟩, 1, 71685, 71685, [2540, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 71685, 71685, [2409, 2420, 2460, 2599]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 8 2 ps200 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 75270,75270⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨29, 0, 1⟩, 53224, 53224, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 377⟩, 53224, 53224, [2599]⟩
theorem ordok : OrdinaryOK u 200 prA prB := by decide +kernel
abbrev c99 : Four := ⟨5710, 82800, 109530, 451620⟩
def ps99 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 7⟩, 4, 53224, 53224, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 7⟩, 4, 53224, 53224, [2412, 2434, 2515, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 7⟩, 4, 53224, 53224, [2435, 2543, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 7⟩, 4, 53224, 53224, [2441, 2571, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 7⟩, 4, 53224, 53224, [2544, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 53224, 53224, [2423, 2486, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 53224, 53224, [2433, 2533, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 53224, 53224, [2433, 2533, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 53224, 53224, [2509, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 53224, 53224, [2599]⟩]
theorem ok99 : Entries4 u 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard4 u c99 2 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
abbrev c121 : Four := ⟨6965, 95350, 190510, 1204320⟩
def ps121 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 17⟩, 9, 53224, 53224, [2411, 2430, 2499, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 17⟩, 9, 53224, 53224, [2413, 2439, 2534, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 17⟩, 9, 53224, 53224, [2434, 2538, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 17⟩, 9, 53224, 53224, [2437, 2552, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 17⟩, 9, 53224, 53224, [2536, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 8⟩, 4, 53224, 53224, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 8⟩, 4, 53224, 53224, [2415, 2448, 2569, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 8⟩, 4, 53224, 53224, [2412, 2434, 2515, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 8⟩, 4, 53224, 53224, [2485, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 53224, 53224, [2418, 2463, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 53224, 53224, [2432, 2529, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 53224, 53224, [2409, 2420, 2460, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 53224, 53224, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 53224, 53224, [2566, 2599]⟩]
theorem ok121 : Entries4 u 121 81 ps121 := by decide +kernel
theorem guard121 : ∀e∈es, Guard4 u c121 3 2 ps121 e := by decide +kernel
theorem go121 : u.Fit 121 := by decide +kernel
abbrev c151 : Four := ⟨9475, 115430, 341050, 2408640⟩
def ps151 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 33⟩, 17, 53224, 53224, [2409, 2420, 2460, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 33⟩, 17, 53224, 53224, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 33⟩, 17, 53224, 53224, [2424, 2491, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 33⟩, 17, 53224, 53224, [2424, 2490, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 33⟩, 17, 53224, 53224, [2514, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 17⟩, 9, 53224, 53224, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 17⟩, 9, 53224, 53224, [2417, 2458, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 17⟩, 9, 53224, 53224, [2417, 2458, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 17⟩, 9, 53224, 53224, [2493, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 8⟩, 4, 53224, 53224, [2410, 2425, 2480, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 8⟩, 4, 53224, 53224, [2426, 2499, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 8⟩, 4, 53224, 53224, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 8⟩, 4, 53224, 53224, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 53224, 53224, [2426, 2499, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 53224, 53224, [2415, 2448, 2569, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 53224, 53224, [2480, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 53224, 53224, [2446, 2594, 2599]⟩]
theorem ok151 : Entries4 u 151 81 ps151 := by decide +kernel
theorem guard151 : ∀e∈es, Guard4 u c151 5 2 ps151 e := by decide +kernel
theorem go151 : u.Fit 151 := by decide +kernel
abbrev c183 : Four := ⟨13240, 146805, 532600, 4290390⟩
def ps183 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 58⟩, 29, 53224, 53224, [2415, 2448, 2569, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 58⟩, 29, 53224, 53224, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 58⟩, 29, 53224, 53224, [2419, 2467, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 58⟩, 29, 53224, 53224, [2414, 2443, 2550, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 58⟩, 29, 53224, 53224, [2490, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 43⟩, 22, 53224, 53224, [2409, 2420, 2461, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 43⟩, 22, 53224, 53224, [2411, 2430, 2499, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨3, 1, 43⟩, 22, 53224, 53224, [2431, 2524, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨3, 1, 43⟩, 22, 53224, 53224, [2438, 2557, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 43⟩, 22, 53224, 53224, [2534, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 35⟩, 18, 53224, 53224, [2410, 2424, 2476, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 35⟩, 18, 53224, 53224, [2417, 2457, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 35⟩, 18, 53224, 53224, [2416, 2453, 2589, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 35⟩, 18, 53224, 53224, [2488, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 25⟩, 13, 53224, 53224, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 25⟩, 13, 53224, 53224, [2420, 2472, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 25⟩, 13, 53224, 53224, [2427, 2505, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 25⟩, 13, 53224, 53224, [2510, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 15⟩, 8, 53224, 53224, [2409, 2420, 2460, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 15⟩, 8, 53224, 53224, [2428, 2510, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 15⟩, 8, 53224, 53224, [2421, 2476, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 15⟩, 8, 53224, 53224, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 2⟩, 1, 53224, 53224, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨7, 1, 2⟩, 1, 53224, 53224, [2407, 2410, 2421, 2461, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨7, 1, 2⟩, 1, 53224, 53224, [2479, 2599]⟩, ⟨⟨2, 1, 25⟩, ⟨8, 1, 1⟩, 1, 53224, 53224, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨8, 1, 1⟩, 1, 53224, 53224, [2448, 2599]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 1⟩, 1, 53224, 53224, [2431, 2523, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 2, 1⟩, 1, 53224, 53224, [2413, 2439, 2534, 2599]⟩]
theorem ok183 : Entries4 u 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard4 u c183 8 2 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
abbrev c200 : Four := ⟨14495, 168140, 659260, 5569980⟩
def ps200 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 75⟩, 38, 53224, 53224, [2417, 2457, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 75⟩, 38, 53224, 53224, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 75⟩, 38, 53224, 53224, [2415, 2448, 2570, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 75⟩, 38, 53224, 53224, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 75⟩, 38, 53224, 53224, [2474, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 53⟩, 27, 53224, 53224, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 53⟩, 27, 53224, 53224, [2411, 2429, 2495, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨4, 1, 53⟩, 27, 53224, 53224, [2431, 2524, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨4, 1, 53⟩, 27, 53224, 53224, [2439, 2562, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 53⟩, 27, 53224, 53224, [2531, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 45⟩, 23, 53224, 53224, [2409, 2420, 2460, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 45⟩, 23, 53224, 53224, [2416, 2453, 2589, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 45⟩, 23, 53224, 53224, [2418, 2462, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 45⟩, 23, 53224, 53224, [2487, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 35⟩, 18, 53224, 53224, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 35⟩, 18, 53224, 53224, [2420, 2472, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 35⟩, 18, 53224, 53224, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 35⟩, 18, 53224, 53224, [2572, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 24⟩, 12, 53224, 53224, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 24⟩, 12, 53224, 53224, [2427, 2504, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 24⟩, 12, 53224, 53224, [2421, 2476, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 24⟩, 12, 53224, 53224, [2590, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 11⟩, 6, 53224, 53224, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 11⟩, 6, 53224, 53224, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 11⟩, 6, 53224, 53224, [2473, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 1⟩, 1, 53224, 53224, [2419, 2467, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 1⟩, 1, 53224, 53224, [2426, 2499, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 1⟩, 1, 53224, 53224, [2496, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 3⟩, 2, 53224, 53224, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 3⟩, 2, 53224, 53224, [2412, 2434, 2515, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 3⟩, 2, 53224, 53224, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 3⟩, 2, 53224, 53224, [2447, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 2, 1⟩, 1, 53224, 53224, [2422, 2481, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 2, 1⟩, 1, 53224, 53224, [2428, 2509, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 2, 1⟩, 1, 53224, 53224, [2425, 2495, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 2, 1⟩, 1, 53224, 53224, [2468, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 53224, 53224, [2470, 2599]⟩]
theorem ok200 : Entries4 u 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard4 u c200 9 3 ps200 e := by decide +kernel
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
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 278 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 13240⟩, ⟨121, 82644629, 15185⟩, ⟨151, 66225166, 17695⟩, ⟨183, 54644809, 20205⟩, ⟨200, 50000000, 22715⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 15934 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 401485⟩, ⟨121, 82644629, 446665⟩, ⟨151, 66225166, 494355⟩, ⟨183, 54644809, 558930⟩, ⟨200, 50000000, 632975⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 70168 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1492160⟩, ⟨121, 82644629, 1674880⟩, ⟨151, 66225166, 1944330⟩, ⟨183, 54644809, 2322270⟩, ⟨200, 50000000, 2568880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 1555953 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14704000⟩, ⟨121, 82644629, 17277200⟩, ⟨151, 66225166, 21688400⟩, ⟨183, 54644809, 28672800⟩, ⟨200, 50000000, 33451600⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨278, 15934, 70168, 1555953⟩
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
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 8574 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 401485⟩, ⟨121, 82644629, 446665⟩, ⟨151, 66225166, 494355⟩, ⟨183, 54644809, 558930⟩, ⟨200, 50000000, 632975⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 36549 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1492160⟩, ⟨121, 82644629, 1674880⟩, ⟨151, 66225166, 1944330⟩, ⟨183, 54644809, 2322270⟩, ⟨200, 50000000, 2568880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 406885 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14704000⟩, ⟨121, 82644629, 17277200⟩, ⟨151, 66225166, 21688400⟩, ⟨183, 54644809, 28672800⟩, ⟨200, 50000000, 33451600⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨304, 8574, 36549, 406885⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 275 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 13240⟩, ⟨121, 82644629, 15185⟩, ⟨151, 66225166, 17695⟩, ⟨183, 54644809, 20205⟩, ⟨200, 50000000, 22715⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 14958 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 401485⟩, ⟨121, 82644629, 446665⟩, ⟨151, 66225166, 494355⟩, ⟨183, 54644809, 558930⟩, ⟨200, 50000000, 632975⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 65733 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1492160⟩, ⟨121, 82644629, 1674880⟩, ⟨151, 66225166, 1944330⟩, ⟨183, 54644809, 2322270⟩, ⟨200, 50000000, 2568880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 1419464 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 14704000⟩, ⟨121, 82644629, 17277200⟩, ⟨151, 66225166, 21688400⟩, ⟨183, 54644809, 28672800⟩, ⟨200, 50000000, 33451600⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨275, 14958, 65733, 1419464⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg40
namespace Reg41
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 218 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 12819 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136759⟩, ⟨121, 82644629, 156839⟩, ⟨151, 66225166, 190724⟩, ⟨183, 54644809, 235904⟩, ⟨200, 50000000, 266024⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 55504 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 185764⟩, ⟨121, 82644629, 308718⟩, ⟨151, 66225166, 508946⟩, ⟨183, 54644809, 757520⟩, ⟨200, 50000000, 926154⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 980489 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1352494⟩, ⟨121, 82644629, 3319758⟩, ⟨151, 66225166, 6639516⟩, ⟨183, 54644809, 11065860⟩, ⟨200, 50000000, 14016756⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨218, 12819, 55504, 980489⟩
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
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 5299 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136759⟩, ⟨121, 82644629, 156839⟩, ⟨151, 66225166, 190724⟩, ⟨183, 54644809, 235904⟩, ⟨200, 50000000, 266024⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 21197 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 185764⟩, ⟨121, 82644629, 308718⟩, ⟨151, 66225166, 508946⟩, ⟨183, 54644809, 757520⟩, ⟨200, 50000000, 926154⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 211814 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1352494⟩, ⟨121, 82644629, 3319758⟩, ⟨151, 66225166, 6639516⟩, ⟨183, 54644809, 11065860⟩, ⟨200, 50000000, 14016756⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨244, 5299, 21197, 211814⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 216 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 11858 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 136759⟩, ⟨121, 82644629, 156839⟩, ⟨151, 66225166, 190724⟩, ⟨183, 54644809, 235904⟩, ⟨200, 50000000, 266024⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 51134 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 185764⟩, ⟨121, 82644629, 308718⟩, ⟨151, 66225166, 508946⟩, ⟨183, 54644809, 757520⟩, ⟨200, 50000000, 926154⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 889184 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1352494⟩, ⟨121, 82644629, 3319758⟩, ⟨151, 66225166, 6639516⟩, ⟨183, 54644809, 11065860⟩, ⟨200, 50000000, 14016756⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨216, 11858, 51134, 889184⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg41
namespace Reg42
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 218 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 12255 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 112673⟩, ⟨121, 82644629, 128988⟩, ⟨151, 66225166, 156598⟩, ⟨183, 54644809, 195503⟩, ⟨200, 50000000, 219348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 53509 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 152768⟩, ⟨121, 82644629, 259856⟩, ⟨151, 66225166, 434062⟩, ⟨183, 54644809, 648238⟩, ⟨200, 50000000, 796698⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 802679 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 912402⟩, ⟨121, 82644629, 2230316⟩, ⟨151, 66225166, 4460632⟩, ⟨183, 54644809, 7603350⟩, ⟨200, 50000000, 9529532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨218, 12255, 53509, 802679⟩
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
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4677 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 112673⟩, ⟨121, 82644629, 128988⟩, ⟨151, 66225166, 156598⟩, ⟨183, 54644809, 195503⟩, ⟨200, 50000000, 219348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 18958 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 152768⟩, ⟨121, 82644629, 259856⟩, ⟨151, 66225166, 434062⟩, ⟨183, 54644809, 648238⟩, ⟨200, 50000000, 796698⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 168891 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 912402⟩, ⟨121, 82644629, 2230316⟩, ⟨151, 66225166, 4460632⟩, ⟨183, 54644809, 7603350⟩, ⟨200, 50000000, 9529532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨244, 4677, 18958, 168891⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 216 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 11985⟩, ⟨200, 50000000, 13240⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 11299 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 112673⟩, ⟨121, 82644629, 128988⟩, ⟨151, 66225166, 156598⟩, ⟨183, 54644809, 195503⟩, ⟨200, 50000000, 219348⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 49161 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 152768⟩, ⟨121, 82644629, 259856⟩, ⟨151, 66225166, 434062⟩, ⟨183, 54644809, 648238⟩, ⟨200, 50000000, 796698⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 727396 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 912402⟩, ⟨121, 82644629, 2230316⟩, ⟨151, 66225166, 4460632⟩, ⟨183, 54644809, 7603350⟩, ⟨200, 50000000, 9529532⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨216, 11299, 49161, 727396⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg42
namespace Reg43
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 220 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 11573 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 82800⟩, ⟨121, 82644629, 95350⟩, ⟨151, 66225166, 115430⟩, ⟨183, 54644809, 146805⟩, ⟨200, 50000000, 168140⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 51093 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 109530⟩, ⟨121, 82644629, 190510⟩, ⟨151, 66225166, 341050⟩, ⟨183, 54644809, 532600⟩, ⟨200, 50000000, 659260⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 590876 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 451620⟩, ⟨121, 82644629, 1204320⟩, ⟨151, 66225166, 2408640⟩, ⟨183, 54644809, 4290390⟩, ⟨200, 50000000, 5569980⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨220, 11573, 51093, 590876⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 246 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 3926 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 82800⟩, ⟨121, 82644629, 95350⟩, ⟨151, 66225166, 115430⟩, ⟨183, 54644809, 146805⟩, ⟨200, 50000000, 168140⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 16246 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 109530⟩, ⟨121, 82644629, 190510⟩, ⟨151, 66225166, 341050⟩, ⟨183, 54644809, 532600⟩, ⟨200, 50000000, 659260⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 120309 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 451620⟩, ⟨121, 82644629, 1204320⟩, ⟨151, 66225166, 2408640⟩, ⟨183, 54644809, 4290390⟩, ⟨200, 50000000, 5569980⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨246, 3926, 16246, 120309⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 218 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5710⟩, ⟨121, 82644629, 6965⟩, ⟨151, 66225166, 9475⟩, ⟨183, 54644809, 13240⟩, ⟨200, 50000000, 14495⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 10623 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 82800⟩, ⟨121, 82644629, 95350⟩, ⟨151, 66225166, 115430⟩, ⟨183, 54644809, 146805⟩, ⟨200, 50000000, 168140⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 46773 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 109530⟩, ⟨121, 82644629, 190510⟩, ⟨151, 66225166, 341050⟩, ⟨183, 54644809, 532600⟩, ⟨200, 50000000, 659260⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 534981 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 451620⟩, ⟨121, 82644629, 1204320⟩, ⟨151, 66225166, 2408640⟩, ⟨183, 54644809, 4290390⟩, ⟨200, 50000000, 5569980⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨218, 10623, 46773, 534981⟩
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
