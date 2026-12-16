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
namespace Reg30
abbrev u : Bank := ⟨bankAt 3 51016,51016⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 36074, 36074, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 837⟩, 36074, 36074, [2599]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨4579, 112882, 424596, 3928232⟩
def ps27 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 78⟩, 39, 6046, 45914, [2411, 2430, 2503, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 61⟩, 31, 6802, 45914, [2409, 2420, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 34⟩, 17, 36074, 36074, [2410, 2425, 2483, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 36074, 36074, [2444, 2592, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 26⟩, 13, 36074, 36074, [2410, 2426, 2487, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 36074, 36074, [2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 36074, 36074, [2599]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 8 3 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨5252, 129374, 489437, 4744488⟩
def ps36 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 94⟩, 47, 6802, 45914, [2414, 2444, 2560, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 79⟩, 40, 8017, 36074, [2419, 2469, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 68⟩, 34, 45914, 45914, [2409, 2420, 2463, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 33⟩, 17, 36074, 36074, [2409, 2421, 2467, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 36074, 36074, [2445, 2597, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 64⟩, 32, 36074, 36074, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 36074, 36074, [2459, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 36074, 36074, [2599]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 9 3 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨6120, 145432, 576003, 6172936⟩
def ps47 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 122⟩, 61, 6802, 45914, [2438, 2563, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 98⟩, 49, 10203, 45914, [2409, 2420, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 86⟩, 43, 45914, 45914, [2410, 2425, 2483, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 51⟩, 26, 36074, 36074, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 9⟩, 5, 36074, 36074, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 36074, 36074, [2498, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 101⟩, 51, 10203, 45914, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 36074, 36074, [2423, 2489, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 36074, 36074, [2565, 2599]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 11 3 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨7422, 174314, 723460, 8366624⟩
def ps61 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 165⟩, 83, 7558, 45914, [2409, 2421, 2467, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 139⟩, 70, 10203, 45914, [2413, 2440, 2544, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 131⟩, 66, 10203, 45914, [2407, 2411, 2427, 2488, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 109⟩, 55, 36074, 36074, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 74⟩, 37, 36074, 36074, [2408, 2416, 2446, 2561, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 33⟩, 17, 36074, 36074, [2408, 2415, 2442, 2546, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 1⟩, 1, 36074, 36074, [2430, 2523, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 148⟩, 74, 8817, 45914, [2409, 2420, 2463, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 69⟩, 35, 36074, 36074, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 2, 1⟩, 1, 36074, 36074, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 50⟩, 25, 36074, 36074, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 3, 1⟩, 1, 36074, 36074, [2419, 2469, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 36074, 36074, [2599]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 13 4 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg30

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
namespace Reg31
abbrev u : Bank := ⟨bankAt 3 40488,40488⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 28629, 28629, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 664⟩, 28629, 28629, [2599]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 44828, 60238, 404880⟩
def ps27 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 11⟩, 6, 28629, 28629, [2407, 2411, 2427, 2488, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 28629, 28629, [2433, 2538, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 28629, 28629, [2599]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 2 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 53074, 108626, 1174152⟩
def ps36 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 30⟩, 15, 28629, 28629, [2410, 2425, 2483, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 15⟩, 8, 28629, 28629, [2410, 2426, 2487, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 28629, 28629, [2422, 2484, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 28629, 28629, [2599]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 3 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3277, 65226, 179727, 2307816⟩
def ps47 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 58⟩, 29, 28629, 28629, [2410, 2425, 2483, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 44⟩, 22, 28629, 28629, [2410, 2425, 2483, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 28⟩, 14, 28629, 28629, [2409, 2420, 2463, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 10⟩, 5, 28629, 28629, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 28629, 28629, [2443, 2587, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 28629, 28629, [2599]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 5 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4579, 85624, 292303, 4210752⟩
def ps61 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 105⟩, 53, 28629, 28629, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 79⟩, 40, 28629, 28629, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 64⟩, 32, 28629, 28629, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 46⟩, 23, 28629, 28629, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 26⟩, 13, 28629, 28629, [2408, 2415, 2442, 2546, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 2⟩, 1, 28629, 28629, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 28629, 28629, [2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 28629, 28629, [2505, 2599]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 8 2 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg31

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
namespace Reg32
abbrev u : Bank := ⟨bankAt 3 33380,33380⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 23603, 23603, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 548⟩, 23603, 23603, [2599]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 36852, 49180, 267040⟩
def ps27 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 9⟩, 5, 23603, 23603, [2408, 2415, 2442, 2546, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 9⟩, 5, 23603, 23603, [2433, 2537, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 9⟩, 5, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 11⟩, ⟨2, 1, 1⟩, 1, 23603, 23603, [2408, 2416, 2446, 2561, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 1, 1⟩, 1, 23603, 23603, [2511, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23603, 23603, [2599]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 2 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 43362, 88485, 767740⟩
def ps36 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 24⟩, 12, 23603, 23603, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 24⟩, 12, 23603, 23603, [2430, 2523, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 24⟩, 12, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 12⟩, 6, 23603, 23603, [2407, 2411, 2427, 2488, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 12⟩, 6, 23603, 23603, [2436, 2553, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 12⟩, 6, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 1⟩, 1, 23603, 23603, [2417, 2460, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 1⟩, 1, 23603, 23603, [2421, 2479, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23603, 23603, [2599]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 3 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3277, 53344, 151295, 1535480⟩
def ps47 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 47⟩, 24, 23603, 23603, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 47⟩, 24, 23603, 23603, [2425, 2499, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 47⟩, 24, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 36⟩, 18, 23603, 23603, [2407, 2411, 2427, 2488, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 36⟩, 18, 23603, 23603, [2431, 2528, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 36⟩, 18, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 24⟩, 12, 23603, 23603, [2408, 2416, 2446, 2562, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 24⟩, 12, 23603, 23603, [2438, 2562, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 24⟩, 12, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 10⟩, 5, 23603, 23603, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 10⟩, 5, 23603, 23603, [2414, 2445, 2564, 2599]⟩, ⟨⟨2, 1, 11⟩, ⟨5, 1, 1⟩, 1, 23603, 23603, [2410, 2426, 2487, 2599]⟩, ⟨⟨4, 1, 1⟩, ⟨5, 1, 1⟩, 1, 23603, 23603, [2538, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23603, 23603, [2592, 2599]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 5 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4579, 70704, 251630, 2870680⟩
def ps61 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 87⟩, 44, 23603, 23603, [2408, 2416, 2446, 2561, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 87⟩, 44, 23603, 23603, [2418, 2464, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 87⟩, 44, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 67⟩, 34, 23603, 23603, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 67⟩, 34, 23603, 23603, [2426, 2504, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 67⟩, 34, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 56⟩, 28, 23603, 23603, [2409, 2420, 2462, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 56⟩, 28, 23603, 23603, [2434, 2542, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 56⟩, 28, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 43⟩, 22, 23603, 23603, [2409, 2421, 2467, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 43⟩, 22, 23603, 23603, [2413, 2440, 2544, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 27⟩, 14, 23603, 23603, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 27⟩, 14, 23603, 23603, [2420, 2474, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 9⟩, 5, 23603, 23603, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 9⟩, 5, 23603, 23603, [2430, 2523, 2599]⟩, ⟨⟨2, 1, 8⟩, ⟨8, 1, 1⟩, 1, 23603, 23603, [2408, 2415, 2442, 2546, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨8, 1, 1⟩, 1, 23603, 23603, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 23603, 23603, [2418, 2464, 2599]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 8 2 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg32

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
namespace Reg33
abbrev u : Bank := ⟨bankAt 3 24806,24806⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 17540, 17540, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 407⟩, 17540, 17540, [2599]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 27410, 36656, 148836⟩
def ps27 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 7⟩, 4, 17540, 17540, [2411, 2430, 2503, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 7⟩, 4, 17540, 17540, [2413, 2439, 2539, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 7⟩, 4, 17540, 17540, [2434, 2543, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 7⟩, 4, 17540, 17540, [2437, 2558, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 7⟩, 4, 17540, 17540, [2542, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 17540, 17540, [2425, 2499, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 17540, 17540, [2433, 2537, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 17540, 17540, [2428, 2514, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 17540, 17540, [2504, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2599]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 2 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 32184, 67387, 421702⟩
def ps36 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 18⟩, 9, 17540, 17540, [2413, 2440, 2544, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 18⟩, 9, 17540, 17540, [2411, 2430, 2503, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 18⟩, 9, 17540, 17540, [2430, 2523, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 18⟩, 9, 17540, 17540, [2430, 2523, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 18⟩, 9, 17540, 17540, [2529, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 10⟩, 5, 17540, 17540, [2411, 2430, 2503, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 10⟩, 5, 17540, 17540, [2415, 2450, 2585, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 10⟩, 5, 17540, 17540, [2408, 2416, 2446, 2562, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 10⟩, 5, 17540, 17540, [2478, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 17540, 17540, [2409, 2420, 2462, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 17540, 17540, [2420, 2474, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 1⟩, 1, 17540, 17540, [2421, 2479, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 1⟩, 1, 17540, 17540, [2508, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2546, 2599]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 3 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3277, 39996, 118974, 868210⟩
def ps47 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 36⟩, 18, 17540, 17540, [2416, 2455, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 36⟩, 18, 17540, 17540, [2410, 2425, 2483, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 36⟩, 18, 17540, 17540, [2424, 2494, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 36⟩, 18, 17540, 17540, [2419, 2469, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 36⟩, 18, 17540, 17540, [2508, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 20⟩, 10, 17540, 17540, [2409, 2420, 2463, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 20⟩, 10, 17540, 17540, [2414, 2445, 2564, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 20⟩, 10, 17540, 17540, [2409, 2421, 2467, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 20⟩, 10, 17540, 17540, [2482, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 11⟩, 6, 17540, 17540, [2408, 2415, 2442, 2546, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 11⟩, 6, 17540, 17540, [2419, 2469, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 11⟩, 6, 17540, 17540, [2422, 2484, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 11⟩, 6, 17540, 17540, [2511, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 17540, 17540, [2407, 2411, 2427, 2488, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 1⟩, 1, 17540, 17540, [2427, 2508, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 1⟩, 1, 17540, 17540, [2412, 2435, 2523, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 17540, 17540, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2415, 2450, 2584, 2599]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 5 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨5013, 54318, 211167, 1686808⟩
def ps61 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 69⟩, 35, 17540, 17540, [2420, 2474, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 69⟩, 35, 17540, 17540, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 69⟩, 35, 17540, 17540, [2414, 2445, 2564, 2599]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 69⟩, 35, 17540, 17540, [2432, 2533, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 69⟩, 35, 17540, 17540, [2412, 2435, 2523, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 47⟩, 24, 17540, 17540, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 47⟩, 24, 17540, 17540, [2408, 2416, 2446, 2561, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨4, 1, 47⟩, 24, 17540, 17540, [2428, 2513, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨4, 1, 47⟩, 24, 17540, 17540, [2435, 2547, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 47⟩, 24, 17540, 17540, [2530, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 39⟩, 20, 17540, 17540, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 39⟩, 20, 17540, 17540, [2413, 2440, 2544, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 39⟩, 20, 17540, 17540, [2412, 2435, 2524, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 39⟩, 20, 17540, 17540, [2484, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 30⟩, 15, 17540, 17540, [2407, 2411, 2426, 2483, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 30⟩, 15, 17540, 17540, [2419, 2469, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 30⟩, 15, 17540, 17540, [2426, 2503, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 30⟩, 15, 17540, 17540, [2506, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 20⟩, 10, 17540, 17540, [2408, 2416, 2447, 2566, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 20⟩, 10, 17540, 17540, [2427, 2509, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 20⟩, 10, 17540, 17540, [2418, 2465, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 20⟩, 10, 17540, 17540, [2596, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 7⟩, 4, 17540, 17540, [2407, 2410, 2422, 2468, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨8, 1, 7⟩, 4, 17540, 17540, [2433, 2538, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨8, 1, 7⟩, 4, 17540, 17540, [2432, 2532, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 7⟩, 4, 17540, 17540, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 1⟩, 1, 17540, 17540, [2429, 2518, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨9, 1, 1⟩, 1, 17540, 17540, [2410, 2426, 2487, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨9, 1, 1⟩, 1, 17540, 17540, [2573, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2412, 2435, 2523, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2414, 2445, 2564, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2407, 2411, 2426, 2484, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 1⟩, 1, 17540, 17540, [2445, 2597, 2599]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 9 2 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg33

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
namespace Reg30
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 430 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4579⟩, ⟨36, 277777778, 5252⟩, ⟨47, 212765958, 6120⟩, ⟨61, 163934427, 7422⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 9502 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 112882⟩, ⟨36, 277777778, 129374⟩, ⟨47, 212765958, 145432⟩, ⟨61, 163934427, 174314⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 40102 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 424596⟩, ⟨36, 277777778, 489437⟩, ⟨47, 212765958, 576003⟩, ⟨61, 163934427, 723460⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 346376 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3928232⟩, ⟨36, 277777778, 4744488⟩, ⟨47, 212765958, 6172936⟩, ⟨61, 163934427, 8366624⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨430, 9502, 40102, 346376⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 363 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4579⟩, ⟨36, 277777778, 5252⟩, ⟨47, 212765958, 6120⟩, ⟨61, 163934427, 7422⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 15172 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 112882⟩, ⟨36, 277777778, 129374⟩, ⟨47, 212765958, 145432⟩, ⟨61, 163934427, 174314⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 66254 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 424596⟩, ⟨36, 277777778, 489437⟩, ⟨47, 212765958, 576003⟩, ⟨61, 163934427, 723460⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 1132245 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3928232⟩, ⟨36, 277777778, 4744488⟩, ⟨47, 212765958, 6172936⟩, ⟨61, 163934427, 8366624⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨363, 15172, 66254, 1132245⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg30
namespace Reg31
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 344 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 6340 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 44828⟩, ⟨36, 277777778, 53074⟩, ⟨47, 212765958, 65226⟩, ⟨61, 163934427, 85624⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 24564 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 60238⟩, ⟨36, 277777778, 108626⟩, ⟨47, 212765958, 179727⟩, ⟨61, 163934427, 292303⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 193488 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 404880⟩, ⟨36, 277777778, 1174152⟩, ⟨47, 212765958, 2307816⟩, ⟨61, 163934427, 4210752⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨344, 6340, 24564, 193488⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 277 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 12220 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 44828⟩, ⟨36, 277777778, 53074⟩, ⟨47, 212765958, 65226⟩, ⟨61, 163934427, 85624⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 51598 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 60238⟩, ⟨36, 277777778, 108626⟩, ⟨47, 212765958, 179727⟩, ⟨61, 163934427, 292303⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 817180 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 404880⟩, ⟨36, 277777778, 1174152⟩, ⟨47, 212765958, 2307816⟩, ⟨61, 163934427, 4210752⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨277, 12220, 51598, 817180⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg31
namespace Reg32
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 344 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5489 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 36852⟩, ⟨36, 277777778, 43362⟩, ⟨47, 212765958, 53344⟩, ⟨61, 163934427, 70704⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 21532 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 49180⟩, ⟨36, 277777778, 88485⟩, ⟨47, 212765958, 151295⟩, ⟨61, 163934427, 251630⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 151637 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 267040⟩, ⟨36, 277777778, 767740⟩, ⟨47, 212765958, 1535480⟩, ⟨61, 163934427, 2870680⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨344, 5489, 21532, 151637⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 277 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 11510 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 36852⟩, ⟨36, 277777778, 43362⟩, ⟨47, 212765958, 53344⟩, ⟨61, 163934427, 70704⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 49161 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 49180⟩, ⟨36, 277777778, 88485⟩, ⟨47, 212765958, 151295⟩, ⟨61, 163934427, 251630⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 665835 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 267040⟩, ⟨36, 277777778, 767740⟩, ⟨47, 212765958, 1535480⟩, ⟨61, 163934427, 2870680⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨277, 11510, 49161, 665835⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg32
namespace Reg33
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 346 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 4483 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 27410⟩, ⟨36, 277777778, 32184⟩, ⟨47, 212765958, 39996⟩, ⟨61, 163934427, 54318⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 17966 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 36656⟩, ⟨36, 277777778, 67387⟩, ⟨47, 212765958, 118974⟩, ⟨61, 163934427, 211167⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 106830 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 148836⟩, ⟨36, 277777778, 421702⟩, ⟨47, 212765958, 868210⟩, ⟨61, 163934427, 1686808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨346, 4483, 17966, 106830⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 279 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 10675 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 27410⟩, ⟨36, 277777778, 32184⟩, ⟨47, 212765958, 39996⟩, ⟨61, 163934427, 54318⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 46313 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 36656⟩, ⟨36, 277777778, 67387⟩, ⟨47, 212765958, 118974⟩, ⟨61, 163934427, 211167⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 488951 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 148836⟩, ⟨36, 277777778, 421702⟩, ⟨47, 212765958, 868210⟩, ⟨61, 163934427, 1686808⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨279, 10675, 46313, 488951⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg33

end Layer89
end
end
