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
namespace AX0
abbrev u : Bank := ⟨helperBank 4,81298⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def ps86 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 72⟩, 72, 20006, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 8⟩, 8, 81298, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok86 : Entries u 81298 86 81 ps86 := by decide +kernel
theorem guard86 : ∀e∈es, Guard u 81298 171381 3 ps86 e := by decide +kernel
theorem go86 : u.Fit 86 := by decide +kernel
def ps92 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 80⟩, 80, 20959, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 16⟩, 16, 81298, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok92 : Entries u 81298 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 81298 181421 3 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 96⟩, 96, 22547, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 32⟩, 32, 81298, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok104 : Entries u 81298 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 81298 201501 3 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps122 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 107⟩, 107, 23818, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 43⟩, 43, 20642, 81298, [2411, 2447, 2578, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok122 : Entries u 81298 122 81 ps122 := by decide +kernel
theorem guard122 : ∀e∈es, Guard u 81298 215306 3 ps122 e := by decide +kernel
theorem go122 : u.Fit 122 := by decide +kernel
def ps140 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 114⟩, 114, 24453, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 50⟩, 50, 20959, 81298, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok140 : Entries u 81298 140 81 ps140 := by decide +kernel
theorem guard140 : ∀e∈es, Guard u 81298 224091 3 ps140 e := by decide +kernel
theorem go140 : u.Fit 140 := by decide +kernel
def ps158 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 123⟩, 123, 25405, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 59⟩, 59, 21594, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 81298, 81298, [2534, 2619]⟩]
theorem ok158 : Entries u 81298 158 81 ps158 := by decide +kernel
theorem guard158 : ∀e∈es, Guard u 81298 235386 3 ps158 e := by decide +kernel
theorem go158 : u.Fit 158 := by decide +kernel
def ps176 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 134⟩, 134, 26358, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 70⟩, 70, 22547, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 5⟩, 5, 81298, 81298, [2438, 2573, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok176 : Entries u 81298 176 81 ps176 := by decide +kernel
theorem guard176 : ∀e∈es, Guard u 81298 249191 4 ps176 e := by decide +kernel
theorem go176 : u.Fit 176 := by decide +kernel
def ps188 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 151⟩, 151, 27946, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 86⟩, 86, 24135, 81298, [2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 22⟩, 22, 81298, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok188 : Entries u 81298 188 81 ps188 := by decide +kernel
theorem guard188 : ∀e∈es, Guard u 81298 270249 4 ps188 e := by decide +kernel
theorem go188 : u.Fit 188 := by decide +kernel
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 187⟩, 187, 30805, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 122⟩, 122, 27628, 81298, [2566, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 58⟩, 58, 81298, 81298, [2403, 2411, 2439, 2541, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 81298, 81298, [2585, 2619]⟩]
theorem ok200 : Entries u 81298 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard u 81298 315429 4 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
def ps218 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 225⟩, 225, 33663, 81298, [2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 160⟩, 160, 30805, 81298, [2588, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 96⟩, 96, 31122, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 31⟩, 31, 81298, 81298, [2510, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 81298, 81298, [2619]⟩]
theorem ok218 : Entries u 81298 218 81 ps218 := by decide +kernel
theorem guard218 : ∀e∈es, Guard u 81298 363119 5 ps218 e := by decide +kernel
theorem go218 : u.Fit 218 := by decide +kernel
end AX0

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
namespace AX1
abbrev u : Bank := ⟨helperBank 4,81298⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def ps92 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 6⟩, 6, 54908, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok92 : Entries u 54908 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 54908 61183 2 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 12⟩, 12, 54908, 81298, [2403, 2410, 2436, 2529, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok104 : Entries u 54908 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 54908 68713 2 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps122 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 22⟩, 22, 54908, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok122 : Entries u 54908 122 81 ps122 := by decide +kernel
theorem guard122 : ∀e∈es, Guard u 54908 81263 2 ps122 e := by decide +kernel
theorem go122 : u.Fit 122 := by decide +kernel
def ps140 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 33⟩, 33, 54908, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok140 : Entries u 54908 140 81 ps140 := by decide +kernel
theorem guard140 : ∀e∈es, Guard u 54908 95068 2 ps140 e := by decide +kernel
theorem go140 : u.Fit 140 := by decide +kernel
def ps158 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 46⟩, 46, 54908, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 2⟩, 2, 54908, 81298, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok158 : Entries u 54908 158 81 ps158 := by decide +kernel
theorem guard158 : ∀e∈es, Guard u 54908 111383 3 ps158 e := by decide +kernel
theorem go158 : u.Fit 158 := by decide +kernel
def ps176 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 56⟩, 56, 27025, 81298, [2403, 2410, 2436, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 12⟩, 12, 54908, 81298, [2605, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok176 : Entries u 54908 176 81 ps176 := by decide +kernel
theorem guard176 : ∀e∈es, Guard u 54908 123933 3 ps176 e := by decide +kernel
theorem go176 : u.Fit 176 := by decide +kernel
def ps194 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 67⟩, 67, 27454, 81298, [2409, 2438, 2543, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 23⟩, 23, 54908, 81298, [2550, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok194 : Entries u 54908 194 81 ps194 := by decide +kernel
theorem guard194 : ∀e∈es, Guard u 54908 137738 3 ps194 e := by decide +kernel
theorem go194 : u.Fit 194 := by decide +kernel
def ps212 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 79⟩, 79, 28740, 81298, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 35⟩, 35, 54908, 81298, [2497, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok212 : Entries u 54908 212 81 ps212 := by decide +kernel
theorem guard212 : ∀e∈es, Guard u 54908 152798 3 ps212 e := by decide +kernel
theorem go212 : u.Fit 212 := by decide +kernel
def ps236 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 103⟩, 103, 31315, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 59⟩, 59, 54908, 81298, [2438, 2574, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 15⟩, 15, 54908, 81298, [2554, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54908, 81298, [2619]⟩]
theorem ok236 : Entries u 54908 236 81 ps236 := by decide +kernel
theorem guard236 : ∀e∈es, Guard u 54908 182918 4 ps236 e := by decide +kernel
theorem go236 : u.Fit 236 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 129⟩, 129, 34104, 81298, [2406, 2424, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 85⟩, 85, 54908, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 41⟩, 41, 54908, 81298, [2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54908, 81298, [2579, 2619]⟩]
theorem ok254 : Entries u 54908 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 54908 215548 4 ps254 e := by decide +kernel
theorem go254 : u.Fit 254 := by decide +kernel
end AX1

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
namespace AX2
abbrev u : Bank := ⟨helperBank 4,81298⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def ps92 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 5⟩, 5, 44435, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 5⟩, 5, 44435, 81298, [2420, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok92 : Entries u 44435 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 44435 49455 2 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 10⟩, 10, 44435, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 10⟩, 10, 44435, 81298, [2420, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok104 : Entries u 44435 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 44435 55730 2 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps122 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 18⟩, 18, 44435, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 18⟩, 18, 44435, 81298, [2418, 2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok122 : Entries u 44435 122 81 ps122 := by decide +kernel
theorem guard122 : ∀e∈es, Guard u 44435 65770 2 ps122 e := by decide +kernel
theorem go122 : u.Fit 122 := by decide +kernel
def ps140 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 28⟩, 28, 44435, 81298, [2407, 2428, 2504, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 28⟩, 28, 44435, 81298, [2422, 2498, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok140 : Entries u 44435 140 81 ps140 := by decide +kernel
theorem guard140 : ∀e∈es, Guard u 44435 78320 2 ps140 e := by decide +kernel
theorem go140 : u.Fit 140 := by decide +kernel
def ps158 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 38⟩, 38, 44435, 81298, [2404, 2414, 2451, 2584, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 38⟩, 38, 44435, 81298, [2418, 2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 2⟩, 2, 44435, 81298, [2597, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok158 : Entries u 44435 158 81 ps158 := by decide +kernel
theorem guard158 : ∀e∈es, Guard u 44435 90870 3 ps158 e := by decide +kernel
theorem go158 : u.Fit 158 := by decide +kernel
def ps176 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 50⟩, 50, 44435, 81298, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 50⟩, 50, 44435, 81298, [2418, 2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 14⟩, 14, 44435, 81298, [2554, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok176 : Entries u 44435 176 81 ps176 := by decide +kernel
theorem guard176 : ∀e∈es, Guard u 44435 105930 3 ps176 e := by decide +kernel
theorem go176 : u.Fit 176 := by decide +kernel
def ps194 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 62⟩, 62, 30202, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 62⟩, 62, 31590, 81298, [2413, 2457, 2616, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 26⟩, 26, 44435, 81298, [2509, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok194 : Entries u 44435 194 81 ps194 := by decide +kernel
theorem guard194 : ∀e∈es, Guard u 44435 120990 3 ps194 e := by decide +kernel
theorem go194 : u.Fit 194 := by decide +kernel
def ps218 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 79⟩, 79, 30722, 81298, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 79⟩, 79, 31416, 81298, [2410, 2442, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 43⟩, 43, 44435, 81298, [2448, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 8⟩, 8, 44435, 81298, [2574, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 44435, 81298, [2619]⟩]
theorem ok218 : Entries u 44435 218 81 ps218 := by decide +kernel
theorem guard218 : ∀e∈es, Guard u 44435 142325 4 ps218 e := by decide +kernel
theorem go218 : u.Fit 218 := by decide +kernel
def ps236 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 97⟩, 97, 32458, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 97⟩, 97, 32979, 81298, [2410, 2443, 2563, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 61⟩, 61, 44435, 81298, [2411, 2447, 2578, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 26⟩, 26, 44435, 81298, [2512, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 44435, 81298, [2610, 2619]⟩]
theorem ok236 : Entries u 44435 236 81 ps236 := by decide +kernel
theorem guard236 : ∀e∈es, Guard u 44435 164915 4 ps236 e := by decide +kernel
theorem go236 : u.Fit 236 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 121⟩, 121, 35062, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 121⟩, 121, 35582, 81298, [2410, 2442, 2558, 2619]⟩, ⟨⟨2, 1, 11⟩, ⟨2, 2, 85⟩, 85, 44435, 81298, [2402, 2406, 2420, 2471, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 2, 85⟩, 85, 44435, 81298, [2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 50⟩, 50, 44435, 81298, [2457, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 14⟩, 14, 44435, 81298, [2529, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 44435, 81298, [2603, 2619]⟩]
theorem ok254 : Entries u 44435 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 44435 195035 5 ps254 e := by decide +kernel
theorem go254 : u.Fit 254 := by decide +kernel
end AX2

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
namespace AX3
abbrev u : Bank := ⟨helperBank 4,81298⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def ps92 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 4⟩, 4, 35683, 81298, [2403, 2410, 2435, 2526, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 4⟩, 4, 35683, 81298, [2414, 2461, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 4⟩, 4, 35683, 81298, [2493, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok92 : Entries u 35683 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 35683 39448 2 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 8⟩, 8, 35683, 81298, [2403, 2410, 2435, 2525, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 8⟩, 8, 35683, 81298, [2414, 2461, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 8⟩, 8, 35683, 81298, [2492, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok104 : Entries u 35683 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 35683 44468 2 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps122 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 15⟩, 15, 35683, 81298, [2404, 2415, 2454, 2595, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 15⟩, 15, 35683, 81298, [2414, 2462, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 15⟩, 15, 35683, 81298, [2491, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok122 : Entries u 35683 122 81 ps122 := by decide +kernel
theorem guard122 : ∀e∈es, Guard u 35683 53253 2 ps122 e := by decide +kernel
theorem go122 : u.Fit 122 := by decide +kernel
def ps140 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 23⟩, 23, 35683, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 23⟩, 23, 35683, 81298, [2415, 2466, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 23⟩, 23, 35683, 81298, [2488, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 35683, 81298, [2586, 2619]⟩]
theorem ok140 : Entries u 35683 140 81 ps140 := by decide +kernel
theorem guard140 : ∀e∈es, Guard u 35683 63293 2 ps140 e := by decide +kernel
theorem go140 : u.Fit 140 := by decide +kernel
def ps158 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 32⟩, 32, 35683, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 32⟩, 32, 35683, 81298, [2415, 2466, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 32⟩, 32, 35683, 81298, [2484, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 3⟩, 3, 35683, 81298, [2522, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok158 : Entries u 35683 158 81 ps158 := by decide +kernel
theorem guard158 : ∀e∈es, Guard u 35683 74588 3 ps158 e := by decide +kernel
theorem go158 : u.Fit 158 := by decide +kernel
def ps176 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 42⟩, 42, 35683, 81298, [2404, 2415, 2455, 2599, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 42⟩, 42, 35683, 81298, [2413, 2456, 2612, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 42⟩, 42, 35683, 81298, [2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 13⟩, 13, 35683, 81298, [2483, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok176 : Entries u 35683 176 81 ps176 := by decide +kernel
theorem guard176 : ∀e∈es, Guard u 35683 87138 3 ps176 e := by decide +kernel
theorem go176 : u.Fit 176 := by decide +kernel
def ps194 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 54⟩, 54, 35683, 81298, [2406, 2424, 2490, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 54⟩, 54, 35683, 81298, [2414, 2461, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 54⟩, 54, 35683, 81298, [2473, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 25⟩, 25, 35683, 81298, [2447, 2617, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 35683, 81298, [2598, 2619]⟩]
theorem ok194 : Entries u 35683 194 81 ps194 := by decide +kernel
theorem guard194 : ∀e∈es, Guard u 35683 102198 3 ps194 e := by decide +kernel
theorem go194 : u.Fit 194 := by decide +kernel
def ps212 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 67⟩, 67, 35683, 81298, [2405, 2420, 2474, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 67⟩, 67, 35683, 81298, [2412, 2452, 2597, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 67⟩, 67, 35683, 81298, [2464, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 38⟩, 38, 35683, 81298, [2411, 2448, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 10⟩, 10, 35683, 81298, [2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok212 : Entries u 35683 212 81 ps212 := by decide +kernel
theorem guard212 : ∀e∈es, Guard u 35683 118513 4 ps212 e := by decide +kernel
theorem go212 : u.Fit 212 := by decide +kernel
def ps236 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 88⟩, 88, 35126, 81298, [2402, 2406, 2421, 2475, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 88⟩, 88, 35683, 81298, [2408, 2433, 2524, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 88⟩, 88, 35683, 81298, [2450, 2619]⟩, ⟨⟨2, 1, 19⟩, ⟨2, 2, 59⟩, 59, 35683, 81298, [2403, 2411, 2439, 2541, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 59⟩, 59, 35683, 81298, [2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 31⟩, 31, 35683, 81298, [2453, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 2⟩, 2, 35683, 81298, [2532, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 35683, 81298, [2619]⟩]
theorem ok236 : Entries u 35683 236 81 ps236 := by decide +kernel
theorem guard236 : ∀e∈es, Guard u 35683 144868 5 ps236 e := by decide +kernel
theorem go236 : u.Fit 236 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 111⟩, 111, 35683, 81298, [2404, 2415, 2455, 2600, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 111⟩, 111, 35683, 81298, [2409, 2438, 2543, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 111⟩, 111, 35683, 81298, [2443, 2597, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 82⟩, 82, 35683, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 82⟩, 82, 35683, 81298, [2410, 2442, 2558, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 82⟩, 82, 35683, 81298, [2445, 2607, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 54⟩, 54, 35683, 81298, [2405, 2419, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 25⟩, 25, 35683, 81298, [2466, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 35683, 81298, [2523, 2619]⟩]
theorem ok254 : Entries u 35683 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 35683 173733 5 ps254 e := by decide +kernel
theorem go254 : u.Fit 254 := by decide +kernel
end AX3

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
namespace AX0
theorem result : AxLedger u 81298 81 es 243 {bankwideFree25.shape with U:=16892} 3585 := by
  refine ⟨⟨10000000000, 123456791, [⟨86, 116279070, 171381⟩, ⟨92, 108695653, 181421⟩, ⟨104, 96153847, 201501⟩, ⟨122, 81967214, 215306⟩, ⟨140, 71428572, 224091⟩, ⟨158, 63291140, 235386⟩, ⟨176, 56818182, 249191⟩, ⟨188, 53191490, 270249⟩, ⟨200, 50000000, 315429⟩, ⟨218, 45871560, 363119⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps86, _, ok86,guard86,go86, by decide⟩
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps122, _, ok122,guard122,go122, by decide⟩
  · exact ⟨by decide +kernel, ps140, _, ok140,guard140,go140, by decide⟩
  · exact ⟨by decide +kernel, ps158, _, ok158,guard158,go158, by decide⟩
  · exact ⟨by decide +kernel, ps176, _, ok176,guard176,go176, by decide⟩
  · exact ⟨by decide +kernel, ps188, _, ok188,guard188,go188, by decide⟩
  · exact ⟨by decide +kernel, ps200, _, ok200,guard200,go200, by decide⟩
  · exact ⟨by decide +kernel, ps218, _, ok218,guard218,go218, by decide⟩
end AX0
namespace AX1
theorem result : AxLedger u 54908 81 es 243 {bankwideFree25.shape with U:=16892} 2027 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 61183⟩, ⟨104, 96153847, 68713⟩, ⟨122, 81967214, 81263⟩, ⟨140, 71428572, 95068⟩, ⟨158, 63291140, 111383⟩, ⟨176, 56818182, 123933⟩, ⟨194, 51546392, 137738⟩, ⟨212, 47169812, 152798⟩, ⟨236, 42372882, 182918⟩, ⟨254, 39370079, 215548⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps122, _, ok122,guard122,go122, by decide⟩
  · exact ⟨by decide +kernel, ps140, _, ok140,guard140,go140, by decide⟩
  · exact ⟨by decide +kernel, ps158, _, ok158,guard158,go158, by decide⟩
  · exact ⟨by decide +kernel, ps176, _, ok176,guard176,go176, by decide⟩
  · exact ⟨by decide +kernel, ps194, _, ok194,guard194,go194, by decide⟩
  · exact ⟨by decide +kernel, ps212, _, ok212,guard212,go212, by decide⟩
  · exact ⟨by decide +kernel, ps236, _, ok236,guard236,go236, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX1
namespace AX2
theorem result : AxLedger u 44435 81 es 243 {bankwideFree25.shape with U:=16892} 1736 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 49455⟩, ⟨104, 96153847, 55730⟩, ⟨122, 81967214, 65770⟩, ⟨140, 71428572, 78320⟩, ⟨158, 63291140, 90870⟩, ⟨176, 56818182, 105930⟩, ⟨194, 51546392, 120990⟩, ⟨218, 45871560, 142325⟩, ⟨236, 42372882, 164915⟩, ⟨254, 39370079, 195035⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps122, _, ok122,guard122,go122, by decide⟩
  · exact ⟨by decide +kernel, ps140, _, ok140,guard140,go140, by decide⟩
  · exact ⟨by decide +kernel, ps158, _, ok158,guard158,go158, by decide⟩
  · exact ⟨by decide +kernel, ps176, _, ok176,guard176,go176, by decide⟩
  · exact ⟨by decide +kernel, ps194, _, ok194,guard194,go194, by decide⟩
  · exact ⟨by decide +kernel, ps218, _, ok218,guard218,go218, by decide⟩
  · exact ⟨by decide +kernel, ps236, _, ok236,guard236,go236, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX2
namespace AX3
theorem result : AxLedger u 35683 81 es 243 {bankwideFree25.shape with U:=16892} 1483 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 39448⟩, ⟨104, 96153847, 44468⟩, ⟨122, 81967214, 53253⟩, ⟨140, 71428572, 63293⟩, ⟨158, 63291140, 74588⟩, ⟨176, 56818182, 87138⟩, ⟨194, 51546392, 102198⟩, ⟨212, 47169812, 118513⟩, ⟨236, 42372882, 144868⟩, ⟨254, 39370079, 173733⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps122, _, ok122,guard122,go122, by decide⟩
  · exact ⟨by decide +kernel, ps140, _, ok140,guard140,go140, by decide⟩
  · exact ⟨by decide +kernel, ps158, _, ok158,guard158,go158, by decide⟩
  · exact ⟨by decide +kernel, ps176, _, ok176,guard176,go176, by decide⟩
  · exact ⟨by decide +kernel, ps194, _, ok194,guard194,go194, by decide⟩
  · exact ⟨by decide +kernel, ps212, _, ok212,guard212,go212, by decide⟩
  · exact ⟨by decide +kernel, ps236, _, ok236,guard236,go236, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX3

end Layer89
end
end
