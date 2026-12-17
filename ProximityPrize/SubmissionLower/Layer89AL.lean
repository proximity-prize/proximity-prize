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
abbrev u : Bank := ⟨helperBank 4,95824⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def ps92 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 78⟩, 78, 23956, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 13⟩, 13, 95824, 95824, [2427, 2475, 2653, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok92 : Entries u 95824 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 95824 209168 3 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 92⟩, 92, 25827, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 27⟩, 27, 95824, 95824, [2428, 2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok104 : Entries u 95824 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 95824 229608 3 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps128 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 108⟩, 108, 27700, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 43⟩, 43, 24330, 95824, [2440, 2537, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok128 : Entries u 95824 128 81 ps128 := by decide +kernel
theorem guard128 : ∀e∈es, Guard u 95824 252968 3 ps128 e := by decide +kernel
theorem go128 : u.Fit 128 := by decide +kernel
def ps152 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 116⟩, 116, 28822, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 51⟩, 51, 24330, 95824, [2430, 2490, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok152 : Entries u 95824 152 81 ps152 := by decide +kernel
theorem guard152 : ∀e∈es, Guard u 95824 264648 3 ps152 e := by decide +kernel
theorem go152 : u.Fit 152 := by decide +kernel
def ps176 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 127⟩, 127, 29945, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 62⟩, 62, 25453, 95824, [2433, 2504, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 95824, 95824, [2537, 2659]⟩]
theorem ok176 : Entries u 95824 176 81 ps176 := by decide +kernel
theorem guard176 : ∀e∈es, Guard u 95824 280708 3 ps176 e := by decide +kernel
theorem go176 : u.Fit 176 := by decide +kernel
def ps200 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 140⟩, 140, 31442, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 75⟩, 75, 26951, 95824, [2427, 2475, 2653, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 9⟩, 9, 95824, 95824, [2431, 2495, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok200 : Entries u 95824 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard u 95824 299688 4 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
def ps212 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 169⟩, 169, 34437, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 103⟩, 103, 29945, 95824, [2545, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 38⟩, 38, 95824, 95824, [2428, 2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok212 : Entries u 95824 212 81 ps212 := by decide +kernel
theorem guard212 : ∀e∈es, Guard u 95824 341492 4 ps212 e := by decide +kernel
theorem go212 : u.Fit 212 := by decide +kernel
def ps224 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 200⟩, 200, 37057, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 134⟩, 134, 33314, 95824, [2623, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 69⟩, 69, 95824, 95824, [2428, 2480, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 3⟩, 3, 95824, 95824, [2597, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 95824, 95824, [2659]⟩]
theorem ok224 : Entries u 95824 224 81 ps224 := by decide +kernel
theorem guard224 : ∀e∈es, Guard u 95824 386752 5 ps224 e := by decide +kernel
theorem go224 : u.Fit 224 := by decide +kernel
def ps248 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 237⟩, 237, 40426, 95824, [2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 171⟩, 171, 37057, 95824, [2610, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 106⟩, 106, 36308, 95824, [2434, 2509, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 40⟩, 40, 95824, 95824, [2511, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 95824, 95824, [2657, 2659]⟩]
theorem ok248 : Entries u 95824 248 81 ps248 := by decide +kernel
theorem guard248 : ∀e∈es, Guard u 95824 440772 5 ps248 e := by decide +kernel
theorem go248 : u.Fit 248 := by decide +kernel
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
abbrev u : Bank := ⟨helperBank 4,95824⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def ps98 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 8⟩, 8, 63570, 95824, [2429, 2484, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok98 : Entries u 63570 98 81 ps98 := by decide +kernel
theorem guard98 : ∀e∈es, Guard u 63570 73790 2 ps98 e := by decide +kernel
theorem go98 : u.Fit 98 := by decide +kernel
def ps110 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 13⟩, 13, 63570, 95824, [2427, 2475, 2654, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok110 : Entries u 63570 110 81 ps110 := by decide +kernel
theorem guard110 : ∀e∈es, Guard u 63570 81090 2 ps110 e := by decide +kernel
theorem go110 : u.Fit 110 := by decide +kernel
def ps128 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 22⟩, 22, 63570, 95824, [2430, 2489, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok128 : Entries u 63570 128 81 ps128 := by decide +kernel
theorem guard128 : ∀e∈es, Guard u 63570 94230 2 ps128 e := by decide +kernel
theorem go128 : u.Fit 128 := by decide +kernel
def ps146 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 31⟩, 31, 63570, 95824, [2427, 2476, 2657, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok146 : Entries u 63570 146 81 ps146 := by decide +kernel
theorem guard146 : ∀e∈es, Guard u 63570 107370 2 ps146 e := by decide +kernel
theorem go146 : u.Fit 146 := by decide +kernel
def ps170 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 45⟩, 45, 63570, 95824, [2427, 2475, 2653, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 63570, 95824, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok170 : Entries u 63570 170 81 ps170 := by decide +kernel
theorem guard170 : ∀e∈es, Guard u 63570 127810 3 ps170 e := by decide +kernel
theorem go170 : u.Fit 170 := by decide +kernel
def ps194 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 57⟩, 57, 31289, 95824, [2427, 2475, 2654, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 13⟩, 13, 63570, 95824, [2630, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok194 : Entries u 63570 194 81 ps194 := by decide +kernel
theorem guard194 : ∀e∈es, Guard u 63570 145330 3 ps194 e := by decide +kernel
theorem go194 : u.Fit 194 := by decide +kernel
def ps212 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 66⟩, 66, 31785, 95824, [2428, 2480, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 22⟩, 22, 63570, 95824, [2580, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok212 : Entries u 63570 212 81 ps212 := by decide +kernel
theorem guard212 : ∀e∈es, Guard u 63570 158470 3 ps212 e := by decide +kernel
theorem go212 : u.Fit 212 := by decide +kernel
def ps236 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 81⟩, 81, 33523, 95824, [2428, 2480, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 37⟩, 37, 63570, 95824, [2519, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok236 : Entries u 63570 236 81 ps236 := by decide +kernel
theorem guard236 : ∀e∈es, Guard u 63570 180370 3 ps236 e := by decide +kernel
theorem go236 : u.Fit 236 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 96⟩, 96, 35510, 95824, [2430, 2489, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 52⟩, 52, 63570, 95824, [2479, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 8⟩, 8, 63570, 95824, [2608, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 63570, 95824, [2659]⟩]
theorem ok254 : Entries u 63570 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 63570 202270 4 ps254 e := by decide +kernel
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
abbrev u : Bank := ⟨helperBank 4,95824⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def ps92 : List Entry := [⟨⟨2, 1, 11⟩, ⟨1, 1, 5⟩, 5, 51622, 95824, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨1, 1, 5⟩, 5, 51622, 95824, [2526, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok92 : Entries u 51622 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 51622 57462 2 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps110 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 11, 51622, 95824, [2429, 2485, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 11⟩, 11, 51622, 95824, [2446, 2566, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok110 : Entries u 51622 110 81 ps110 := by decide +kernel
theorem guard110 : ∀e∈es, Guard u 51622 66222 2 ps110 e := by decide +kernel
theorem go110 : u.Fit 110 := by decide +kernel
def ps128 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 18⟩, 18, 51622, 95824, [2428, 2480, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 18⟩, 18, 51622, 95824, [2445, 2561, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok128 : Entries u 51622 128 81 ps128 := by decide +kernel
theorem guard128 : ∀e∈es, Guard u 51622 76442 2 ps128 e := by decide +kernel
theorem go128 : u.Fit 128 := by decide +kernel
def ps146 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 26⟩, 26, 51622, 95824, [2429, 2485, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 26⟩, 26, 51622, 95824, [2445, 2561, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok146 : Entries u 51622 146 81 ps146 := by decide +kernel
theorem guard146 : ∀e∈es, Guard u 51622 88122 2 ps146 e := by decide +kernel
theorem go146 : u.Fit 146 := by decide +kernel
def ps164 : List Entry := [⟨⟨2, 1, 11⟩, ⟨1, 1, 35⟩, 35, 51622, 95824, [2416, 2423, 2449, 2545, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨1, 1, 35⟩, 35, 51622, 95824, [2515, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 51622, 95824, [2648, 2659]⟩]
theorem ok164 : Entries u 51622 164 81 ps164 := by decide +kernel
theorem guard164 : ∀e∈es, Guard u 51622 101262 2 ps164 e := by decide +kernel
theorem go164 : u.Fit 164 := by decide +kernel
def ps182 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 44⟩, 44, 51622, 95824, [2426, 2471, 2638, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 44⟩, 44, 51622, 95824, [2441, 2542, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 8⟩, 8, 51622, 95824, [2604, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok182 : Entries u 51622 182 81 ps182 := by decide +kernel
theorem guard182 : ∀e∈es, Guard u 51622 114402 3 ps182 e := by decide +kernel
theorem go182 : u.Fit 182 := by decide +kernel
def ps200 : List Entry := [⟨⟨2, 1, 11⟩, ⟨1, 1, 55⟩, 55, 51622, 95824, [2415, 2419, 2433, 2485, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨1, 1, 55⟩, 55, 51622, 95824, [2504, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 19⟩, 19, 51622, 95824, [2567, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok200 : Entries u 51622 200 81 ps200 := by decide +kernel
theorem guard200 : ∀e∈es, Guard u 51622 130462 3 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel
def ps230 : List Entry := [⟨⟨2, 1, 10⟩, ⟨1, 1, 72⟩, 72, 34280, 95824, [2417, 2428, 2468, 2616, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 72⟩, 72, 51622, 95824, [2536, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 36⟩, 36, 51622, 95824, [2497, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 51622, 95824, [2640, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok230 : Entries u 51622 230 81 ps230 := by decide +kernel
theorem guard230 : ∀e∈es, Guard u 51622 155282 4 ps230 e := by decide +kernel
theorem go230 : u.Fit 230 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 10⟩, ⟨1, 1, 90⟩, 90, 36095, 95824, [2418, 2433, 2488, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 90⟩, 90, 49203, 95824, [2516, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 54⟩, 54, 51622, 95824, [2448, 2576, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 19⟩, 19, 51622, 95824, [2562, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 51622, 95824, [2659]⟩]
theorem ok254 : Entries u 51622 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 51622 181562 4 ps254 e := by decide +kernel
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
abbrev u : Bank := ⟨helperBank 4,95824⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def ps92 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 4⟩, 4, 41575, 95824, [2431, 2494, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 4⟩, 4, 41575, 95824, [2425, 2466, 2618, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 4⟩, 4, 41575, 95824, [2607, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok92 : Entries u 41575 92 81 ps92 := by decide +kernel
theorem guard92 : ∀e∈es, Guard u 41575 45955 2 ps92 e := by decide +kernel
theorem go92 : u.Fit 92 := by decide +kernel
def ps104 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 7⟩, 7, 41575, 95824, [2427, 2476, 2658, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 7⟩, 7, 41575, 95824, [2421, 2447, 2544, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 7⟩, 7, 41575, 95824, [2603, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok104 : Entries u 41575 104 81 ps104 := by decide +kernel
theorem guard104 : ∀e∈es, Guard u 41575 50335 2 ps104 e := by decide +kernel
theorem go104 : u.Fit 104 := by decide +kernel
def ps122 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 13⟩, 13, 41575, 95824, [2430, 2489, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 13⟩, 13, 41575, 95824, [2424, 2461, 2598, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 13⟩, 13, 41575, 95824, [2601, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok122 : Entries u 41575 122 81 ps122 := by decide +kernel
theorem guard122 : ∀e∈es, Guard u 41575 59095 2 ps122 e := by decide +kernel
theorem go122 : u.Fit 122 := by decide +kernel
def ps140 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 19⟩, 19, 41575, 95824, [2427, 2475, 2653, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 19⟩, 19, 41575, 95824, [2421, 2447, 2543, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 19⟩, 19, 41575, 95824, [2594, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 41575, 95824, [2656, 2659]⟩]
theorem ok140 : Entries u 41575 140 81 ps140 := by decide +kernel
theorem guard140 : ∀e∈es, Guard u 41575 67855 2 ps140 e := by decide +kernel
theorem go140 : u.Fit 140 := by decide +kernel
def ps164 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 29⟩, 29, 41575, 95824, [2429, 2484, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 29⟩, 29, 41575, 95824, [2423, 2456, 2579, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 29⟩, 29, 41575, 95824, [2586, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 41575, 95824, [2565, 2659]⟩]
theorem ok164 : Entries u 41575 164 81 ps164 := by decide +kernel
theorem guard164 : ∀e∈es, Guard u 41575 82455 2 ps164 e := by decide +kernel
theorem go164 : u.Fit 164 := by decide +kernel
def ps182 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 37⟩, 37, 41575, 95824, [2427, 2475, 2653, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 37⟩, 37, 41575, 95824, [2421, 2447, 2543, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 37⟩, 37, 41575, 95824, [2576, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 8⟩, 8, 41575, 95824, [2529, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok182 : Entries u 41575 182 81 ps182 := by decide +kernel
theorem guard182 : ∀e∈es, Guard u 41575 94135 3 ps182 e := by decide +kernel
theorem go182 : u.Fit 182 := by decide +kernel
def ps206 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 50⟩, 50, 41575, 95824, [2429, 2484, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 50⟩, 50, 41575, 95824, [2424, 2461, 2598, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 50⟩, 50, 41575, 95824, [2563, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 21⟩, 21, 41575, 95824, [2486, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok206 : Entries u 41575 206 81 ps206 := by decide +kernel
theorem guard206 : ∀e∈es, Guard u 41575 113115 3 ps206 e := by decide +kernel
theorem go206 : u.Fit 206 := by decide +kernel
def ps230 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 65⟩, 65, 41575, 95824, [2431, 2494, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 65⟩, 65, 41575, 95824, [2426, 2470, 2634, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 65⟩, 65, 41575, 95824, [2548, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 36⟩, 36, 41575, 95824, [2444, 2556, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 8⟩, 8, 41575, 95824, [2571, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 41575, 95824, [2659]⟩]
theorem ok230 : Entries u 41575 230 81 ps230 := by decide +kernel
theorem guard230 : ∀e∈es, Guard u 41575 135015 4 ps230 e := by decide +kernel
theorem go230 : u.Fit 230 := by decide +kernel
def ps254 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 82⟩, 82, 40600, 95824, [2428, 2480, 2659]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 82⟩, 82, 40114, 95824, [2424, 2461, 2598, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 82⟩, 82, 41575, 95824, [2526, 2659]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 53⟩, 53, 41575, 95824, [2419, 2438, 2508, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 53⟩, 53, 41575, 95824, [2607, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 25⟩, 25, 41575, 95824, [2501, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 41575, 95824, [2593, 2659]⟩]
theorem ok254 : Entries u 41575 254 81 ps254 := by decide +kernel
theorem guard254 : ∀e∈es, Guard u 41575 159835 4 ps254 e := by decide +kernel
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
theorem result : AxLedger u 95824 81 es 243 {bankwideFree25.shape with U:=17840} 4180 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 209168⟩, ⟨104, 96153847, 229608⟩, ⟨128, 78125000, 252968⟩, ⟨152, 65789474, 264648⟩, ⟨176, 56818182, 280708⟩, ⟨200, 50000000, 299688⟩, ⟨212, 47169812, 341492⟩, ⟨224, 44642858, 386752⟩, ⟨248, 40322581, 440772⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps128, _, ok128,guard128,go128, by decide⟩
  · exact ⟨by decide +kernel, ps152, _, ok152,guard152,go152, by decide⟩
  · exact ⟨by decide +kernel, ps176, _, ok176,guard176,go176, by decide⟩
  · exact ⟨by decide +kernel, ps200, _, ok200,guard200,go200, by decide⟩
  · exact ⟨by decide +kernel, ps212, _, ok212,guard212,go212, by decide⟩
  · exact ⟨by decide +kernel, ps224, _, ok224,guard224,go224, by decide⟩
  · exact ⟨by decide +kernel, ps248, _, ok248,guard248,go248, by decide⟩
end AX0
namespace AX1
theorem result : AxLedger u 63570 81 es 243 {bankwideFree25.shape with U:=17840} 2330 := by
  refine ⟨⟨10000000000, 123456791, [⟨98, 102040817, 73790⟩, ⟨110, 90909091, 81090⟩, ⟨128, 78125000, 94230⟩, ⟨146, 68493151, 107370⟩, ⟨170, 58823530, 127810⟩, ⟨194, 51546392, 145330⟩, ⟨212, 47169812, 158470⟩, ⟨236, 42372882, 180370⟩, ⟨254, 39370079, 202270⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps98, _, ok98,guard98,go98, by decide⟩
  · exact ⟨by decide +kernel, ps110, _, ok110,guard110,go110, by decide⟩
  · exact ⟨by decide +kernel, ps128, _, ok128,guard128,go128, by decide⟩
  · exact ⟨by decide +kernel, ps146, _, ok146,guard146,go146, by decide⟩
  · exact ⟨by decide +kernel, ps170, _, ok170,guard170,go170, by decide⟩
  · exact ⟨by decide +kernel, ps194, _, ok194,guard194,go194, by decide⟩
  · exact ⟨by decide +kernel, ps212, _, ok212,guard212,go212, by decide⟩
  · exact ⟨by decide +kernel, ps236, _, ok236,guard236,go236, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX1
namespace AX2
theorem result : AxLedger u 51622 81 es 243 {bankwideFree25.shape with U:=17840} 1995 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 57462⟩, ⟨110, 90909091, 66222⟩, ⟨128, 78125000, 76442⟩, ⟨146, 68493151, 88122⟩, ⟨164, 60975610, 101262⟩, ⟨182, 54945055, 114402⟩, ⟨200, 50000000, 130462⟩, ⟨230, 43478261, 155282⟩, ⟨254, 39370079, 181562⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps110, _, ok110,guard110,go110, by decide⟩
  · exact ⟨by decide +kernel, ps128, _, ok128,guard128,go128, by decide⟩
  · exact ⟨by decide +kernel, ps146, _, ok146,guard146,go146, by decide⟩
  · exact ⟨by decide +kernel, ps164, _, ok164,guard164,go164, by decide⟩
  · exact ⟨by decide +kernel, ps182, _, ok182,guard182,go182, by decide⟩
  · exact ⟨by decide +kernel, ps200, _, ok200,guard200,go200, by decide⟩
  · exact ⟨by decide +kernel, ps230, _, ok230,guard230,go230, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX2
namespace AX3
theorem result : AxLedger u 41575 81 es 243 {bankwideFree25.shape with U:=17840} 1705 := by
  refine ⟨⟨10000000000, 123456791, [⟨92, 108695653, 45955⟩, ⟨104, 96153847, 50335⟩, ⟨122, 81967214, 59095⟩, ⟨140, 71428572, 67855⟩, ⟨164, 60975610, 82455⟩, ⟨182, 54945055, 94135⟩, ⟨206, 48543690, 113115⟩, ⟨230, 43478261, 135015⟩, ⟨254, 39370079, 159835⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps92, _, ok92,guard92,go92, by decide⟩
  · exact ⟨by decide +kernel, ps104, _, ok104,guard104,go104, by decide⟩
  · exact ⟨by decide +kernel, ps122, _, ok122,guard122,go122, by decide⟩
  · exact ⟨by decide +kernel, ps140, _, ok140,guard140,go140, by decide⟩
  · exact ⟨by decide +kernel, ps164, _, ok164,guard164,go164, by decide⟩
  · exact ⟨by decide +kernel, ps182, _, ok182,guard182,go182, by decide⟩
  · exact ⟨by decide +kernel, ps206, _, ok206,guard206,go206, by decide⟩
  · exact ⟨by decide +kernel, ps230, _, ok230,guard230,go230, by decide⟩
  · exact ⟨by decide +kernel, ps254, _, ok254,guard254,go254, by decide⟩
end AX3

end Layer89
end

end
