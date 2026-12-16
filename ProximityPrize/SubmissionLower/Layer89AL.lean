import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace AX0
abbrev u : Bank := ⟨bankAt 4 335910,255910⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def ps84 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 41⟩, 41, 17778, 255910, [2423, 2538, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 8⟩, 8, 80000, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok84 : Entries u 80000 84 81 ps84 := by decide +kernel
theorem guard84 : ∀e∈es, Guard u 80000 168785 3 ps84 e := by decide +kernel
theorem go84 : u.Fit 84 := by decide +kernel
def ps87 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 41⟩, 41, 17778, 255910, [2405, 2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 12⟩, 12, 80000, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok87 : Entries u 80000 87 81 ps87 := by decide +kernel
theorem guard87 : ∀e∈es, Guard u 80000 173805 3 ps87 e := by decide +kernel
theorem go87 : u.Fit 87 := by decide +kernel
def ps90 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 41⟩, 41, 15802, 255910, [2400, 2427, 2530, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 16⟩, 16, 80000, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok90 : Entries u 80000 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 80000 178825 3 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps93 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 42⟩, 42, 15802, 255910, [2403, 2442, 2590, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 19⟩, 19, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok93 : Entries u 80000 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 80000 182590 3 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps96 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 43⟩, 43, 17778, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 23⟩, 23, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok96 : Entries u 80000 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 80000 187610 3 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps99 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 45⟩, 45, 17778, 255910, [2421, 2528, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 27⟩, 27, 80000, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok99 : Entries u 80000 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard u 80000 192630 3 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
def ps102 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 51⟩, 51, 17778, 255910, [2514, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 31⟩, 31, 80000, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok102 : Entries u 80000 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 80000 197650 3 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps105 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 46⟩, 46, 17778, 255910, [2405, 2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 35⟩, 35, 80000, 255910, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok105 : Entries u 80000 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 80000 202670 3 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps108 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 47⟩, 47, 17778, 255910, [2406, 2456, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 38⟩, 38, 26667, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok108 : Entries u 80000 108 81 ps108 := by decide +kernel
theorem guard108 : ∀e∈es, Guard u 80000 206435 3 ps108 e := by decide +kernel
theorem go108 : u.Fit 108 := by decide +kernel
def ps111 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 48⟩, 48, 17778, 255910, [2407, 2460, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 39⟩, 39, 23703, 255910, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok111 : Entries u 80000 111 81 ps111 := by decide +kernel
theorem guard111 : ∀e∈es, Guard u 80000 207690 3 ps111 e := by decide +kernel
theorem go111 : u.Fit 111 := by decide +kernel
def ps114 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 49⟩, 49, 17778, 255910, [2407, 2460, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 40⟩, 40, 19753, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok114 : Entries u 80000 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 80000 208945 3 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps117 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 51⟩, 51, 17778, 255910, [2422, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 42⟩, 42, 26667, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok117 : Entries u 80000 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 80000 211455 3 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps120 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 51⟩, 51, 17778, 255910, [2404, 2446, 2606, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 43⟩, 43, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok120 : Entries u 80000 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 80000 212710 3 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps123 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 52⟩, 52, 17778, 255910, [2403, 2441, 2585, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 44⟩, 44, 17778, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok123 : Entries u 80000 123 81 ps123 := by decide +kernel
theorem guard123 : ∀e∈es, Guard u 80000 213965 3 ps123 e := by decide +kernel
theorem go123 : u.Fit 123 := by decide +kernel
def ps126 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 53⟩, 53, 17778, 255910, [2400, 2427, 2530, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 45⟩, 45, 23703, 255910, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok126 : Entries u 80000 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 80000 215220 3 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps129 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 59⟩, 59, 17778, 255910, [2465, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 46⟩, 46, 19753, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok129 : Entries u 80000 129 81 ps129 := by decide +kernel
theorem guard129 : ∀e∈es, Guard u 80000 216475 3 ps129 e := by decide +kernel
theorem go129 : u.Fit 129 := by decide +kernel
def ps132 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 55⟩, 55, 17778, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 47⟩, 47, 20630, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok132 : Entries u 80000 132 81 ps132 := by decide +kernel
theorem guard132 : ∀e∈es, Guard u 80000 217730 3 ps132 e := by decide +kernel
theorem go132 : u.Fit 132 := by decide +kernel
def ps135 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 59⟩, 59, 17778, 255910, [2429, 2567, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 49⟩, 49, 23703, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok135 : Entries u 80000 135 81 ps135 := by decide +kernel
theorem guard135 : ∀e∈es, Guard u 80000 220240 3 ps135 e := by decide +kernel
theorem go135 : u.Fit 135 := by decide +kernel
def ps138 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 58⟩, 58, 17778, 255910, [2399, 2422, 2509, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 50⟩, 50, 23703, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok138 : Entries u 80000 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 80000 221495 3 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps141 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 60⟩, 60, 17778, 255910, [2406, 2455, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 53⟩, 53, 26667, 255910, [2401, 2431, 2545, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok141 : Entries u 80000 141 81 ps141 := by decide +kernel
theorem guard141 : ∀e∈es, Guard u 80000 225260 3 ps141 e := by decide +kernel
theorem go141 : u.Fit 141 := by decide +kernel
def ps144 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 61⟩, 61, 17778, 255910, [2400, 2427, 2529, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 53⟩, 53, 23703, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2612, 2619]⟩]
theorem ok144 : Entries u 80000 144 81 ps144 := by decide +kernel
theorem guard144 : ∀e∈es, Guard u 80000 225260 3 ps144 e := by decide +kernel
theorem go144 : u.Fit 144 := by decide +kernel
def ps147 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 63⟩, 63, 17778, 255910, [2405, 2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 54⟩, 54, 19753, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2591, 2619]⟩]
theorem ok147 : Entries u 80000 147 81 ps147 := by decide +kernel
theorem guard147 : ∀e∈es, Guard u 80000 226515 3 ps147 e := by decide +kernel
theorem go147 : u.Fit 147 := by decide +kernel
def ps150 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 64⟩, 64, 17778, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 56⟩, 56, 23703, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2571, 2619]⟩]
theorem ok150 : Entries u 80000 150 81 ps150 := by decide +kernel
theorem guard150 : ∀e∈es, Guard u 80000 229025 3 ps150 e := by decide +kernel
theorem go150 : u.Fit 150 := by decide +kernel
def ps153 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 66⟩, 66, 17778, 255910, [2401, 2432, 2550, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 57⟩, 57, 22093, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2551, 2619]⟩]
theorem ok153 : Entries u 80000 153 81 ps153 := by decide +kernel
theorem guard153 : ∀e∈es, Guard u 80000 230280 3 ps153 e := by decide +kernel
theorem go153 : u.Fit 153 := by decide +kernel
def ps156 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 67⟩, 67, 17778, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 60⟩, 60, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2532, 2619]⟩]
theorem ok156 : Entries u 80000 156 81 ps156 := by decide +kernel
theorem guard156 : ∀e∈es, Guard u 80000 234045 3 ps156 e := by decide +kernel
theorem go156 : u.Fit 156 := by decide +kernel
def ps159 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 69⟩, 69, 17778, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 62⟩, 62, 26667, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2513, 2619]⟩]
theorem ok159 : Entries u 80000 159 81 ps159 := by decide +kernel
theorem guard159 : ∀e∈es, Guard u 80000 236555 3 ps159 e := by decide +kernel
theorem go159 : u.Fit 159 := by decide +kernel
def ps162 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 72⟩, 72, 17778, 255910, [2404, 2446, 2606, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 62⟩, 62, 22386, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2494, 2619]⟩]
theorem ok162 : Entries u 80000 162 81 ps162 := by decide +kernel
theorem guard162 : ∀e∈es, Guard u 80000 236555 3 ps162 e := by decide +kernel
theorem go162 : u.Fit 162 := by decide +kernel
def ps165 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 72⟩, 72, 19753, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 64⟩, 64, 23703, 255910, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2475, 2619]⟩]
theorem ok165 : Entries u 80000 165 81 ps165 := by decide +kernel
theorem guard165 : ∀e∈es, Guard u 80000 239065 3 ps165 e := by decide +kernel
theorem go165 : u.Fit 165 := by decide +kernel
def ps168 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 74⟩, 74, 20191, 255910, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 67⟩, 67, 26667, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2457, 2619]⟩]
theorem ok168 : Entries u 80000 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 80000 242830 4 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps171 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 76⟩, 76, 19753, 255910, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 68⟩, 68, 23703, 255910, [2397, 2413, 2473, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2439, 2617, 2619]⟩]
theorem ok171 : Entries u 80000 171 81 ps171 := by decide +kernel
theorem guard171 : ∀e∈es, Guard u 80000 244085 4 ps171 e := by decide +kernel
theorem go171 : u.Fit 171 := by decide +kernel
def ps174 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 78⟩, 78, 19753, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 70⟩, 70, 23703, 255910, [2398, 2417, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2421, 2529, 2619]⟩]
theorem ok174 : Entries u 80000 174 81 ps174 := by decide +kernel
theorem guard174 : ∀e∈es, Guard u 80000 246595 4 ps174 e := by decide +kernel
theorem go174 : u.Fit 174 := by decide +kernel
def ps177 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 80⟩, 80, 20045, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 72⟩, 72, 23703, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 80000, 255910, [2404, 2445, 2602, 2619]⟩]
theorem ok177 : Entries u 80000 177 81 ps177 := by decide +kernel
theorem guard177 : ∀e∈es, Guard u 80000 249105 4 ps177 e := by decide +kernel
theorem go177 : u.Fit 177 := by decide +kernel
def ps180 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 83⟩, 83, 23703, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 74⟩, 74, 23045, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 4⟩, 4, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok180 : Entries u 80000 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 80000 251615 4 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 85⟩, 85, 19753, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 76⟩, 76, 23703, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 13⟩, 13, 80000, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok183 : Entries u 80000 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 80000 255060 4 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps186 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 88⟩, 88, 23703, 255910, [2398, 2417, 2490, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 79⟩, 79, 23703, 255910, [2399, 2422, 2509, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 22⟩, 22, 80000, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok186 : Entries u 80000 186 81 ps186 := by decide +kernel
theorem guard186 : ∀e∈es, Guard u 80000 266355 4 ps186 e := by decide +kernel
theorem go186 : u.Fit 186 := by decide +kernel
def ps189 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 90⟩, 90, 23703, 255910, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 81⟩, 81, 23703, 255910, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 30⟩, 30, 80000, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok189 : Entries u 80000 189 81 ps189 := by decide +kernel
theorem guard189 : ∀e∈es, Guard u 80000 276395 4 ps189 e := by decide +kernel
theorem go189 : u.Fit 189 := by decide +kernel
def ps192 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 92⟩, 92, 22093, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 84⟩, 84, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 39⟩, 39, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2619]⟩]
theorem ok192 : Entries u 80000 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 80000 287690 4 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps195 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 95⟩, 95, 23045, 255910, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 86⟩, 86, 23703, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 48⟩, 48, 80000, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2606, 2619]⟩]
theorem ok195 : Entries u 80000 195 81 ps195 := by decide +kernel
theorem guard195 : ∀e∈es, Guard u 80000 298985 4 ps195 e := by decide +kernel
theorem go195 : u.Fit 195 := by decide +kernel
def ps198 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 99⟩, 99, 23703, 255910, [2403, 2441, 2585, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 89⟩, 89, 25679, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 57⟩, 57, 80000, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2586, 2619]⟩]
theorem ok198 : Entries u 80000 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 80000 310280 4 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps201 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 101⟩, 101, 23045, 255910, [2397, 2412, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 92⟩, 92, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 65⟩, 65, 80000, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2566, 2619]⟩]
theorem ok201 : Entries u 80000 201 81 ps201 := by decide +kernel
theorem guard201 : ∀e∈es, Guard u 80000 320320 5 ps201 e := by decide +kernel
theorem go201 : u.Fit 201 := by decide +kernel
def ps204 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 104⟩, 104, 23045, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 95⟩, 95, 26667, 255910, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 74⟩, 74, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2546, 2619]⟩]
theorem ok204 : Entries u 80000 204 81 ps204 := by decide +kernel
theorem guard204 : ∀e∈es, Guard u 80000 331615 5 ps204 e := by decide +kernel
theorem go204 : u.Fit 204 := by decide +kernel
def ps207 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 107⟩, 107, 23045, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 98⟩, 98, 26667, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 83⟩, 83, 80000, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2527, 2619]⟩]
theorem ok207 : Entries u 80000 207 81 ps207 := by decide +kernel
theorem guard207 : ∀e∈es, Guard u 80000 342910 5 ps207 e := by decide +kernel
theorem go207 : u.Fit 207 := by decide +kernel
def ps210 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 111⟩, 111, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 101⟩, 101, 25679, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 88⟩, 88, 35555, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2508, 2619]⟩]
theorem ok210 : Entries u 80000 210 81 ps210 := by decide +kernel
theorem guard210 : ∀e∈es, Guard u 80000 349185 5 ps210 e := by decide +kernel
theorem go210 : u.Fit 210 := by decide +kernel
def ps213 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 114⟩, 114, 23703, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 105⟩, 105, 26667, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 91⟩, 91, 30946, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2489, 2619]⟩]
theorem ok213 : Entries u 80000 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 80000 352950 5 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps216 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 118⟩, 118, 26667, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 108⟩, 108, 26667, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 95⟩, 95, 29629, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2470, 2619]⟩]
theorem ok216 : Entries u 80000 216 81 ps216 := by decide +kernel
theorem guard216 : ∀e∈es, Guard u 80000 357970 5 ps216 e := by decide +kernel
theorem go216 : u.Fit 216 := by decide +kernel
def ps219 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 122⟩, 122, 26667, 255910, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 112⟩, 112, 26667, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 99⟩, 99, 31934, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2452, 2619]⟩]
theorem ok219 : Entries u 80000 219 81 ps219 := by decide +kernel
theorem guard219 : ∀e∈es, Guard u 80000 362990 5 ps219 e := by decide +kernel
theorem go219 : u.Fit 219 := by decide +kernel
def ps222 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 126⟩, 126, 26667, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 116⟩, 116, 26667, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 103⟩, 103, 29629, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2434, 2592, 2619]⟩]
theorem ok222 : Entries u 80000 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 80000 368010 5 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
def ps225 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 130⟩, 130, 26667, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 120⟩, 120, 26667, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 107⟩, 107, 30946, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2416, 2504, 2619]⟩]
theorem ok225 : Entries u 80000 225 81 ps225 := by decide +kernel
theorem guard225 : ∀e∈es, Guard u 80000 373030 5 ps225 e := by decide +kernel
theorem go225 : u.Fit 225 := by decide +kernel
def ps228 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 134⟩, 134, 26667, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 125⟩, 125, 26667, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 112⟩, 112, 29629, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 80000, 255910, [2399, 2422, 2509, 2619]⟩]
theorem ok228 : Entries u 80000 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 80000 379305 5 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
def ps231 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 139⟩, 139, 26667, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 130⟩, 130, 26667, 255910, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 116⟩, 116, 31660, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 11⟩, 11, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 80000, 255910, [2566, 2619]⟩]
theorem ok231 : Entries u 80000 231 81 ps231 := by decide +kernel
theorem guard231 : ∀e∈es, Guard u 80000 384325 5 ps231 e := by decide +kernel
theorem go231 : u.Fit 231 := by decide +kernel
def ps234 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 144⟩, 144, 26667, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 134⟩, 134, 29629, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 121⟩, 121, 33140, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 27⟩, 27, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 80000, 255910, [2547, 2619]⟩]
theorem ok234 : Entries u 80000 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 80000 390600 5 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
def ps237 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 149⟩, 149, 28312, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 139⟩, 139, 29629, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 126⟩, 126, 32701, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 42⟩, 42, 80000, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 80000, 255910, [2527, 2619]⟩]
theorem ok237 : Entries u 80000 237 81 ps237 := by decide +kernel
theorem guard237 : ∀e∈es, Guard u 80000 396875 5 ps237 e := by decide +kernel
theorem go237 : u.Fit 237 := by decide +kernel
def ps240 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 155⟩, 155, 26667, 255910, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 145⟩, 145, 29629, 255910, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 132⟩, 132, 33580, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 58⟩, 58, 80000, 255910, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 80000, 255910, [2508, 2619]⟩]
theorem ok240 : Entries u 80000 240 81 ps240 := by decide +kernel
theorem guard240 : ∀e∈es, Guard u 80000 404405 6 ps240 e := by decide +kernel
theorem go240 : u.Fit 240 := by decide +kernel
def ps243 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 161⟩, 161, 27654, 255910, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 151⟩, 151, 29629, 255910, [2396, 2408, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 138⟩, 138, 35555, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 74⟩, 74, 80000, 255910, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨5, 5, 0⟩, 0, 80000, 255910, [2489, 2619]⟩]
theorem ok243 : Entries u 80000 243 81 ps243 := by decide +kernel
theorem guard243 : ∀e∈es, Guard u 80000 411935 6 ps243 e := by decide +kernel
theorem go243 : u.Fit 243 := by decide +kernel
end AX0

end Layer89
end
end

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace AX1
abbrev u : Bank := ⟨bankAt 4 160000,80000⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def ps84 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 18⟩, 18, 69932, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok84 : Entries u 69932 84 81 ps84 := by decide +kernel
theorem guard84 : ∀e∈es, Guard u 69932 91267 2 ps84 e := by decide +kernel
theorem go84 : u.Fit 84 := by decide +kernel
def ps87 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 20⟩, 20, 69932, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok87 : Entries u 69932 87 81 ps87 := by decide +kernel
theorem guard87 : ∀e∈es, Guard u 69932 93777 2 ps87 e := by decide +kernel
theorem go87 : u.Fit 87 := by decide +kernel
def ps90 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 22⟩, 22, 69932, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok90 : Entries u 69932 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 69932 96287 2 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps93 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 24⟩, 24, 69932, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok93 : Entries u 69932 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 69932 98797 2 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps96 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 26⟩, 26, 69932, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok96 : Entries u 69932 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 69932 101307 2 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps99 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 28⟩, 28, 69932, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok99 : Entries u 69932 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard u 69932 103817 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
def ps102 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 30⟩, 30, 69932, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok102 : Entries u 69932 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 69932 106327 2 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps105 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 32⟩, 32, 69932, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok105 : Entries u 69932 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 69932 108837 2 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps108 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 34⟩, 34, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok108 : Entries u 69932 108 81 ps108 := by decide +kernel
theorem guard108 : ∀e∈es, Guard u 69932 111347 2 ps108 e := by decide +kernel
theorem go108 : u.Fit 108 := by decide +kernel
def ps111 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 37⟩, 37, 69932, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok111 : Entries u 69932 111 81 ps111 := by decide +kernel
theorem guard111 : ∀e∈es, Guard u 69932 115112 2 ps111 e := by decide +kernel
theorem go111 : u.Fit 111 := by decide +kernel
def ps114 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 39⟩, 39, 69932, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok114 : Entries u 69932 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 69932 117622 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps117 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 41⟩, 41, 69932, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok117 : Entries u 69932 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 69932 120132 2 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps120 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 43⟩, 43, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok120 : Entries u 69932 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 69932 122642 2 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps123 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 46⟩, 46, 69932, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok123 : Entries u 69932 123 81 ps123 := by decide +kernel
theorem guard123 : ∀e∈es, Guard u 69932 126407 2 ps123 e := by decide +kernel
theorem go123 : u.Fit 123 := by decide +kernel
def ps126 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 47⟩, 47, 23311, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok126 : Entries u 69932 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 69932 127662 2 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps129 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 48⟩, 48, 23311, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok129 : Entries u 69932 129 81 ps129 := by decide +kernel
theorem guard129 : ∀e∈es, Guard u 69932 128917 2 ps129 e := by decide +kernel
theorem go129 : u.Fit 129 := by decide +kernel
def ps132 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 49⟩, 49, 23311, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok132 : Entries u 69932 132 81 ps132 := by decide +kernel
theorem guard132 : ∀e∈es, Guard u 69932 130172 2 ps132 e := by decide +kernel
theorem go132 : u.Fit 132 := by decide +kernel
def ps135 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 50⟩, 50, 23311, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok135 : Entries u 69932 135 81 ps135 := by decide +kernel
theorem guard135 : ∀e∈es, Guard u 69932 131427 2 ps135 e := by decide +kernel
theorem go135 : u.Fit 135 := by decide +kernel
def ps138 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 52⟩, 52, 23311, 80000, [2403, 2441, 2585, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok138 : Entries u 69932 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 69932 133937 2 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps141 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 53⟩, 53, 23311, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok141 : Entries u 69932 141 81 ps141 := by decide +kernel
theorem guard141 : ∀e∈es, Guard u 69932 135192 2 ps141 e := by decide +kernel
theorem go141 : u.Fit 141 := by decide +kernel
def ps144 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 54⟩, 54, 23311, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok144 : Entries u 69932 144 81 ps144 := by decide +kernel
theorem guard144 : ∀e∈es, Guard u 69932 136447 2 ps144 e := by decide +kernel
theorem go144 : u.Fit 144 := by decide +kernel
def ps147 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 56⟩, 56, 23311, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2619]⟩]
theorem ok147 : Entries u 69932 147 81 ps147 := by decide +kernel
theorem guard147 : ∀e∈es, Guard u 69932 138957 2 ps147 e := by decide +kernel
theorem go147 : u.Fit 147 := by decide +kernel
def ps150 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 57⟩, 57, 23311, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2612, 2619]⟩]
theorem ok150 : Entries u 69932 150 81 ps150 := by decide +kernel
theorem guard150 : ∀e∈es, Guard u 69932 140212 3 ps150 e := by decide +kernel
theorem go150 : u.Fit 150 := by decide +kernel
def ps153 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 58⟩, 58, 25901, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2598, 2619]⟩]
theorem ok153 : Entries u 69932 153 81 ps153 := by decide +kernel
theorem guard153 : ∀e∈es, Guard u 69932 141467 3 ps153 e := by decide +kernel
theorem go153 : u.Fit 153 := by decide +kernel
def ps156 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 60⟩, 60, 23311, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2585, 2619]⟩]
theorem ok156 : Entries u 69932 156 81 ps156 := by decide +kernel
theorem guard156 : ∀e∈es, Guard u 69932 143977 3 ps156 e := by decide +kernel
theorem go156 : u.Fit 156 := by decide +kernel
def ps159 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 62⟩, 62, 23311, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2571, 2619]⟩]
theorem ok159 : Entries u 69932 159 81 ps159 := by decide +kernel
theorem guard159 : ∀e∈es, Guard u 69932 146487 3 ps159 e := by decide +kernel
theorem go159 : u.Fit 159 := by decide +kernel
def ps162 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 63⟩, 63, 25901, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2558, 2619]⟩]
theorem ok162 : Entries u 69932 162 81 ps162 := by decide +kernel
theorem guard162 : ∀e∈es, Guard u 69932 147742 3 ps162 e := by decide +kernel
theorem go162 : u.Fit 162 := by decide +kernel
def ps165 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 65⟩, 65, 23311, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2545, 2619]⟩]
theorem ok165 : Entries u 69932 165 81 ps165 := by decide +kernel
theorem guard165 : ∀e∈es, Guard u 69932 150252 3 ps165 e := by decide +kernel
theorem go165 : u.Fit 165 := by decide +kernel
def ps168 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 67⟩, 67, 23311, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2532, 2619]⟩]
theorem ok168 : Entries u 69932 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 69932 152762 3 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps171 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 69⟩, 69, 23311, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2519, 2619]⟩]
theorem ok171 : Entries u 69932 171 81 ps171 := by decide +kernel
theorem guard171 : ∀e∈es, Guard u 69932 155272 3 ps171 e := by decide +kernel
theorem go171 : u.Fit 171 := by decide +kernel
def ps174 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 71⟩, 71, 23311, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2506, 2619]⟩]
theorem ok174 : Entries u 69932 174 81 ps174 := by decide +kernel
theorem guard174 : ∀e∈es, Guard u 69932 157782 3 ps174 e := by decide +kernel
theorem go174 : u.Fit 174 := by decide +kernel
def ps177 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 73⟩, 73, 23311, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2493, 2619]⟩]
theorem ok177 : Entries u 69932 177 81 ps177 := by decide +kernel
theorem guard177 : ∀e∈es, Guard u 69932 160292 3 ps177 e := by decide +kernel
theorem go177 : u.Fit 177 := by decide +kernel
def ps180 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 75⟩, 75, 31081, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2481, 2619]⟩]
theorem ok180 : Entries u 69932 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 69932 162802 3 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps183 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 77⟩, 77, 25901, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2468, 2619]⟩]
theorem ok183 : Entries u 69932 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 69932 165312 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps186 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 79⟩, 79, 25901, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2456, 2619]⟩]
theorem ok186 : Entries u 69932 186 81 ps186 := by decide +kernel
theorem guard186 : ∀e∈es, Guard u 69932 167822 3 ps186 e := by decide +kernel
theorem go186 : u.Fit 186 := by decide +kernel
def ps189 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 82⟩, 82, 31081, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2443, 2619]⟩]
theorem ok189 : Entries u 69932 189 81 ps189 := by decide +kernel
theorem guard189 : ∀e∈es, Guard u 69932 171587 3 ps189 e := by decide +kernel
theorem go189 : u.Fit 189 := by decide +kernel
def ps192 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 84⟩, 84, 25901, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2431, 2578, 2619]⟩]
theorem ok192 : Entries u 69932 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 69932 174097 3 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps195 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 87⟩, 87, 31081, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2419, 2519, 2619]⟩]
theorem ok195 : Entries u 69932 195 81 ps195 := by decide +kernel
theorem guard195 : ∀e∈es, Guard u 69932 177862 3 ps195 e := by decide +kernel
theorem go195 : u.Fit 195 := by decide +kernel
def ps198 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 90⟩, 90, 31081, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2407, 2461, 2619]⟩]
theorem ok198 : Entries u 69932 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 69932 181627 3 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps201 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 92⟩, 92, 30505, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 69932, 80000, [2395, 2403, 2433, 2547, 2619]⟩]
theorem ok201 : Entries u 69932 201 81 ps201 := by decide +kernel
theorem guard201 : ∀e∈es, Guard u 69932 184137 3 ps201 e := by decide +kernel
theorem go201 : u.Fit 201 := by decide +kernel
def ps204 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 95⟩, 95, 31081, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 7⟩, 7, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2618, 2619]⟩]
theorem ok204 : Entries u 69932 204 81 ps204 := by decide +kernel
theorem guard204 : ∀e∈es, Guard u 69932 187902 3 ps204 e := by decide +kernel
theorem go204 : u.Fit 204 := by decide +kernel
def ps207 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 98⟩, 98, 29354, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 15⟩, 15, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2602, 2619]⟩]
theorem ok207 : Entries u 69932 207 81 ps207 := by decide +kernel
theorem guard207 : ∀e∈es, Guard u 69932 191667 3 ps207 e := by decide +kernel
theorem go207 : u.Fit 207 := by decide +kernel
def ps210 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 102⟩, 102, 31081, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 23⟩, 23, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2587, 2619]⟩]
theorem ok210 : Entries u 69932 210 81 ps210 := by decide +kernel
theorem guard210 : ∀e∈es, Guard u 69932 196687 3 ps210 e := by decide +kernel
theorem go210 : u.Fit 210 := by decide +kernel
def ps213 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 105⟩, 105, 31081, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 31⟩, 31, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2572, 2619]⟩]
theorem ok213 : Entries u 69932 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 69932 200452 3 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps216 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 109⟩, 109, 31081, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 40⟩, 40, 69932, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2556, 2619]⟩]
theorem ok216 : Entries u 69932 216 81 ps216 := by decide +kernel
theorem guard216 : ∀e∈es, Guard u 69932 205472 3 ps216 e := by decide +kernel
theorem go216 : u.Fit 216 := by decide +kernel
def ps219 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 113⟩, 113, 33671, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 48⟩, 48, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2541, 2619]⟩]
theorem ok219 : Entries u 69932 219 81 ps219 := by decide +kernel
theorem guard219 : ∀e∈es, Guard u 69932 210492 4 ps219 e := by decide +kernel
theorem go219 : u.Fit 219 := by decide +kernel
def ps222 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 117⟩, 117, 33671, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 57⟩, 57, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2527, 2619]⟩]
theorem ok222 : Entries u 69932 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 69932 215512 4 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
def ps225 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 121⟩, 121, 31081, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 66⟩, 66, 69932, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2512, 2619]⟩]
theorem ok225 : Entries u 69932 225 81 ps225 := by decide +kernel
theorem guard225 : ∀e∈es, Guard u 69932 221439 4 ps225 e := by decide +kernel
theorem go225 : u.Fit 225 := by decide +kernel
def ps228 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 126⟩, 126, 33671, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 75⟩, 75, 69932, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2497, 2619]⟩]
theorem ok228 : Entries u 69932 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 69932 232734 4 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
def ps231 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 130⟩, 130, 32807, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 84⟩, 84, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2483, 2619]⟩]
theorem ok231 : Entries u 69932 231 81 ps231 := by decide +kernel
theorem guard231 : ∀e∈es, Guard u 69932 244029 4 ps231 e := by decide +kernel
theorem go231 : u.Fit 231 := by decide +kernel
def ps234 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 136⟩, 136, 33671, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 93⟩, 93, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2469, 2619]⟩]
theorem ok234 : Entries u 69932 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 69932 255324 4 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
def ps237 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 141⟩, 141, 36261, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 103⟩, 103, 69932, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2454, 2619]⟩]
theorem ok237 : Entries u 69932 237 81 ps237 := by decide +kernel
theorem guard237 : ∀e∈es, Guard u 69932 267874 4 ps237 e := by decide +kernel
theorem go237 : u.Fit 237 := by decide +kernel
def ps240 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 147⟩, 147, 36261, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 112⟩, 112, 69932, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2440, 2619]⟩]
theorem ok240 : Entries u 69932 240 81 ps240 := by decide +kernel
theorem guard240 : ∀e∈es, Guard u 69932 279169 4 ps240 e := by decide +kernel
theorem go240 : u.Fit 240 := by decide +kernel
def ps243 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 153⟩, 153, 33671, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 122⟩, 122, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2427, 2557, 2619]⟩]
theorem ok243 : Entries u 69932 243 81 ps243 := by decide +kernel
theorem guard243 : ∀e∈es, Guard u 69932 291719 5 ps243 e := by decide +kernel
theorem go243 : u.Fit 243 := by decide +kernel
def ps246 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 159⟩, 159, 37124, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 132⟩, 132, 69932, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2413, 2489, 2619]⟩]
theorem ok246 : Entries u 69932 246 81 ps246 := by decide +kernel
theorem guard246 : ∀e∈es, Guard u 69932 304269 5 ps246 e := by decide +kernel
theorem go246 : u.Fit 246 := by decide +kernel
def ps249 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 166⟩, 166, 36261, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 143⟩, 143, 69932, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 69932, 80000, [2399, 2422, 2510, 2619]⟩]
theorem ok249 : Entries u 69932 249 81 ps249 := by decide +kernel
theorem guard249 : ∀e∈es, Guard u 69932 318074 5 ps249 e := by decide +kernel
theorem go249 : u.Fit 249 := by decide +kernel
def ps252 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 173⟩, 173, 38851, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 150⟩, 150, 46621, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 10⟩, 10, 69932, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 69932, 80000, [2510, 2619]⟩]
theorem ok252 : Entries u 69932 252 81 ps252 := by decide +kernel
theorem guard252 : ∀e∈es, Guard u 69932 326859 5 ps252 e := by decide +kernel
theorem go252 : u.Fit 252 := by decide +kernel
def ps255 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 181⟩, 181, 39714, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 158⟩, 158, 46621, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 29⟩, 29, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 69932, 80000, [2494, 2619]⟩]
theorem ok255 : Entries u 69932 255 81 ps255 := by decide +kernel
theorem guard255 : ∀e∈es, Guard u 69932 336899 5 ps255 e := by decide +kernel
theorem go255 : u.Fit 255 := by decide +kernel
def ps258 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 190⟩, 190, 36261, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 167⟩, 167, 46621, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 47⟩, 47, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 69932, 80000, [2479, 2619]⟩]
theorem ok258 : Entries u 69932 258 81 ps258 := by decide +kernel
theorem guard258 : ∀e∈es, Guard u 69932 348194 5 ps258 e := by decide +kernel
theorem go258 : u.Fit 258 := by decide +kernel
def ps261 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 198⟩, 198, 39714, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 176⟩, 176, 46621, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 66⟩, 66, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 69932, 80000, [2464, 2619]⟩]
theorem ok261 : Entries u 69932 261 81 ps261 := by decide +kernel
theorem guard261 : ∀e∈es, Guard u 69932 359489 6 ps261 e := by decide +kernel
theorem go261 : u.Fit 261 := by decide +kernel
def ps264 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 208⟩, 208, 40577, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 185⟩, 185, 46621, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 85⟩, 85, 69932, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 69932, 80000, [2449, 2619]⟩]
theorem ok264 : Entries u 69932 264 81 ps264 := by decide +kernel
theorem guard264 : ∀e∈es, Guard u 69932 370784 6 ps264 e := by decide +kernel
theorem go264 : u.Fit 264 := by decide +kernel
end AX1

end Layer89
end
end

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace AX2
abbrev u : Bank := ⟨bankAt 4 160000,80000⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def ps84 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 14⟩, 14, 54491, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 14⟩, 14, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok84 : Entries u 54491 84 81 ps84 := by decide +kernel
theorem guard84 : ∀e∈es, Guard u 54491 70806 2 ps84 e := by decide +kernel
theorem go84 : u.Fit 84 := by decide +kernel
def ps87 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 16⟩, 16, 54491, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 16⟩, 16, 54491, 80000, [2413, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok87 : Entries u 54491 87 81 ps87 := by decide +kernel
theorem guard87 : ∀e∈es, Guard u 54491 73316 2 ps87 e := by decide +kernel
theorem go87 : u.Fit 87 := by decide +kernel
def ps90 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 17⟩, 17, 54491, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 17⟩, 17, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok90 : Entries u 54491 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 54491 74571 2 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps93 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 19⟩, 19, 54491, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 19⟩, 19, 54491, 80000, [2412, 2485, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok93 : Entries u 54491 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 54491 77081 2 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps96 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 20⟩, 20, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 20⟩, 20, 54491, 80000, [2409, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok96 : Entries u 54491 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 54491 78336 2 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps99 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 22⟩, 22, 54491, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 22⟩, 22, 54491, 80000, [2411, 2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok99 : Entries u 54491 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard u 54491 80846 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
def ps102 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 24⟩, 24, 54491, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 24⟩, 24, 54491, 80000, [2413, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok102 : Entries u 54491 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 54491 83356 2 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps105 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 25⟩, 25, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 25⟩, 25, 54491, 80000, [2409, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok105 : Entries u 54491 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 54491 84611 2 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps108 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 27⟩, 27, 54491, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 27⟩, 27, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok108 : Entries u 54491 108 81 ps108 := by decide +kernel
theorem guard108 : ∀e∈es, Guard u 54491 87121 2 ps108 e := by decide +kernel
theorem go108 : u.Fit 108 := by decide +kernel
def ps111 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 29⟩, 29, 54491, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 29⟩, 29, 54491, 80000, [2412, 2484, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok111 : Entries u 54491 111 81 ps111 := by decide +kernel
theorem guard111 : ∀e∈es, Guard u 54491 89631 2 ps111 e := by decide +kernel
theorem go111 : u.Fit 111 := by decide +kernel
def ps114 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 31⟩, 31, 54491, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 31⟩, 31, 54491, 80000, [2413, 2489, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok114 : Entries u 54491 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 54491 92141 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps117 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 32⟩, 32, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 32⟩, 32, 54491, 80000, [2408, 2466, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok117 : Entries u 54491 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 54491 93396 2 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps120 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 34⟩, 34, 54491, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 34⟩, 34, 54491, 80000, [2409, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok120 : Entries u 54491 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 54491 95906 2 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps123 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 36⟩, 36, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 36⟩, 36, 54491, 80000, [2409, 2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok123 : Entries u 54491 123 81 ps123 := by decide +kernel
theorem guard123 : ∀e∈es, Guard u 54491 98416 2 ps123 e := by decide +kernel
theorem go123 : u.Fit 123 := by decide +kernel
def ps126 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 38⟩, 38, 54491, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 38⟩, 38, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok126 : Entries u 54491 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 54491 100926 2 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps129 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 40⟩, 40, 54491, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 40⟩, 40, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok129 : Entries u 54491 129 81 ps129 := by decide +kernel
theorem guard129 : ∀e∈es, Guard u 54491 103436 2 ps129 e := by decide +kernel
theorem go129 : u.Fit 129 := by decide +kernel
def ps132 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 42⟩, 42, 54491, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 42⟩, 42, 54491, 80000, [2410, 2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok132 : Entries u 54491 132 81 ps132 := by decide +kernel
theorem guard132 : ∀e∈es, Guard u 54491 105946 2 ps132 e := by decide +kernel
theorem go132 : u.Fit 132 := by decide +kernel
def ps135 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 44⟩, 44, 54491, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 44⟩, 44, 54491, 80000, [2409, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2616, 2619]⟩]
theorem ok135 : Entries u 54491 135 81 ps135 := by decide +kernel
theorem guard135 : ∀e∈es, Guard u 54491 108456 2 ps135 e := by decide +kernel
theorem go135 : u.Fit 135 := by decide +kernel
def ps138 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 46⟩, 46, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 46⟩, 46, 54491, 80000, [2409, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2602, 2619]⟩]
theorem ok138 : Entries u 54491 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 54491 110966 3 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps141 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 48⟩, 48, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 48⟩, 48, 54491, 80000, [2408, 2465, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2589, 2619]⟩]
theorem ok141 : Entries u 54491 141 81 ps141 := by decide +kernel
theorem guard141 : ∀e∈es, Guard u 54491 113476 3 ps141 e := by decide +kernel
theorem go141 : u.Fit 141 := by decide +kernel
def ps144 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 50⟩, 50, 54491, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 50⟩, 50, 54491, 80000, [2407, 2460, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2576, 2619]⟩]
theorem ok144 : Entries u 54491 144 81 ps144 := by decide +kernel
theorem guard144 : ∀e∈es, Guard u 54491 115986 3 ps144 e := by decide +kernel
theorem go144 : u.Fit 144 := by decide +kernel
def ps147 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 52⟩, 52, 36327, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 52⟩, 52, 54491, 80000, [2406, 2455, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2562, 2619]⟩]
theorem ok147 : Entries u 54491 147 81 ps147 := by decide +kernel
theorem guard147 : ∀e∈es, Guard u 54491 118496 3 ps147 e := by decide +kernel
theorem go147 : u.Fit 147 := by decide +kernel
def ps150 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 54⟩, 54, 36327, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 54⟩, 54, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2549, 2619]⟩]
theorem ok150 : Entries u 54491 150 81 ps150 := by decide +kernel
theorem guard150 : ∀e∈es, Guard u 54491 121006 3 ps150 e := by decide +kernel
theorem go150 : u.Fit 150 := by decide +kernel
def ps153 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 55⟩, 55, 30273, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 55⟩, 55, 54491, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2536, 2619]⟩]
theorem ok153 : Entries u 54491 153 81 ps153 := by decide +kernel
theorem guard153 : ∀e∈es, Guard u 54491 122261 3 ps153 e := by decide +kernel
theorem go153 : u.Fit 153 := by decide +kernel
def ps156 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 57⟩, 57, 36327, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 57⟩, 57, 54491, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2523, 2619]⟩]
theorem ok156 : Entries u 54491 156 81 ps156 := by decide +kernel
theorem guard156 : ∀e∈es, Guard u 54491 124771 3 ps156 e := by decide +kernel
theorem go156 : u.Fit 156 := by decide +kernel
def ps159 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 58⟩, 58, 28254, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 58⟩, 58, 36327, 80000, [2399, 2421, 2505, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2511, 2619]⟩]
theorem ok159 : Entries u 54491 159 81 ps159 := by decide +kernel
theorem guard159 : ∀e∈es, Guard u 54491 126026 3 ps159 e := by decide +kernel
theorem go159 : u.Fit 159 := by decide +kernel
def ps162 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 60⟩, 60, 30273, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 60⟩, 60, 36327, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2498, 2619]⟩]
theorem ok162 : Entries u 54491 162 81 ps162 := by decide +kernel
theorem guard162 : ∀e∈es, Guard u 54491 128536 3 ps162 e := by decide +kernel
theorem go162 : u.Fit 162 := by decide +kernel
def ps165 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 61⟩, 61, 28927, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 61⟩, 61, 36327, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2485, 2619]⟩]
theorem ok165 : Entries u 54491 165 81 ps165 := by decide +kernel
theorem guard165 : ∀e∈es, Guard u 54491 129791 3 ps165 e := by decide +kernel
theorem go165 : u.Fit 165 := by decide +kernel
def ps168 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 63⟩, 63, 30273, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 63⟩, 63, 36327, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2473, 2619]⟩]
theorem ok168 : Entries u 54491 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 54491 132301 3 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps171 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 65⟩, 65, 30273, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 65⟩, 65, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2461, 2619]⟩]
theorem ok171 : Entries u 54491 171 81 ps171 := by decide +kernel
theorem guard171 : ∀e∈es, Guard u 54491 134811 3 ps171 e := by decide +kernel
theorem go171 : u.Fit 171 := by decide +kernel
def ps174 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 67⟩, 67, 30273, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 67⟩, 67, 36327, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2448, 2619]⟩]
theorem ok174 : Entries u 54491 174 81 ps174 := by decide +kernel
theorem guard174 : ∀e∈es, Guard u 54491 137321 3 ps174 e := by decide +kernel
theorem go174 : u.Fit 174 := by decide +kernel
def ps177 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 69⟩, 69, 30273, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 69⟩, 69, 36327, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2436, 2602, 2619]⟩]
theorem ok177 : Entries u 54491 177 81 ps177 := by decide +kernel
theorem guard177 : ∀e∈es, Guard u 54491 139831 3 ps177 e := by decide +kernel
theorem go177 : u.Fit 177 := by decide +kernel
def ps180 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 71⟩, 71, 30273, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 71⟩, 71, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2424, 2543, 2619]⟩]
theorem ok180 : Entries u 54491 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 54491 142341 3 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 73⟩, 73, 30273, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 73⟩, 73, 36327, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2412, 2485, 2619]⟩]
theorem ok183 : Entries u 54491 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 54491 144851 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps186 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 75⟩, 75, 30273, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 75⟩, 75, 36327, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2400, 2427, 2530, 2619]⟩]
theorem ok186 : Entries u 54491 186 81 ps186 := by decide +kernel
theorem guard186 : ∀e∈es, Guard u 54491 147361 3 ps186 e := by decide +kernel
theorem go186 : u.Fit 186 := by decide +kernel
def ps189 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 77⟩, 77, 30273, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 77⟩, 77, 30273, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2619]⟩]
theorem ok189 : Entries u 54491 189 81 ps189 := by decide +kernel
theorem guard189 : ∀e∈es, Guard u 54491 149871 3 ps189 e := by decide +kernel
theorem go189 : u.Fit 189 := by decide +kernel
def ps192 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 80⟩, 80, 30273, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 80⟩, 80, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 8⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2577, 2619]⟩]
theorem ok192 : Entries u 54491 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 54491 153636 3 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps195 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 82⟩, 82, 30273, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 82⟩, 82, 30273, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2402, 2436, 2566, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 0⟩, 0, 54491, 80000, [2412, 2485, 2619]⟩]
theorem ok195 : Entries u 54491 195 81 ps195 := by decide +kernel
theorem guard195 : ∀e∈es, Guard u 54491 156146 3 ps195 e := by decide +kernel
theorem go195 : u.Fit 195 := by decide +kernel
def ps198 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 85⟩, 85, 30273, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 85⟩, 85, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 2⟩, 2, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 2⟩, 2, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2586, 2619]⟩]
theorem ok198 : Entries u 54491 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 54491 159911 3 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps201 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 87⟩, 87, 30273, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 87⟩, 87, 30273, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 8⟩, 8, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 8⟩, 8, 54491, 80000, [2404, 2445, 2602, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2570, 2619]⟩]
theorem ok201 : Entries u 54491 201 81 ps201 := by decide +kernel
theorem guard201 : ∀e∈es, Guard u 54491 162421 3 ps201 e := by decide +kernel
theorem go201 : u.Fit 201 := by decide +kernel
def ps204 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 90⟩, 90, 30945, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 90⟩, 90, 36327, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 15⟩, 15, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 15⟩, 15, 54491, 80000, [2405, 2450, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2555, 2619]⟩]
theorem ok204 : Entries u 54491 204 81 ps204 := by decide +kernel
theorem guard204 : ∀e∈es, Guard u 54491 166186 4 ps204 e := by decide +kernel
theorem go204 : u.Fit 204 := by decide +kernel
def ps207 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 93⟩, 93, 30273, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 93⟩, 93, 36327, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 21⟩, 21, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 21⟩, 21, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2540, 2619]⟩]
theorem ok207 : Entries u 54491 207 81 ps207 := by decide +kernel
theorem guard207 : ∀e∈es, Guard u 54491 169951 4 ps207 e := by decide +kernel
theorem go207 : u.Fit 207 := by decide +kernel
def ps210 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 97⟩, 97, 30273, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 97⟩, 97, 36327, 80000, [2399, 2421, 2505, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 28⟩, 28, 54491, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 28⟩, 28, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2525, 2619]⟩]
theorem ok210 : Entries u 54491 210 81 ps210 := by decide +kernel
theorem guard210 : ∀e∈es, Guard u 54491 174971 4 ps210 e := by decide +kernel
theorem go210 : u.Fit 210 := by decide +kernel
def ps213 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 100⟩, 100, 30273, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 100⟩, 100, 36327, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 35⟩, 35, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 35⟩, 35, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2511, 2619]⟩]
theorem ok213 : Entries u 54491 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 54491 178736 4 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps216 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 103⟩, 103, 30273, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 103⟩, 103, 36327, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 41⟩, 41, 54491, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 41⟩, 41, 54491, 80000, [2403, 2441, 2585, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2496, 2619]⟩]
theorem ok216 : Entries u 54491 216 81 ps216 := by decide +kernel
theorem guard216 : ∀e∈es, Guard u 54491 182501 4 ps216 e := by decide +kernel
theorem go216 : u.Fit 216 := by decide +kernel
def ps219 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 107⟩, 107, 30273, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 107⟩, 107, 36327, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 48⟩, 48, 54491, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 48⟩, 48, 54491, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2482, 2619]⟩]
theorem ok219 : Entries u 54491 219 81 ps219 := by decide +kernel
theorem guard219 : ∀e∈es, Guard u 54491 187521 4 ps219 e := by decide +kernel
theorem go219 : u.Fit 219 := by decide +kernel
def ps222 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 111⟩, 111, 30273, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 111⟩, 111, 36327, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 56⟩, 56, 54491, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 56⟩, 56, 54491, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2468, 2619]⟩]
theorem ok222 : Entries u 54491 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 54491 192541 4 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
def ps225 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 115⟩, 115, 34309, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 115⟩, 115, 36327, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 63⟩, 63, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 63⟩, 63, 54491, 80000, [2403, 2441, 2586, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2454, 2619]⟩]
theorem ok225 : Entries u 54491 225 81 ps225 := by decide +kernel
theorem guard225 : ∀e∈es, Guard u 54491 197561 4 ps225 e := by decide +kernel
theorem go225 : u.Fit 225 := by decide +kernel
def ps228 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 119⟩, 119, 34309, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 119⟩, 119, 36327, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 70⟩, 70, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 70⟩, 70, 54491, 80000, [2402, 2436, 2566, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2440, 2619]⟩]
theorem ok228 : Entries u 54491 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 54491 202581 4 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
def ps231 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 124⟩, 124, 36327, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 124⟩, 124, 36327, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 78⟩, 78, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 78⟩, 78, 54491, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2426, 2553, 2619]⟩]
theorem ok231 : Entries u 54491 231 81 ps231 := by decide +kernel
theorem guard231 : ∀e∈es, Guard u 54491 208856 4 ps231 e := by decide +kernel
theorem go231 : u.Fit 231 := by decide +kernel
def ps234 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 129⟩, 129, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 129⟩, 129, 36327, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 86⟩, 86, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 86⟩, 86, 54491, 80000, [2403, 2441, 2585, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2413, 2489, 2619]⟩]
theorem ok234 : Entries u 54491 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 54491 215657 4 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
def ps237 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 134⟩, 134, 36327, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 134⟩, 134, 36327, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 94⟩, 94, 54491, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 94⟩, 94, 54491, 80000, [2403, 2441, 2585, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2399, 2422, 2509, 2619]⟩]
theorem ok237 : Entries u 54491 237 81 ps237 := by decide +kernel
theorem guard237 : ∀e∈es, Guard u 54491 225697 5 ps237 e := by decide +kernel
theorem go237 : u.Fit 237 := by decide +kernel
def ps240 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 139⟩, 139, 36327, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 139⟩, 139, 36327, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 102⟩, 102, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 102⟩, 102, 54491, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2566, 2619]⟩]
theorem ok240 : Entries u 54491 240 81 ps240 := by decide +kernel
theorem guard240 : ∀e∈es, Guard u 54491 235737 5 ps240 e := by decide +kernel
theorem go240 : u.Fit 240 := by decide +kernel
def ps243 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 145⟩, 145, 36327, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 145⟩, 145, 36327, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 110⟩, 110, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 110⟩, 110, 54491, 80000, [2402, 2436, 2565, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 0⟩, 0, 54491, 80000, [2406, 2456, 2619]⟩]
theorem ok243 : Entries u 54491 243 81 ps243 := by decide +kernel
theorem guard243 : ∀e∈es, Guard u 54491 245777 5 ps243 e := by decide +kernel
theorem go243 : u.Fit 243 := by decide +kernel
def ps246 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 151⟩, 151, 36327, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 151⟩, 151, 36327, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 118⟩, 118, 54491, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 118⟩, 118, 54491, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 9⟩, 9, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 9⟩, 9, 54491, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2482, 2619]⟩]
theorem ok246 : Entries u 54491 246 81 ps246 := by decide +kernel
theorem guard246 : ∀e∈es, Guard u 54491 255817 5 ps246 e := by decide +kernel
theorem go246 : u.Fit 246 := by decide +kernel
def ps249 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 157⟩, 157, 37448, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 157⟩, 157, 36327, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 127⟩, 127, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 127⟩, 127, 54491, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 23⟩, 23, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 23⟩, 23, 54491, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2467, 2619]⟩]
theorem ok249 : Entries u 54491 249 81 ps249 := by decide +kernel
theorem guard249 : ∀e∈es, Guard u 54491 267112 5 ps249 e := by decide +kernel
theorem go249 : u.Fit 249 := by decide +kernel
def ps252 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 164⟩, 164, 38345, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 164⟩, 164, 36327, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 136⟩, 136, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 136⟩, 136, 54491, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 38⟩, 38, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 38⟩, 38, 54491, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2452, 2619]⟩]
theorem ok252 : Entries u 54491 252 81 ps252 := by decide +kernel
theorem guard252 : ∀e∈es, Guard u 54491 278407 6 ps252 e := by decide +kernel
theorem go252 : u.Fit 252 := by decide +kernel
def ps255 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 172⟩, 172, 38345, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 172⟩, 172, 36327, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 145⟩, 145, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 145⟩, 145, 54491, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 53⟩, 53, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 53⟩, 53, 54491, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2437, 2607, 2619]⟩]
theorem ok255 : Entries u 54491 255 81 ps255 := by decide +kernel
theorem guard255 : ∀e∈es, Guard u 54491 289702 6 ps255 e := by decide +kernel
theorem go255 : u.Fit 255 := by decide +kernel
def ps258 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 180⟩, 180, 42382, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 180⟩, 180, 36327, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 154⟩, 154, 54491, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 154⟩, 154, 54491, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 68⟩, 68, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 68⟩, 68, 54491, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2422, 2534, 2619]⟩]
theorem ok258 : Entries u 54491 258 81 ps258 := by decide +kernel
theorem guard258 : ∀e∈es, Guard u 54491 300997 6 ps258 e := by decide +kernel
theorem go258 : u.Fit 258 := by decide +kernel
def ps261 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 188⟩, 188, 41933, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 188⟩, 188, 36327, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 163⟩, 163, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 163⟩, 163, 54491, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 3, 84⟩, 84, 54491, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 3, 84⟩, 84, 54491, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 54491, 80000, [2408, 2465, 2619]⟩]
theorem ok261 : Entries u 54491 261 81 ps261 := by decide +kernel
theorem guard261 : ∀e∈es, Guard u 54491 312292 6 ps261 e := by decide +kernel
theorem go261 : u.Fit 261 := by decide +kernel
end AX2

end Layer89
end
end

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
namespace AX3
abbrev u : Bank := ⟨bankAt 4 160000,80000⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def ps84 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 11⟩, 11, 42442, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 11⟩, 11, 42442, 80000, [2406, 2455, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 11⟩, 11, 42442, 80000, [2481, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok84 : Entries u 42442 84 81 ps84 := by decide +kernel
theorem guard84 : ∀e∈es, Guard u 42442 54992 2 ps84 e := by decide +kernel
theorem go84 : u.Fit 84 := by decide +kernel
def ps87 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 12⟩, 12, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 12⟩, 12, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 12⟩, 12, 42442, 80000, [2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok87 : Entries u 42442 87 81 ps87 := by decide +kernel
theorem guard87 : ∀e∈es, Guard u 42442 56247 2 ps87 e := by decide +kernel
theorem go87 : u.Fit 87 := by decide +kernel
def ps90 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 14⟩, 14, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 14⟩, 14, 42442, 80000, [2410, 2475, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 14⟩, 14, 42442, 80000, [2485, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok90 : Entries u 42442 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 42442 58757 2 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps93 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 15⟩, 15, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 15⟩, 15, 42442, 80000, [2408, 2465, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 15⟩, 15, 42442, 80000, [2483, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok93 : Entries u 42442 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 42442 60012 2 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps96 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 16⟩, 16, 42442, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 16⟩, 16, 42442, 80000, [2406, 2456, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 16⟩, 16, 42442, 80000, [2481, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok96 : Entries u 42442 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 42442 61267 2 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps99 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 17⟩, 17, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 17⟩, 17, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 17⟩, 17, 42442, 80000, [2479, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok99 : Entries u 42442 99 81 ps99 := by decide +kernel
theorem guard99 : ∀e∈es, Guard u 42442 62522 2 ps99 e := by decide +kernel
theorem go99 : u.Fit 99 := by decide +kernel
def ps102 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 19⟩, 19, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 19⟩, 19, 42442, 80000, [2409, 2470, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 19⟩, 19, 42442, 80000, [2483, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok102 : Entries u 42442 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 42442 65032 2 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps105 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 20⟩, 20, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 20⟩, 20, 42442, 80000, [2406, 2456, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 20⟩, 20, 42442, 80000, [2481, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok105 : Entries u 42442 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 42442 66287 2 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps108 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 21⟩, 21, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 21⟩, 21, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 21⟩, 21, 42442, 80000, [2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok108 : Entries u 42442 108 81 ps108 := by decide +kernel
theorem guard108 : ∀e∈es, Guard u 42442 67542 2 ps108 e := by decide +kernel
theorem go108 : u.Fit 108 := by decide +kernel
def ps111 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 23⟩, 23, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 23⟩, 23, 42442, 80000, [2408, 2465, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 23⟩, 23, 42442, 80000, [2481, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok111 : Entries u 42442 111 81 ps111 := by decide +kernel
theorem guard111 : ∀e∈es, Guard u 42442 70052 2 ps111 e := by decide +kernel
theorem go111 : u.Fit 111 := by decide +kernel
def ps114 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 24⟩, 24, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 24⟩, 24, 42442, 80000, [2405, 2451, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 24⟩, 24, 42442, 80000, [2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok114 : Entries u 42442 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 42442 71307 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps117 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 26⟩, 26, 42442, 80000, [2399, 2421, 2505, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 26⟩, 26, 42442, 80000, [2408, 2465, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 26⟩, 26, 42442, 80000, [2481, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2615, 2619]⟩]
theorem ok117 : Entries u 42442 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 42442 73817 2 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps120 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 27⟩, 27, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 27⟩, 27, 42442, 80000, [2405, 2451, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 27⟩, 27, 42442, 80000, [2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2601, 2619]⟩]
theorem ok120 : Entries u 42442 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 42442 75072 2 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps123 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 29⟩, 29, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 29⟩, 29, 42442, 80000, [2408, 2465, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 29⟩, 29, 42442, 80000, [2479, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2588, 2619]⟩]
theorem ok123 : Entries u 42442 123 81 ps123 := by decide +kernel
theorem guard123 : ∀e∈es, Guard u 42442 77582 2 ps123 e := by decide +kernel
theorem go123 : u.Fit 123 := by decide +kernel
def ps126 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 30⟩, 30, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 30⟩, 30, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 30⟩, 30, 42442, 80000, [2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2575, 2619]⟩]
theorem ok126 : Entries u 42442 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 42442 78837 2 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps129 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 32⟩, 32, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 32⟩, 32, 42442, 80000, [2406, 2456, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 32⟩, 32, 42442, 80000, [2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2562, 2619]⟩]
theorem ok129 : Entries u 42442 129 81 ps129 := by decide +kernel
theorem guard129 : ∀e∈es, Guard u 42442 81347 2 ps129 e := by decide +kernel
theorem go129 : u.Fit 129 := by decide +kernel
def ps132 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 34⟩, 34, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 34⟩, 34, 42442, 80000, [2408, 2466, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 34⟩, 34, 42442, 80000, [2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2549, 2619]⟩]
theorem ok132 : Entries u 42442 132 81 ps132 := by decide +kernel
theorem guard132 : ∀e∈es, Guard u 42442 83857 2 ps132 e := by decide +kernel
theorem go132 : u.Fit 132 := by decide +kernel
def ps135 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 35⟩, 35, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 35⟩, 35, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 35⟩, 35, 42442, 80000, [2474, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2536, 2619]⟩]
theorem ok135 : Entries u 42442 135 81 ps135 := by decide +kernel
theorem guard135 : ∀e∈es, Guard u 42442 85112 3 ps135 e := by decide +kernel
theorem go135 : u.Fit 135 := by decide +kernel
def ps138 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 37⟩, 37, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 37⟩, 37, 42442, 80000, [2406, 2455, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 37⟩, 37, 42442, 80000, [2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2523, 2619]⟩]
theorem ok138 : Entries u 42442 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 42442 87622 3 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps141 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 39⟩, 39, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 39⟩, 39, 42442, 80000, [2407, 2460, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 39⟩, 39, 42442, 80000, [2475, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2510, 2619]⟩]
theorem ok141 : Entries u 42442 141 81 ps141 := by decide +kernel
theorem guard141 : ∀e∈es, Guard u 42442 90132 3 ps141 e := by decide +kernel
theorem go141 : u.Fit 141 := by decide +kernel
def ps144 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 40⟩, 40, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 40⟩, 40, 42442, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 40⟩, 40, 42442, 80000, [2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2498, 2619]⟩]
theorem ok144 : Entries u 42442 144 81 ps144 := by decide +kernel
theorem guard144 : ∀e∈es, Guard u 42442 91387 3 ps144 e := by decide +kernel
theorem go144 : u.Fit 144 := by decide +kernel
def ps147 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 42⟩, 42, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 42⟩, 42, 42442, 80000, [2403, 2441, 2586, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 42⟩, 42, 42442, 80000, [2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2485, 2619]⟩]
theorem ok147 : Entries u 42442 147 81 ps147 := by decide +kernel
theorem guard147 : ∀e∈es, Guard u 42442 93897 3 ps147 e := by decide +kernel
theorem go147 : u.Fit 147 := by decide +kernel
def ps150 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 44⟩, 44, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 44⟩, 44, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 44⟩, 44, 42442, 80000, [2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2473, 2619]⟩]
theorem ok150 : Entries u 42442 150 81 ps150 := by decide +kernel
theorem guard150 : ∀e∈es, Guard u 42442 96407 3 ps150 e := by decide +kernel
theorem go150 : u.Fit 150 := by decide +kernel
def ps153 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 46⟩, 46, 42442, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 46⟩, 46, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 46⟩, 46, 42442, 80000, [2470, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2461, 2619]⟩]
theorem ok153 : Entries u 42442 153 81 ps153 := by decide +kernel
theorem guard153 : ∀e∈es, Guard u 42442 98917 3 ps153 e := by decide +kernel
theorem go153 : u.Fit 153 := by decide +kernel
def ps156 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 48⟩, 48, 42442, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 48⟩, 48, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 48⟩, 48, 42442, 80000, [2469, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2449, 2619]⟩]
theorem ok156 : Entries u 42442 156 81 ps156 := by decide +kernel
theorem guard156 : ∀e∈es, Guard u 42442 101427 3 ps156 e := by decide +kernel
theorem go156 : u.Fit 156 := by decide +kernel
def ps159 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 50⟩, 50, 42442, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 50⟩, 50, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 50⟩, 50, 42442, 80000, [2468, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2437, 2607, 2619]⟩]
theorem ok159 : Entries u 42442 159 81 ps159 := by decide +kernel
theorem guard159 : ∀e∈es, Guard u 42442 103937 3 ps159 e := by decide +kernel
theorem go159 : u.Fit 159 := by decide +kernel
def ps162 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 52⟩, 52, 42442, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 52⟩, 52, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 52⟩, 52, 42442, 80000, [2467, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2425, 2548, 2619]⟩]
theorem ok162 : Entries u 42442 162 81 ps162 := by decide +kernel
theorem guard162 : ∀e∈es, Guard u 42442 106447 3 ps162 e := by decide +kernel
theorem go162 : u.Fit 162 := by decide +kernel
def ps165 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 54⟩, 54, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 54⟩, 54, 42442, 80000, [2403, 2442, 2590, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 54⟩, 54, 42442, 80000, [2466, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2413, 2489, 2619]⟩]
theorem ok165 : Entries u 42442 165 81 ps165 := by decide +kernel
theorem guard165 : ∀e∈es, Guard u 42442 108957 3 ps165 e := by decide +kernel
theorem go165 : u.Fit 165 := by decide +kernel
def ps168 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 56⟩, 56, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 56⟩, 56, 42442, 80000, [2403, 2441, 2585, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 56⟩, 56, 42442, 80000, [2464, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2401, 2432, 2550, 2619]⟩]
theorem ok168 : Entries u 42442 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 42442 111467 3 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps171 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 58⟩, 58, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 58⟩, 58, 42442, 80000, [2402, 2436, 2565, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 58⟩, 58, 42442, 80000, [2462, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2410, 2475, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok171 : Entries u 42442 171 81 ps171 := by decide +kernel
theorem guard171 : ∀e∈es, Guard u 42442 113977 3 ps171 e := by decide +kernel
theorem go171 : u.Fit 171 := by decide +kernel
def ps174 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 61⟩, 61, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 61⟩, 61, 42442, 80000, [2406, 2455, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 61⟩, 61, 42442, 80000, [2465, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2619]⟩]
theorem ok174 : Entries u 42442 174 81 ps174 := by decide +kernel
theorem guard174 : ∀e∈es, Guard u 42442 117742 3 ps174 e := by decide +kernel
theorem go174 : u.Fit 174 := by decide +kernel
def ps177 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 63⟩, 63, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 63⟩, 63, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 63⟩, 63, 42442, 80000, [2462, 2619]⟩, ⟨⟨2, 1, 14⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2558, 2619]⟩]
theorem ok177 : Entries u 42442 177 81 ps177 := by decide +kernel
theorem guard177 : ∀e∈es, Guard u 42442 120252 3 ps177 e := by decide +kernel
theorem go177 : u.Fit 177 := by decide +kernel
def ps180 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 65⟩, 65, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 65⟩, 65, 42442, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 65⟩, 65, 42442, 80000, [2460, 2619]⟩, ⟨⟨2, 1, 19⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2401, 2431, 2546, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2495, 2619]⟩]
theorem ok180 : Entries u 42442 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 42442 122762 3 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps183 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 67⟩, 67, 28295, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 67⟩, 67, 42442, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 67⟩, 67, 42442, 80000, [2457, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2405, 2451, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2435, 2597, 2619]⟩]
theorem ok183 : Entries u 42442 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 42442 125272 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps186 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 69⟩, 69, 28295, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 69⟩, 69, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 69⟩, 69, 42442, 80000, [2454, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2424, 2543, 2619]⟩]
theorem ok186 : Entries u 42442 186 81 ps186 := by decide +kernel
theorem guard186 : ∀e∈es, Guard u 42442 127782 4 ps186 e := by decide +kernel
theorem go186 : u.Fit 186 := by decide +kernel
def ps189 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 71⟩, 71, 28295, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 71⟩, 71, 42442, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 71⟩, 71, 42442, 80000, [2451, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2403, 2442, 2590, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 0⟩, 0, 42442, 80000, [2510, 2619]⟩]
theorem ok189 : Entries u 42442 189 81 ps189 := by decide +kernel
theorem guard189 : ∀e∈es, Guard u 42442 130292 4 ps189 e := by decide +kernel
theorem go189 : u.Fit 189 := by decide +kernel
def ps192 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 73⟩, 73, 33010, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 73⟩, 73, 28295, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 73⟩, 73, 42442, 80000, [2447, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 1⟩, 1, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 1⟩, 1, 42442, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 1⟩, 1, 42442, 80000, [2451, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2536, 2619]⟩]
theorem ok192 : Entries u 42442 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 42442 132802 4 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps195 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 76⟩, 76, 28295, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 76⟩, 76, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 76⟩, 76, 42442, 80000, [2448, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 6⟩, 6, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 6⟩, 6, 42442, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 6⟩, 6, 42442, 80000, [2450, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2522, 2619]⟩]
theorem ok195 : Entries u 42442 195 81 ps195 := by decide +kernel
theorem guard195 : ∀e∈es, Guard u 42442 136567 4 ps195 e := by decide +kernel
theorem go195 : u.Fit 195 := by decide +kernel
def ps198 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 78⟩, 78, 33010, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 78⟩, 78, 28295, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 78⟩, 78, 42442, 80000, [2444, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 11⟩, 11, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 11⟩, 11, 42442, 80000, [2401, 2431, 2545, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 11⟩, 11, 42442, 80000, [2449, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2507, 2619]⟩]
theorem ok198 : Entries u 42442 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 42442 139077 4 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps201 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 81⟩, 81, 28295, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 81⟩, 81, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 81⟩, 81, 42442, 80000, [2444, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 16⟩, 16, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 16⟩, 16, 42442, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 16⟩, 16, 42442, 80000, [2448, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2493, 2619]⟩]
theorem ok201 : Entries u 42442 201 81 ps201 := by decide +kernel
theorem guard201 : ∀e∈es, Guard u 42442 142842 4 ps201 e := by decide +kernel
theorem go201 : u.Fit 201 := by decide +kernel
def ps204 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 83⟩, 83, 33010, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 83⟩, 83, 28295, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 83⟩, 83, 42442, 80000, [2439, 2617, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 22⟩, 22, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 22⟩, 22, 42442, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 22⟩, 22, 42442, 80000, [2448, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2479, 2619]⟩]
theorem ok204 : Entries u 42442 204 81 ps204 := by decide +kernel
theorem guard204 : ∀e∈es, Guard u 42442 145352 4 ps204 e := by decide +kernel
theorem go204 : u.Fit 204 := by decide +kernel
def ps207 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 86⟩, 86, 33010, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 86⟩, 86, 28295, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 86⟩, 86, 42442, 80000, [2439, 2617, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 27⟩, 27, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 27⟩, 27, 42442, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 27⟩, 27, 42442, 80000, [2447, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2465, 2619]⟩]
theorem ok207 : Entries u 42442 207 81 ps207 := by decide +kernel
theorem guard207 : ∀e∈es, Guard u 42442 149117 4 ps207 e := by decide +kernel
theorem go207 : u.Fit 207 := by decide +kernel
def ps210 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 89⟩, 89, 33010, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 89⟩, 89, 33010, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 89⟩, 89, 42442, 80000, [2438, 2612, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 33⟩, 33, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 33⟩, 33, 42442, 80000, [2401, 2432, 2550, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 33⟩, 33, 42442, 80000, [2447, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2451, 2619]⟩]
theorem ok210 : Entries u 42442 210 81 ps210 := by decide +kernel
theorem guard210 : ∀e∈es, Guard u 42442 152882 4 ps210 e := by decide +kernel
theorem go210 : u.Fit 210 := by decide +kernel
def ps213 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 92⟩, 92, 33010, 80000, [2395, 2402, 2429, 2532, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 92⟩, 92, 33010, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 92⟩, 92, 42442, 80000, [2436, 2602, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 38⟩, 38, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 38⟩, 38, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 38⟩, 38, 42442, 80000, [2444, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2437, 2607, 2619]⟩]
theorem ok213 : Entries u 42442 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 42442 156647 4 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps216 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 95⟩, 95, 33010, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 95⟩, 95, 33010, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 95⟩, 95, 42442, 80000, [2434, 2592, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 44⟩, 44, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 44⟩, 44, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 44⟩, 44, 42442, 80000, [2444, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2423, 2538, 2619]⟩]
theorem ok216 : Entries u 42442 216 81 ps216 := by decide +kernel
theorem guard216 : ∀e∈es, Guard u 42442 160412 4 ps216 e := by decide +kernel
theorem go216 : u.Fit 216 := by decide +kernel
def ps219 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 99⟩, 99, 33010, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 99⟩, 99, 33010, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 99⟩, 99, 42442, 80000, [2435, 2597, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 50⟩, 50, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 50⟩, 50, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 50⟩, 50, 42442, 80000, [2443, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2410, 2475, 2619]⟩]
theorem ok219 : Entries u 42442 219 81 ps219 := by decide +kernel
theorem guard219 : ∀e∈es, Guard u 42442 165432 4 ps219 e := by decide +kernel
theorem go219 : u.Fit 219 := by decide +kernel
def ps222 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 102⟩, 102, 34058, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 102⟩, 102, 33010, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 102⟩, 102, 42442, 80000, [2432, 2583, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 56⟩, 56, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 56⟩, 56, 42442, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 56⟩, 56, 42442, 80000, [2441, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2396, 2408, 2453, 2619]⟩]
theorem ok222 : Entries u 42442 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 42442 169197 4 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
def ps225 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 106⟩, 106, 33010, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 106⟩, 106, 33010, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 106⟩, 106, 42442, 80000, [2432, 2582, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 63⟩, 63, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 63⟩, 63, 42442, 80000, [2401, 2431, 2546, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 63⟩, 63, 42442, 80000, [2442, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2558, 2619]⟩]
theorem ok225 : Entries u 42442 225 81 ps225 := by decide +kernel
theorem guard225 : ∀e∈es, Guard u 42442 174217 5 ps225 e := by decide +kernel
theorem go225 : u.Fit 225 := by decide +kernel
def ps228 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 110⟩, 110, 36154, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 110⟩, 110, 33010, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 110⟩, 110, 42442, 80000, [2431, 2578, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 69⟩, 69, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 69⟩, 69, 42442, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 69⟩, 69, 42442, 80000, [2440, 2619]⟩, ⟨⟨2, 1, 14⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2507, 2619]⟩]
theorem ok228 : Entries u 42442 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 42442 179237 5 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
def ps231 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 115⟩, 115, 33010, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 115⟩, 115, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 115⟩, 115, 42442, 80000, [2433, 2587, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 75⟩, 75, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 75⟩, 75, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 75⟩, 75, 42442, 80000, [2438, 2612, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2402, 2436, 2565, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2423, 2538, 2619]⟩]
theorem ok231 : Entries u 42442 231 81 ps231 := by decide +kernel
theorem guard231 : ∀e∈es, Guard u 42442 185512 5 ps231 e := by decide +kernel
theorem go231 : u.Fit 231 := by decide +kernel
def ps234 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 120⟩, 120, 33010, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 120⟩, 120, 36154, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 120⟩, 120, 42442, 80000, [2470, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 82⟩, 82, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 82⟩, 82, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 82⟩, 82, 42442, 80000, [2437, 2607, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2404, 2446, 2606, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 3, 0⟩, 0, 42442, 80000, [2480, 2619]⟩]
theorem ok234 : Entries u 42442 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 42442 191787 5 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
def ps237 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 124⟩, 124, 36154, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 124⟩, 124, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 124⟩, 124, 42442, 80000, [2431, 2577, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 89⟩, 89, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 89⟩, 89, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 89⟩, 89, 42442, 80000, [2436, 2603, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 3⟩, 3, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 3⟩, 3, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 3⟩, 3, 42442, 80000, [2434, 2592, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2453, 2619]⟩]
theorem ok237 : Entries u 42442 237 81 ps237 := by decide +kernel
theorem guard237 : ∀e∈es, Guard u 42442 196807 5 ps237 e := by decide +kernel
theorem go237 : u.Fit 237 := by decide +kernel
def ps240 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 129⟩, 129, 36154, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 129⟩, 129, 42442, 80000, [2396, 2407, 2449, 2609, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 129⟩, 129, 42442, 80000, [2430, 2573, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 96⟩, 96, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 96⟩, 96, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 96⟩, 96, 42442, 80000, [2435, 2597, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 14⟩, 14, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 14⟩, 14, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 14⟩, 14, 42442, 80000, [2433, 2587, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2439, 2617, 2619]⟩]
theorem ok240 : Entries u 42442 240 81 ps240 := by decide +kernel
theorem guard240 : ∀e∈es, Guard u 42442 204109 5 ps240 e := by decide +kernel
theorem go240 : u.Fit 240 := by decide +kernel
def ps243 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 134⟩, 134, 36154, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 134⟩, 134, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 134⟩, 134, 42442, 80000, [2429, 2567, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 103⟩, 103, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 103⟩, 103, 42442, 80000, [2400, 2426, 2525, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 103⟩, 103, 42442, 80000, [2434, 2592, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 26⟩, 26, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 26⟩, 26, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 26⟩, 26, 42442, 80000, [2432, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2424, 2543, 2619]⟩]
theorem ok243 : Entries u 42442 243 81 ps243 := by decide +kernel
theorem guard243 : ∀e∈es, Guard u 42442 212894 6 ps243 e := by decide +kernel
theorem go243 : u.Fit 243 := by decide +kernel
def ps246 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 140⟩, 140, 36154, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 140⟩, 140, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 140⟩, 140, 42442, 80000, [2429, 2567, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 110⟩, 110, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 110⟩, 110, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 110⟩, 110, 42442, 80000, [2432, 2583, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 38⟩, 38, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 38⟩, 38, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 38⟩, 38, 42442, 80000, [2431, 2577, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2410, 2475, 2619]⟩]
theorem ok246 : Entries u 42442 246 81 ps246 := by decide +kernel
theorem guard246 : ∀e∈es, Guard u 42442 221679 6 ps246 e := by decide +kernel
theorem go246 : u.Fit 246 := by decide +kernel
def ps249 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 147⟩, 147, 42442, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 147⟩, 147, 42442, 80000, [2399, 2422, 2510, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 147⟩, 147, 42442, 80000, [2430, 2572, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 117⟩, 117, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 117⟩, 117, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 117⟩, 117, 42442, 80000, [2430, 2573, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 51⟩, 51, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 51⟩, 51, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 51⟩, 51, 42442, 80000, [2430, 2573, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩]
theorem ok249 : Entries u 42442 249 81 ps249 := by decide +kernel
theorem guard249 : ∀e∈es, Guard u 42442 230464 6 ps249 e := by decide +kernel
theorem go249 : u.Fit 249 := by decide +kernel
def ps252 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 152⟩, 152, 38250, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 152⟩, 152, 42442, 80000, [2396, 2408, 2453, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 152⟩, 152, 42442, 80000, [2426, 2553, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 125⟩, 125, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 125⟩, 125, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 125⟩, 125, 42442, 80000, [2429, 2568, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 63⟩, 63, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 63⟩, 63, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 63⟩, 63, 42442, 80000, [2429, 2567, 2619]⟩, ⟨⟨2, 1, 14⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2400, 2427, 2530, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2487, 2619]⟩]
theorem ok252 : Entries u 42442 252 81 ps252 := by decide +kernel
theorem guard252 : ∀e∈es, Guard u 42442 240504 6 ps252 e := by decide +kernel
theorem go252 : u.Fit 252 := by decide +kernel
def ps255 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 160⟩, 160, 42442, 80000, [2396, 2407, 2449, 2608, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 160⟩, 160, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 160⟩, 160, 42442, 80000, [2427, 2558, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 133⟩, 133, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 133⟩, 133, 42442, 80000, [2399, 2422, 2509, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 133⟩, 133, 42442, 80000, [2428, 2563, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 76⟩, 76, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 76⟩, 76, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 76⟩, 76, 42442, 80000, [2428, 2562, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2402, 2437, 2570, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2419, 2519, 2619]⟩]
theorem ok255 : Entries u 42442 255 81 ps255 := by decide +kernel
theorem guard255 : ∀e∈es, Guard u 42442 250544 6 ps255 e := by decide +kernel
theorem go255 : u.Fit 255 := by decide +kernel
def ps258 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 167⟩, 167, 42442, 80000, [2395, 2403, 2433, 2547, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 167⟩, 167, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 167⟩, 167, 42442, 80000, [2425, 2548, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 141⟩, 141, 42442, 80000, [2395, 2402, 2429, 2531, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 141⟩, 141, 42442, 80000, [2398, 2417, 2490, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 141⟩, 141, 42442, 80000, [2427, 2557, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 89⟩, 89, 42442, 80000, [2394, 2398, 2413, 2470, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 89⟩, 89, 42442, 80000, [2398, 2417, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 89⟩, 89, 42442, 80000, [2426, 2553, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2400, 2427, 2529, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 4, 0⟩, 0, 42442, 80000, [2458, 2619]⟩]
theorem ok258 : Entries u 42442 258 81 ps258 := by decide +kernel
theorem guard258 : ∀e∈es, Guard u 42442 260584 7 ps258 e := by decide +kernel
theorem go258 : u.Fit 258 := by decide +kernel
def ps261 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 174⟩, 174, 41199, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨1, 1, 174⟩, 174, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨1, 1, 174⟩, 174, 42442, 80000, [2423, 2538, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 149⟩, 149, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 2, 149⟩, 149, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 2, 149⟩, 149, 42442, 80000, [2424, 2543, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 102⟩, 102, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨3, 3, 102⟩, 102, 42442, 80000, [2397, 2412, 2469, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 102⟩, 102, 42442, 80000, [2425, 2548, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 4, 11⟩, 11, 42442, 80000, [2394, 2397, 2409, 2454, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 4, 11⟩, 11, 42442, 80000, [2397, 2413, 2473, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 4, 11⟩, 11, 42442, 80000, [2424, 2543, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 5, 0⟩, 0, 42442, 80000, [2417, 2509, 2619]⟩]
theorem ok261 : Entries u 42442 261 81 ps261 := by decide +kernel
theorem guard261 : ∀e∈es, Guard u 42442 270624 7 ps261 e := by decide +kernel
theorem go261 : u.Fit 261 := by decide +kernel
end AX3

end Layer89
end
end

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace AX0
theorem result : AxLedger u 80000 81 es 243 {bankwideFree25.shape with U:=21346} 3600 := by
  refine ⟨⟨10000000000, 123456791, [⟨84, 119047620, 168785⟩, ⟨87, 114942529, 173805⟩, ⟨90, 111111112, 178825⟩, ⟨93, 107526882, 182590⟩, ⟨96, 104166667, 187610⟩, ⟨99, 101010102, 192630⟩, ⟨102, 98039216, 197650⟩, ⟨105, 95238096, 202670⟩, ⟨108, 92592593, 206435⟩, ⟨111, 90090091, 207690⟩, ⟨114, 87719299, 208945⟩, ⟨117, 85470086, 211455⟩, ⟨120, 83333334, 212710⟩, ⟨123, 81300814, 213965⟩, ⟨126, 79365080, 215220⟩, ⟨129, 77519380, 216475⟩, ⟨132, 75757576, 217730⟩, ⟨135, 74074075, 220240⟩, ⟨138, 72463769, 221495⟩, ⟨141, 70921986, 225260⟩, ⟨144, 69444445, 225260⟩, ⟨147, 68027211, 226515⟩, ⟨150, 66666667, 229025⟩, ⟨153, 65359478, 230280⟩, ⟨156, 64102565, 234045⟩, ⟨159, 62893082, 236555⟩, ⟨162, 61728396, 236555⟩, ⟨165, 60606061, 239065⟩, ⟨168, 59523810, 242830⟩, ⟨171, 58479533, 244085⟩, ⟨174, 57471265, 246595⟩, ⟨177, 56497176, 249105⟩, ⟨180, 55555556, 251615⟩, ⟨183, 54644809, 255060⟩, ⟨186, 53763441, 266355⟩, ⟨189, 52910053, 276395⟩, ⟨192, 52083334, 287690⟩, ⟨195, 51282052, 298985⟩, ⟨198, 50505051, 310280⟩, ⟨201, 49751244, 320320⟩, ⟨204, 49019608, 331615⟩, ⟨207, 48309179, 342910⟩, ⟨210, 47619048, 349185⟩, ⟨213, 46948357, 352950⟩, ⟨216, 46296297, 357970⟩, ⟨219, 45662101, 362990⟩, ⟨222, 45045046, 368010⟩, ⟨225, 44444445, 373030⟩, ⟨228, 43859650, 379305⟩, ⟨231, 43290044, 384325⟩, ⟨234, 42735043, 390600⟩, ⟨237, 42194093, 396875⟩, ⟨240, 41666667, 404405⟩, ⟨243, 41152264, 411935⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps84, _, ok84,guard84,go84, by decide⟩
  · exact ⟨by decide +kernel, ps87, _, ok87,guard87,go87, by decide⟩
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps99, _, ok99,guard99,go99, by decide⟩
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps108, _, ok108,guard108,go108, by decide⟩
  · exact ⟨by decide +kernel, ps111, _, ok111,guard111,go111, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps123, _, ok123,guard123,go123, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps129, _, ok129,guard129,go129, by decide⟩
  · exact ⟨by decide +kernel, ps132, _, ok132,guard132,go132, by decide⟩
  · exact ⟨by decide +kernel, ps135, _, ok135,guard135,go135, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps141, _, ok141,guard141,go141, by decide⟩
  · exact ⟨by decide +kernel, ps144, _, ok144,guard144,go144, by decide⟩
  · exact ⟨by decide +kernel, ps147, _, ok147,guard147,go147, by decide⟩
  · exact ⟨by decide +kernel, ps150, _, ok150,guard150,go150, by decide⟩
  · exact ⟨by decide +kernel, ps153, _, ok153,guard153,go153, by decide⟩
  · exact ⟨by decide +kernel, ps156, _, ok156,guard156,go156, by decide⟩
  · exact ⟨by decide +kernel, ps159, _, ok159,guard159,go159, by decide⟩
  · exact ⟨by decide +kernel, ps162, _, ok162,guard162,go162, by decide⟩
  · exact ⟨by decide +kernel, ps165, _, ok165,guard165,go165, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps171, _, ok171,guard171,go171, by decide⟩
  · exact ⟨by decide +kernel, ps174, _, ok174,guard174,go174, by decide⟩
  · exact ⟨by decide +kernel, ps177, _, ok177,guard177,go177, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps186, _, ok186,guard186,go186, by decide⟩
  · exact ⟨by decide +kernel, ps189, _, ok189,guard189,go189, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps195, _, ok195,guard195,go195, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps201, _, ok201,guard201,go201, by decide⟩
  · exact ⟨by decide +kernel, ps204, _, ok204,guard204,go204, by decide⟩
  · exact ⟨by decide +kernel, ps207, _, ok207,guard207,go207, by decide⟩
  · exact ⟨by decide +kernel, ps210, _, ok210,guard210,go210, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps216, _, ok216,guard216,go216, by decide⟩
  · exact ⟨by decide +kernel, ps219, _, ok219,guard219,go219, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
  · exact ⟨by decide +kernel, ps225, _, ok225,guard225,go225, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
  · exact ⟨by decide +kernel, ps231, _, ok231,guard231,go231, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
  · exact ⟨by decide +kernel, ps237, _, ok237,guard237,go237, by decide⟩
  · exact ⟨by decide +kernel, ps240, _, ok240,guard240,go240, by decide⟩
  · exact ⟨by decide +kernel, ps243, _, ok243,guard243,go243, by decide⟩
end AX0
namespace AX1
theorem result : AxLedger u 69932 81 es 243 {bankwideFree25.shape with U:=21346} 2644 := by
  refine ⟨⟨10000000000, 123456791, [⟨84, 119047620, 91267⟩, ⟨87, 114942529, 93777⟩, ⟨90, 111111112, 96287⟩, ⟨93, 107526882, 98797⟩, ⟨96, 104166667, 101307⟩, ⟨99, 101010102, 103817⟩, ⟨102, 98039216, 106327⟩, ⟨105, 95238096, 108837⟩, ⟨108, 92592593, 111347⟩, ⟨111, 90090091, 115112⟩, ⟨114, 87719299, 117622⟩, ⟨117, 85470086, 120132⟩, ⟨120, 83333334, 122642⟩, ⟨123, 81300814, 126407⟩, ⟨126, 79365080, 127662⟩, ⟨129, 77519380, 128917⟩, ⟨132, 75757576, 130172⟩, ⟨135, 74074075, 131427⟩, ⟨138, 72463769, 133937⟩, ⟨141, 70921986, 135192⟩, ⟨144, 69444445, 136447⟩, ⟨147, 68027211, 138957⟩, ⟨150, 66666667, 140212⟩, ⟨153, 65359478, 141467⟩, ⟨156, 64102565, 143977⟩, ⟨159, 62893082, 146487⟩, ⟨162, 61728396, 147742⟩, ⟨165, 60606061, 150252⟩, ⟨168, 59523810, 152762⟩, ⟨171, 58479533, 155272⟩, ⟨174, 57471265, 157782⟩, ⟨177, 56497176, 160292⟩, ⟨180, 55555556, 162802⟩, ⟨183, 54644809, 165312⟩, ⟨186, 53763441, 167822⟩, ⟨189, 52910053, 171587⟩, ⟨192, 52083334, 174097⟩, ⟨195, 51282052, 177862⟩, ⟨198, 50505051, 181627⟩, ⟨201, 49751244, 184137⟩, ⟨204, 49019608, 187902⟩, ⟨207, 48309179, 191667⟩, ⟨210, 47619048, 196687⟩, ⟨213, 46948357, 200452⟩, ⟨216, 46296297, 205472⟩, ⟨219, 45662101, 210492⟩, ⟨222, 45045046, 215512⟩, ⟨225, 44444445, 221439⟩, ⟨228, 43859650, 232734⟩, ⟨231, 43290044, 244029⟩, ⟨234, 42735043, 255324⟩, ⟨237, 42194093, 267874⟩, ⟨240, 41666667, 279169⟩, ⟨243, 41152264, 291719⟩, ⟨246, 40650407, 304269⟩, ⟨249, 40160643, 318074⟩, ⟨252, 39682540, 326859⟩, ⟨255, 39215687, 336899⟩, ⟨258, 38759690, 348194⟩, ⟨261, 38314177, 359489⟩, ⟨264, 37878788, 370784⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps84, _, ok84,guard84,go84, by decide⟩
  · exact ⟨by decide +kernel, ps87, _, ok87,guard87,go87, by decide⟩
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps99, _, ok99,guard99,go99, by decide⟩
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps108, _, ok108,guard108,go108, by decide⟩
  · exact ⟨by decide +kernel, ps111, _, ok111,guard111,go111, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps123, _, ok123,guard123,go123, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps129, _, ok129,guard129,go129, by decide⟩
  · exact ⟨by decide +kernel, ps132, _, ok132,guard132,go132, by decide⟩
  · exact ⟨by decide +kernel, ps135, _, ok135,guard135,go135, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps141, _, ok141,guard141,go141, by decide⟩
  · exact ⟨by decide +kernel, ps144, _, ok144,guard144,go144, by decide⟩
  · exact ⟨by decide +kernel, ps147, _, ok147,guard147,go147, by decide⟩
  · exact ⟨by decide +kernel, ps150, _, ok150,guard150,go150, by decide⟩
  · exact ⟨by decide +kernel, ps153, _, ok153,guard153,go153, by decide⟩
  · exact ⟨by decide +kernel, ps156, _, ok156,guard156,go156, by decide⟩
  · exact ⟨by decide +kernel, ps159, _, ok159,guard159,go159, by decide⟩
  · exact ⟨by decide +kernel, ps162, _, ok162,guard162,go162, by decide⟩
  · exact ⟨by decide +kernel, ps165, _, ok165,guard165,go165, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps171, _, ok171,guard171,go171, by decide⟩
  · exact ⟨by decide +kernel, ps174, _, ok174,guard174,go174, by decide⟩
  · exact ⟨by decide +kernel, ps177, _, ok177,guard177,go177, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps186, _, ok186,guard186,go186, by decide⟩
  · exact ⟨by decide +kernel, ps189, _, ok189,guard189,go189, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps195, _, ok195,guard195,go195, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps201, _, ok201,guard201,go201, by decide⟩
  · exact ⟨by decide +kernel, ps204, _, ok204,guard204,go204, by decide⟩
  · exact ⟨by decide +kernel, ps207, _, ok207,guard207,go207, by decide⟩
  · exact ⟨by decide +kernel, ps210, _, ok210,guard210,go210, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps216, _, ok216,guard216,go216, by decide⟩
  · exact ⟨by decide +kernel, ps219, _, ok219,guard219,go219, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
  · exact ⟨by decide +kernel, ps225, _, ok225,guard225,go225, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
  · exact ⟨by decide +kernel, ps231, _, ok231,guard231,go231, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
  · exact ⟨by decide +kernel, ps237, _, ok237,guard237,go237, by decide⟩
  · exact ⟨by decide +kernel, ps240, _, ok240,guard240,go240, by decide⟩
  · exact ⟨by decide +kernel, ps243, _, ok243,guard243,go243, by decide⟩
  · exact ⟨by decide +kernel, ps246, _, ok246,guard246,go246, by decide⟩
  · exact ⟨by decide +kernel, ps249, _, ok249,guard249,go249, by decide⟩
  · exact ⟨by decide +kernel, ps252, _, ok252,guard252,go252, by decide⟩
  · exact ⟨by decide +kernel, ps255, _, ok255,guard255,go255, by decide⟩
  · exact ⟨by decide +kernel, ps258, _, ok258,guard258,go258, by decide⟩
  · exact ⟨by decide +kernel, ps261, _, ok261,guard261,go261, by decide⟩
  · exact ⟨by decide +kernel, ps264, _, ok264,guard264,go264, by decide⟩
end AX1
namespace AX2
theorem result : AxLedger u 54491 81 es 243 {bankwideFree25.shape with U:=21346} 2213 := by
  refine ⟨⟨10000000000, 123456791, [⟨84, 119047620, 70806⟩, ⟨87, 114942529, 73316⟩, ⟨90, 111111112, 74571⟩, ⟨93, 107526882, 77081⟩, ⟨96, 104166667, 78336⟩, ⟨99, 101010102, 80846⟩, ⟨102, 98039216, 83356⟩, ⟨105, 95238096, 84611⟩, ⟨108, 92592593, 87121⟩, ⟨111, 90090091, 89631⟩, ⟨114, 87719299, 92141⟩, ⟨117, 85470086, 93396⟩, ⟨120, 83333334, 95906⟩, ⟨123, 81300814, 98416⟩, ⟨126, 79365080, 100926⟩, ⟨129, 77519380, 103436⟩, ⟨132, 75757576, 105946⟩, ⟨135, 74074075, 108456⟩, ⟨138, 72463769, 110966⟩, ⟨141, 70921986, 113476⟩, ⟨144, 69444445, 115986⟩, ⟨147, 68027211, 118496⟩, ⟨150, 66666667, 121006⟩, ⟨153, 65359478, 122261⟩, ⟨156, 64102565, 124771⟩, ⟨159, 62893082, 126026⟩, ⟨162, 61728396, 128536⟩, ⟨165, 60606061, 129791⟩, ⟨168, 59523810, 132301⟩, ⟨171, 58479533, 134811⟩, ⟨174, 57471265, 137321⟩, ⟨177, 56497176, 139831⟩, ⟨180, 55555556, 142341⟩, ⟨183, 54644809, 144851⟩, ⟨186, 53763441, 147361⟩, ⟨189, 52910053, 149871⟩, ⟨192, 52083334, 153636⟩, ⟨195, 51282052, 156146⟩, ⟨198, 50505051, 159911⟩, ⟨201, 49751244, 162421⟩, ⟨204, 49019608, 166186⟩, ⟨207, 48309179, 169951⟩, ⟨210, 47619048, 174971⟩, ⟨213, 46948357, 178736⟩, ⟨216, 46296297, 182501⟩, ⟨219, 45662101, 187521⟩, ⟨222, 45045046, 192541⟩, ⟨225, 44444445, 197561⟩, ⟨228, 43859650, 202581⟩, ⟨231, 43290044, 208856⟩, ⟨234, 42735043, 215657⟩, ⟨237, 42194093, 225697⟩, ⟨240, 41666667, 235737⟩, ⟨243, 41152264, 245777⟩, ⟨246, 40650407, 255817⟩, ⟨249, 40160643, 267112⟩, ⟨252, 39682540, 278407⟩, ⟨255, 39215687, 289702⟩, ⟨258, 38759690, 300997⟩, ⟨261, 38314177, 312292⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps84, _, ok84,guard84,go84, by decide⟩
  · exact ⟨by decide +kernel, ps87, _, ok87,guard87,go87, by decide⟩
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps99, _, ok99,guard99,go99, by decide⟩
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps108, _, ok108,guard108,go108, by decide⟩
  · exact ⟨by decide +kernel, ps111, _, ok111,guard111,go111, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps123, _, ok123,guard123,go123, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps129, _, ok129,guard129,go129, by decide⟩
  · exact ⟨by decide +kernel, ps132, _, ok132,guard132,go132, by decide⟩
  · exact ⟨by decide +kernel, ps135, _, ok135,guard135,go135, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps141, _, ok141,guard141,go141, by decide⟩
  · exact ⟨by decide +kernel, ps144, _, ok144,guard144,go144, by decide⟩
  · exact ⟨by decide +kernel, ps147, _, ok147,guard147,go147, by decide⟩
  · exact ⟨by decide +kernel, ps150, _, ok150,guard150,go150, by decide⟩
  · exact ⟨by decide +kernel, ps153, _, ok153,guard153,go153, by decide⟩
  · exact ⟨by decide +kernel, ps156, _, ok156,guard156,go156, by decide⟩
  · exact ⟨by decide +kernel, ps159, _, ok159,guard159,go159, by decide⟩
  · exact ⟨by decide +kernel, ps162, _, ok162,guard162,go162, by decide⟩
  · exact ⟨by decide +kernel, ps165, _, ok165,guard165,go165, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps171, _, ok171,guard171,go171, by decide⟩
  · exact ⟨by decide +kernel, ps174, _, ok174,guard174,go174, by decide⟩
  · exact ⟨by decide +kernel, ps177, _, ok177,guard177,go177, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps186, _, ok186,guard186,go186, by decide⟩
  · exact ⟨by decide +kernel, ps189, _, ok189,guard189,go189, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps195, _, ok195,guard195,go195, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps201, _, ok201,guard201,go201, by decide⟩
  · exact ⟨by decide +kernel, ps204, _, ok204,guard204,go204, by decide⟩
  · exact ⟨by decide +kernel, ps207, _, ok207,guard207,go207, by decide⟩
  · exact ⟨by decide +kernel, ps210, _, ok210,guard210,go210, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps216, _, ok216,guard216,go216, by decide⟩
  · exact ⟨by decide +kernel, ps219, _, ok219,guard219,go219, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
  · exact ⟨by decide +kernel, ps225, _, ok225,guard225,go225, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
  · exact ⟨by decide +kernel, ps231, _, ok231,guard231,go231, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
  · exact ⟨by decide +kernel, ps237, _, ok237,guard237,go237, by decide⟩
  · exact ⟨by decide +kernel, ps240, _, ok240,guard240,go240, by decide⟩
  · exact ⟨by decide +kernel, ps243, _, ok243,guard243,go243, by decide⟩
  · exact ⟨by decide +kernel, ps246, _, ok246,guard246,go246, by decide⟩
  · exact ⟨by decide +kernel, ps249, _, ok249,guard249,go249, by decide⟩
  · exact ⟨by decide +kernel, ps252, _, ok252,guard252,go252, by decide⟩
  · exact ⟨by decide +kernel, ps255, _, ok255,guard255,go255, by decide⟩
  · exact ⟨by decide +kernel, ps258, _, ok258,guard258,go258, by decide⟩
  · exact ⟨by decide +kernel, ps261, _, ok261,guard261,go261, by decide⟩
end AX2
namespace AX3
theorem result : AxLedger u 42442 81 es 243 {bankwideFree25.shape with U:=21346} 1859 := by
  refine ⟨⟨10000000000, 123456791, [⟨84, 119047620, 54992⟩, ⟨87, 114942529, 56247⟩, ⟨90, 111111112, 58757⟩, ⟨93, 107526882, 60012⟩, ⟨96, 104166667, 61267⟩, ⟨99, 101010102, 62522⟩, ⟨102, 98039216, 65032⟩, ⟨105, 95238096, 66287⟩, ⟨108, 92592593, 67542⟩, ⟨111, 90090091, 70052⟩, ⟨114, 87719299, 71307⟩, ⟨117, 85470086, 73817⟩, ⟨120, 83333334, 75072⟩, ⟨123, 81300814, 77582⟩, ⟨126, 79365080, 78837⟩, ⟨129, 77519380, 81347⟩, ⟨132, 75757576, 83857⟩, ⟨135, 74074075, 85112⟩, ⟨138, 72463769, 87622⟩, ⟨141, 70921986, 90132⟩, ⟨144, 69444445, 91387⟩, ⟨147, 68027211, 93897⟩, ⟨150, 66666667, 96407⟩, ⟨153, 65359478, 98917⟩, ⟨156, 64102565, 101427⟩, ⟨159, 62893082, 103937⟩, ⟨162, 61728396, 106447⟩, ⟨165, 60606061, 108957⟩, ⟨168, 59523810, 111467⟩, ⟨171, 58479533, 113977⟩, ⟨174, 57471265, 117742⟩, ⟨177, 56497176, 120252⟩, ⟨180, 55555556, 122762⟩, ⟨183, 54644809, 125272⟩, ⟨186, 53763441, 127782⟩, ⟨189, 52910053, 130292⟩, ⟨192, 52083334, 132802⟩, ⟨195, 51282052, 136567⟩, ⟨198, 50505051, 139077⟩, ⟨201, 49751244, 142842⟩, ⟨204, 49019608, 145352⟩, ⟨207, 48309179, 149117⟩, ⟨210, 47619048, 152882⟩, ⟨213, 46948357, 156647⟩, ⟨216, 46296297, 160412⟩, ⟨219, 45662101, 165432⟩, ⟨222, 45045046, 169197⟩, ⟨225, 44444445, 174217⟩, ⟨228, 43859650, 179237⟩, ⟨231, 43290044, 185512⟩, ⟨234, 42735043, 191787⟩, ⟨237, 42194093, 196807⟩, ⟨240, 41666667, 204109⟩, ⟨243, 41152264, 212894⟩, ⟨246, 40650407, 221679⟩, ⟨249, 40160643, 230464⟩, ⟨252, 39682540, 240504⟩, ⟨255, 39215687, 250544⟩, ⟨258, 38759690, 260584⟩, ⟨261, 38314177, 270624⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps84, _, ok84,guard84,go84, by decide⟩
  · exact ⟨by decide +kernel, ps87, _, ok87,guard87,go87, by decide⟩
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps99, _, ok99,guard99,go99, by decide⟩
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps108, _, ok108,guard108,go108, by decide⟩
  · exact ⟨by decide +kernel, ps111, _, ok111,guard111,go111, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps123, _, ok123,guard123,go123, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps129, _, ok129,guard129,go129, by decide⟩
  · exact ⟨by decide +kernel, ps132, _, ok132,guard132,go132, by decide⟩
  · exact ⟨by decide +kernel, ps135, _, ok135,guard135,go135, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps141, _, ok141,guard141,go141, by decide⟩
  · exact ⟨by decide +kernel, ps144, _, ok144,guard144,go144, by decide⟩
  · exact ⟨by decide +kernel, ps147, _, ok147,guard147,go147, by decide⟩
  · exact ⟨by decide +kernel, ps150, _, ok150,guard150,go150, by decide⟩
  · exact ⟨by decide +kernel, ps153, _, ok153,guard153,go153, by decide⟩
  · exact ⟨by decide +kernel, ps156, _, ok156,guard156,go156, by decide⟩
  · exact ⟨by decide +kernel, ps159, _, ok159,guard159,go159, by decide⟩
  · exact ⟨by decide +kernel, ps162, _, ok162,guard162,go162, by decide⟩
  · exact ⟨by decide +kernel, ps165, _, ok165,guard165,go165, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps171, _, ok171,guard171,go171, by decide⟩
  · exact ⟨by decide +kernel, ps174, _, ok174,guard174,go174, by decide⟩
  · exact ⟨by decide +kernel, ps177, _, ok177,guard177,go177, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps186, _, ok186,guard186,go186, by decide⟩
  · exact ⟨by decide +kernel, ps189, _, ok189,guard189,go189, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps195, _, ok195,guard195,go195, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps201, _, ok201,guard201,go201, by decide⟩
  · exact ⟨by decide +kernel, ps204, _, ok204,guard204,go204, by decide⟩
  · exact ⟨by decide +kernel, ps207, _, ok207,guard207,go207, by decide⟩
  · exact ⟨by decide +kernel, ps210, _, ok210,guard210,go210, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps216, _, ok216,guard216,go216, by decide⟩
  · exact ⟨by decide +kernel, ps219, _, ok219,guard219,go219, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
  · exact ⟨by decide +kernel, ps225, _, ok225,guard225,go225, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
  · exact ⟨by decide +kernel, ps231, _, ok231,guard231,go231, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
  · exact ⟨by decide +kernel, ps237, _, ok237,guard237,go237, by decide⟩
  · exact ⟨by decide +kernel, ps240, _, ok240,guard240,go240, by decide⟩
  · exact ⟨by decide +kernel, ps243, _, ok243,guard243,go243, by decide⟩
  · exact ⟨by decide +kernel, ps246, _, ok246,guard246,go246, by decide⟩
  · exact ⟨by decide +kernel, ps249, _, ok249,guard249,go249, by decide⟩
  · exact ⟨by decide +kernel, ps252, _, ok252,guard252,go252, by decide⟩
  · exact ⟨by decide +kernel, ps255, _, ok255,guard255,go255, by decide⟩
  · exact ⟨by decide +kernel, ps258, _, ok258,guard258,go258, by decide⟩
  · exact ⟨by decide +kernel, ps261, _, ok261,guard261,go261, by decide⟩
end AX3

end Layer89
end
end
