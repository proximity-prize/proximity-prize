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
abbrev u : Bank := ⟨bankAt 4 335910,244010⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def ps96 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 39⟩, 39, 13615, 244010, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 0⟩, 0, 91900, 244010, [2409, 2420, 2461, 2599]⟩]
theorem ok96 : Entries u 91900 96 81 ps96 := by decide +kernel
theorem guard96 : ∀e∈es, Guard u 91900 139590 2 ps96 e := by decide +kernel
theorem go96 : u.Fit 96 := by decide +kernel
def ps105 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 41⟩, 41, 15128, 244010, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 13⟩, 13, 91900, 244010, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok105 : Entries u 91900 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 91900 198860 3 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps111 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 43⟩, 43, 15128, 244010, [2413, 2439, 2534, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 22⟩, 22, 91900, 244010, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok111 : Entries u 91900 111 81 ps111 := by decide +kernel
theorem guard111 : ∀e∈es, Guard u 91900 210155 3 ps111 e := by decide +kernel
theorem go111 : u.Fit 111 := by decide +kernel
def ps117 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 45⟩, 45, 18153, 244010, [2409, 2420, 2461, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 31⟩, 31, 91900, 244010, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok117 : Entries u 91900 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 91900 221450 3 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps141 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 53⟩, 53, 18153, 244010, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 45⟩, 45, 20423, 244010, [2410, 2425, 2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok141 : Entries u 91900 141 81 ps141 := by decide +kernel
theorem guard141 : ∀e∈es, Guard u 91900 239020 3 ps141 e := by decide +kernel
theorem go141 : u.Fit 141 := by decide +kernel
def ps159 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 61⟩, 61, 19666, 244010, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 53⟩, 53, 20423, 244010, [2410, 2425, 2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok159 : Entries u 91900 159 81 ps159 := by decide +kernel
theorem guard159 : ∀e∈es, Guard u 91900 249060 3 ps159 e := by decide +kernel
theorem go159 : u.Fit 159 := by decide +kernel
def ps183 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 75⟩, 75, 20423, 244010, [2414, 2443, 2550, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 66⟩, 66, 22691, 244010, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 0⟩, 0, 91900, 244010, [2486, 2599]⟩]
theorem ok183 : Entries u 91900 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 91900 265375 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps198 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 85⟩, 85, 21683, 244010, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 77⟩, 77, 22691, 244010, [2411, 2429, 2495, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 4⟩, 4, 91900, 244010, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok198 : Entries u 91900 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 91900 279465 4 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps213 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 98⟩, 98, 23027, 244010, [2407, 2410, 2421, 2461, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 90⟩, 90, 27230, 244010, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 55⟩, 55, 91900, 244010, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 91900, 244010, [2599]⟩]
theorem ok213 : Entries u 91900 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 91900 343470 4 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps228 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 115⟩, 115, 25717, 244010, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 106⟩, 106, 27230, 244010, [2410, 2425, 2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 92⟩, 92, 30634, 244010, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 91900, 244010, [2518, 2599]⟩]
theorem ok228 : Entries u 91900 228 81 ps228 := by decide +kernel
theorem guard228 : ∀e∈es, Guard u 91900 389905 5 ps228 e := by decide +kernel
theorem go228 : u.Fit 228 := by decide +kernel
def ps240 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 131⟩, 131, 26473, 244010, [2409, 2420, 2460, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 121⟩, 121, 27230, 244010, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 108⟩, 108, 30634, 244010, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 0⟩, 0, 91900, 244010, [2446, 2595, 2599]⟩]
theorem ok240 : Entries u 91900 240 81 ps240 := by decide +kernel
theorem guard240 : ∀e∈es, Guard u 91900 409985 5 ps240 e := by decide +kernel
theorem go240 : u.Fit 240 := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 183800,91900⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def ps90 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 4⟩, 4, 61100, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok90 : Entries u 61100 90 81 ps90 := by decide +kernel
theorem guard90 : ∀e∈es, Guard u 61100 64865 2 ps90 e := by decide +kernel
theorem go90 : u.Fit 90 := by decide +kernel
def ps108 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 14⟩, 14, 61100, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok108 : Entries u 61100 108 81 ps108 := by decide +kernel
theorem guard108 : ∀e∈es, Guard u 61100 77415 2 ps108 e := by decide +kernel
theorem go108 : u.Fit 108 := by decide +kernel
def ps120 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 22⟩, 22, 61100, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok120 : Entries u 61100 120 81 ps120 := by decide +kernel
theorem guard120 : ∀e∈es, Guard u 61100 87455 2 ps120 e := by decide +kernel
theorem go120 : u.Fit 120 := by decide +kernel
def ps132 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 30⟩, 30, 61100, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok132 : Entries u 61100 132 81 ps132 := by decide +kernel
theorem guard132 : ∀e∈es, Guard u 61100 97495 2 ps132 e := by decide +kernel
theorem go132 : u.Fit 132 := by decide +kernel
def ps153 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 45⟩, 45, 61100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok153 : Entries u 61100 153 81 ps153 := by decide +kernel
theorem guard153 : ∀e∈es, Guard u 61100 116320 2 ps153 e := by decide +kernel
theorem go153 : u.Fit 153 := by decide +kernel
def ps180 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 60⟩, 60, 26401, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2576, 2599]⟩]
theorem ok180 : Entries u 61100 180 81 ps180 := by decide +kernel
theorem guard180 : ∀e∈es, Guard u 61100 135145 3 ps180 e := by decide +kernel
theorem go180 : u.Fit 180 := by decide +kernel
def ps207 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 78⟩, 78, 29418, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 61100, 91900, [2463, 2599]⟩]
theorem ok207 : Entries u 61100 207 81 ps207 := by decide +kernel
theorem guard207 : ∀e∈es, Guard u 61100 157735 3 ps207 e := by decide +kernel
theorem go207 : u.Fit 207 := by decide +kernel
def ps222 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 91⟩, 91, 29418, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 2⟩, 2, 61100, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 61100, 91900, [2599]⟩]
theorem ok222 : Entries u 61100 222 81 ps222 := by decide +kernel
theorem guard222 : ∀e∈es, Guard u 61100 174050 3 ps222 e := by decide +kernel
theorem go222 : u.Fit 222 := by decide +kernel
def ps243 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 116⟩, 116, 32435, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 56⟩, 56, 61100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 61100, 91900, [2520, 2599]⟩]
theorem ok243 : Entries u 61100 243 81 ps243 := by decide +kernel
theorem guard243 : ∀e∈es, Guard u 61100 205425 4 ps243 e := by decide +kernel
theorem go243 : u.Fit 243 := by decide +kernel
def ps252 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 130⟩, 130, 33944, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 82⟩, 82, 61100, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 61100, 91900, [2478, 2599]⟩]
theorem ok252 : Entries u 61100 252 81 ps252 := by decide +kernel
theorem guard252 : ∀e∈es, Guard u 61100 223855 4 ps252 e := by decide +kernel
theorem go252 : u.Fit 252 := by decide +kernel
def ps264 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 153⟩, 153, 38470, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 118⟩, 118, 61100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 61100, 91900, [2424, 2490, 2599]⟩]
theorem ok264 : Entries u 61100 264 81 ps264 := by decide +kernel
theorem guard264 : ∀e∈es, Guard u 61100 269035 5 ps264 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 183800,91900⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def ps93 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 5⟩, 5, 49100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 5⟩, 5, 49100, 91900, [2431, 2523, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2599]⟩]
theorem ok93 : Entries u 49100 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 49100 54120 2 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps102 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 9⟩, 9, 49100, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 9⟩, 9, 49100, 91900, [2430, 2519, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2599]⟩]
theorem ok102 : Entries u 49100 102 81 ps102 := by decide +kernel
theorem guard102 : ∀e∈es, Guard u 49100 59140 2 ps102 e := by decide +kernel
theorem go102 : u.Fit 102 := by decide +kernel
def ps114 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 15⟩, 15, 49100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 15⟩, 15, 49100, 91900, [2431, 2523, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2599]⟩]
theorem ok114 : Entries u 49100 114 81 ps114 := by decide +kernel
theorem guard114 : ∀e∈es, Guard u 49100 66670 2 ps114 e := by decide +kernel
theorem go114 : u.Fit 114 := by decide +kernel
def ps126 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 21⟩, 21, 49100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 21⟩, 21, 49100, 91900, [2429, 2514, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2599]⟩]
theorem ok126 : Entries u 49100 126 81 ps126 := by decide +kernel
theorem guard126 : ∀e∈es, Guard u 49100 74200 2 ps126 e := by decide +kernel
theorem go126 : u.Fit 126 := by decide +kernel
def ps138 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 28⟩, 28, 49100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 28⟩, 28, 49100, 91900, [2429, 2514, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2599]⟩]
theorem ok138 : Entries u 49100 138 81 ps138 := by decide +kernel
theorem guard138 : ∀e∈es, Guard u 49100 82985 2 ps138 e := by decide +kernel
theorem go138 : u.Fit 138 := by decide +kernel
def ps162 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 44⟩, 44, 49100, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 44⟩, 44, 49100, 91900, [2431, 2523, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2595, 2599]⟩]
theorem ok162 : Entries u 49100 162 81 ps162 := by decide +kernel
theorem guard162 : ∀e∈es, Guard u 49100 103065 3 ps162 e := by decide +kernel
theorem go162 : u.Fit 162 := by decide +kernel
def ps183 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 58⟩, 58, 30915, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 58⟩, 58, 49100, 91900, [2421, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2506, 2599]⟩]
theorem ok183 : Entries u 49100 183 81 ps183 := by decide +kernel
theorem guard183 : ∀e∈es, Guard u 49100 120635 3 ps183 e := by decide +kernel
theorem go183 : u.Fit 183 := by decide +kernel
def ps198 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 68⟩, 68, 32733, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 68⟩, 68, 49100, 91900, [2409, 2420, 2461, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 49100, 91900, [2445, 2590, 2599]⟩]
theorem ok198 : Entries u 49100 198 81 ps198 := by decide +kernel
theorem guard198 : ∀e∈es, Guard u 49100 133185 3 ps198 e := by decide +kernel
theorem go198 : u.Fit 198 := by decide +kernel
def ps219 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 84⟩, 84, 32733, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 84⟩, 84, 32733, 91900, [2419, 2467, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 6⟩, 6, 49100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 6⟩, 6, 49100, 91900, [2423, 2485, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 49100, 91900, [2578, 2599]⟩]
theorem ok219 : Entries u 49100 219 81 ps219 := by decide +kernel
theorem guard219 : ∀e∈es, Guard u 49100 153265 4 ps219 e := by decide +kernel
theorem go219 : u.Fit 219 := by decide +kernel
def ps234 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 99⟩, 99, 32733, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 99⟩, 99, 32733, 91900, [2417, 2457, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 37⟩, 37, 49100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 37⟩, 37, 49100, 91900, [2420, 2472, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 49100, 91900, [2506, 2599]⟩]
theorem ok234 : Entries u 49100 234 81 ps234 := by decide +kernel
theorem guard234 : ∀e∈es, Guard u 49100 172090 4 ps234 e := by decide +kernel
theorem go234 : u.Fit 234 := by decide +kernel
def ps255 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 129⟩, 129, 32733, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨1, 1, 129⟩, 129, 32733, 91900, [2414, 2444, 2554, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 87⟩, 87, 49100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 87⟩, 87, 49100, 91900, [2418, 2463, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 49100, 91900, [2411, 2430, 2499, 2599]⟩]
theorem ok255 : Entries u 49100 255 81 ps255 := by decide +kernel
theorem guard255 : ∀e∈es, Guard u 49100 209740 5 ps255 e := by decide +kernel
theorem go255 : u.Fit 255 := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 4 183800,91900⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def ps93 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 5⟩, 5, 39100, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 5⟩, 5, 39100, 91900, [2413, 2438, 2530, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 5⟩, 5, 39100, 91900, [2598, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2599]⟩]
theorem ok93 : Entries u 39100 93 81 ps93 := by decide +kernel
theorem guard93 : ∀e∈es, Guard u 39100 44120 2 ps93 e := by decide +kernel
theorem go93 : u.Fit 93 := by decide +kernel
def ps105 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 9⟩, 9, 39100, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 9⟩, 9, 39100, 91900, [2409, 2420, 2461, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 9⟩, 9, 39100, 91900, [2593, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2599]⟩]
theorem ok105 : Entries u 39100 105 81 ps105 := by decide +kernel
theorem guard105 : ∀e∈es, Guard u 39100 49140 2 ps105 e := by decide +kernel
theorem go105 : u.Fit 105 := by decide +kernel
def ps117 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 14⟩, 14, 39100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 14⟩, 14, 39100, 91900, [2410, 2425, 2480, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 14⟩, 14, 39100, 91900, [2591, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2599]⟩]
theorem ok117 : Entries u 39100 117 81 ps117 := by decide +kernel
theorem guard117 : ∀e∈es, Guard u 39100 55415 2 ps117 e := by decide +kernel
theorem go117 : u.Fit 117 := by decide +kernel
def ps135 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 22⟩, 22, 39100, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 22⟩, 22, 39100, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 22⟩, 22, 39100, 91900, [2584, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2599]⟩]
theorem ok135 : Entries u 39100 135 81 ps135 := by decide +kernel
theorem guard135 : ∀e∈es, Guard u 39100 65455 2 ps135 e := by decide +kernel
theorem go135 : u.Fit 135 := by decide +kernel
def ps147 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 28⟩, 28, 39100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 28⟩, 28, 39100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 28⟩, 28, 39100, 91900, [2578, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2582, 2599]⟩]
theorem ok147 : Entries u 39100 147 81 ps147 := by decide +kernel
theorem guard147 : ∀e∈es, Guard u 39100 72985 2 ps147 e := by decide +kernel
theorem go147 : u.Fit 147 := by decide +kernel
def ps168 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 40⟩, 40, 39100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 40⟩, 40, 39100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 40⟩, 40, 39100, 91900, [2566, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2494, 2599]⟩]
theorem ok168 : Entries u 39100 168 81 ps168 := by decide +kernel
theorem guard168 : ∀e∈es, Guard u 39100 88045 3 ps168 e := by decide +kernel
theorem go168 : u.Fit 168 := by decide +kernel
def ps192 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 56⟩, 56, 39100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 56⟩, 56, 39100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 56⟩, 56, 39100, 91900, [2549, 2599]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2418, 2462, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 0⟩, 0, 39100, 91900, [2599]⟩]
theorem ok192 : Entries u 39100 192 81 ps192 := by decide +kernel
theorem guard192 : ∀e∈es, Guard u 39100 108125 3 ps192 e := by decide +kernel
theorem go192 : u.Fit 192 := by decide +kernel
def ps213 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 72⟩, 72, 33307, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 72⟩, 72, 33307, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 72⟩, 72, 39100, 91900, [2528, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 6⟩, 6, 39100, 91900, [2407, 2411, 2426, 2481, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨2, 2, 6⟩, 6, 39100, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 6⟩, 6, 39100, 91900, [2525, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 39100, 91900, [2531, 2599]⟩]
theorem ok213 : Entries u 39100 213 81 ps213 := by decide +kernel
theorem guard213 : ∀e∈es, Guard u 39100 128205 4 ps213 e := by decide +kernel
theorem go213 : u.Fit 213 := by decide +kernel
def ps225 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 83⟩, 83, 30411, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 83⟩, 83, 39100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 83⟩, 83, 39100, 91900, [2518, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 27⟩, 27, 39100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨2, 2, 27⟩, 27, 39100, 91900, [2409, 2420, 2461, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 27⟩, 27, 39100, 91900, [2517, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 0⟩, 0, 39100, 91900, [2476, 2599]⟩]
theorem ok225 : Entries u 39100 225 81 ps225 := by decide +kernel
theorem guard225 : ∀e∈es, Guard u 39100 142010 4 ps225 e := by decide +kernel
theorem go225 : u.Fit 225 := by decide +kernel
def ps246 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 107⟩, 107, 39100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 107⟩, 107, 39100, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 107⟩, 107, 39100, 91900, [2499, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 67⟩, 67, 39100, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨2, 2, 67⟩, 67, 39100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 67⟩, 67, 39100, 91900, [2500, 2599]⟩, ⟨⟨2, 1, 19⟩, ⟨3, 3, 0⟩, 0, 39100, 91900, [2412, 2434, 2515, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 3, 0⟩, 0, 39100, 91900, [2485, 2599]⟩]
theorem ok246 : Entries u 39100 246 81 ps246 := by decide +kernel
theorem guard246 : ∀e∈es, Guard u 39100 172130 5 ps246 e := by decide +kernel
theorem go246 : u.Fit 246 := by decide +kernel
def ps258 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 124⟩, 124, 36525, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨1, 1, 124⟩, 124, 36525, 91900, [2407, 2410, 2421, 2462, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 124⟩, 124, 39100, 91900, [2486, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 94⟩, 94, 39100, 91900, [2408, 2416, 2445, 2551, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨2, 2, 94⟩, 94, 39100, 91900, [2409, 2420, 2460, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 94⟩, 94, 39100, 91900, [2491, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 3, 20⟩, 20, 39100, 91900, [2407, 2411, 2425, 2477, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨3, 3, 20⟩, 20, 39100, 91900, [2408, 2415, 2441, 2536, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 3, 20⟩, 20, 39100, 91900, [2487, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 4, 0⟩, 0, 39100, 91900, [2445, 2590, 2599]⟩]
theorem ok258 : Entries u 39100 258 81 ps258 := by decide +kernel
theorem guard258 : ∀e∈es, Guard u 39100 194915 5 ps258 e := by decide +kernel
theorem go258 : u.Fit 258 := by decide +kernel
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
theorem result : AxLedger u 91900 81 es 243 {bankwideFree25.shape with U:=18100} 3727 := by
  refine ⟨⟨10000000000, 123456791, [⟨96, 104166667, 139590⟩, ⟨105, 95238096, 198860⟩, ⟨111, 90090091, 210155⟩, ⟨117, 85470086, 221450⟩, ⟨141, 70921986, 239020⟩, ⟨159, 62893082, 249060⟩, ⟨183, 54644809, 265375⟩, ⟨198, 50505051, 279465⟩, ⟨213, 46948357, 343470⟩, ⟨228, 43859650, 389905⟩, ⟨240, 41666667, 409985⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps111, _, ok111,guard111,go111, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps141, _, ok141,guard141,go141, by decide⟩
  · exact ⟨by decide +kernel, ps159, _, ok159,guard159,go159, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
  · exact ⟨by decide +kernel, ps240, _, ok240,guard240,go240, by decide⟩
end AX0
namespace AX1
theorem result : AxLedger u 61100 81 es 243 {bankwideFree25.shape with U:=18100} 2204 := by
  refine ⟨⟨10000000000, 123456791, [⟨90, 111111112, 64865⟩, ⟨108, 92592593, 77415⟩, ⟨120, 83333334, 87455⟩, ⟨132, 75757576, 97495⟩, ⟨153, 65359478, 116320⟩, ⟨180, 55555556, 135145⟩, ⟨207, 48309179, 157735⟩, ⟨222, 45045046, 174050⟩, ⟨243, 41152264, 205425⟩, ⟨252, 39682540, 223855⟩, ⟨264, 37878788, 269035⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps108, _, ok108,guard108,go108, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps132, _, ok132,guard132,go132, by decide⟩
  · exact ⟨by decide +kernel, ps153, _, ok153,guard153,go153, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps207, _, ok207,guard207,go207, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
  · exact ⟨by decide +kernel, ps243, _, ok243,guard243,go243, by decide⟩
  · exact ⟨by decide +kernel, ps252, _, ok252,guard252,go252, by decide⟩
  · exact ⟨by decide +kernel, ps264, _, ok264,guard264,go264, by decide⟩
end AX1
namespace AX2
theorem result : AxLedger u 49100 81 es 243 {bankwideFree25.shape with U:=18100} 1883 := by
  refine ⟨⟨10000000000, 123456791, [⟨93, 107526882, 54120⟩, ⟨102, 98039216, 59140⟩, ⟨114, 87719299, 66670⟩, ⟨126, 79365080, 74200⟩, ⟨138, 72463769, 82985⟩, ⟨162, 61728396, 103065⟩, ⟨183, 54644809, 120635⟩, ⟨198, 50505051, 133185⟩, ⟨219, 45662101, 153265⟩, ⟨234, 42735043, 172090⟩, ⟨255, 39215687, 209740⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps162, _, ok162,guard162,go162, by decide⟩
  · exact ⟨by decide +kernel, ps183, _, ok183,guard183,go183, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
  · exact ⟨by decide +kernel, ps219, _, ok219,guard219,go219, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
  · exact ⟨by decide +kernel, ps255, _, ok255,guard255,go255, by decide⟩
end AX2
namespace AX3
theorem result : AxLedger u 39100 81 es 243 {bankwideFree25.shape with U:=18100} 1604 := by
  refine ⟨⟨10000000000, 123456791, [⟨93, 107526882, 44120⟩, ⟨105, 95238096, 49140⟩, ⟨117, 85470086, 55415⟩, ⟨135, 74074075, 65455⟩, ⟨147, 68027211, 72985⟩, ⟨168, 59523810, 88045⟩, ⟨192, 52083334, 108125⟩, ⟨213, 46948357, 128205⟩, ⟨225, 44444445, 142010⟩, ⟨246, 40650407, 172130⟩, ⟨258, 38759690, 194915⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps93, _, ok93,guard93,go93, by decide⟩
  · exact ⟨by decide +kernel, ps105, _, ok105,guard105,go105, by decide⟩
  · exact ⟨by decide +kernel, ps117, _, ok117,guard117,go117, by decide⟩
  · exact ⟨by decide +kernel, ps135, _, ok135,guard135,go135, by decide⟩
  · exact ⟨by decide +kernel, ps147, _, ok147,guard147,go147, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps213, _, ok213,guard213,go213, by decide⟩
  · exact ⟨by decide +kernel, ps225, _, ok225,guard225,go225, by decide⟩
  · exact ⟨by decide +kernel, ps246, _, ok246,guard246,go246, by decide⟩
  · exact ⟨by decide +kernel, ps258, _, ok258,guard258,go258, by decide⟩
end AX3

end Layer89
end
end
