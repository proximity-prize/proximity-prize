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
namespace Reg20
abbrev u : Bank := ⟨bankAt 2 25208,25208⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 17825, 17825, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 1051⟩, 17825, 17825, [2599]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨2004, 56306, 210152, 2117472⟩
def ps8 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 81⟩, 41, 2241, 22687, [2416, 2458, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 65⟩, 33, 3361, 22687, [2414, 2448, 2592, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 40⟩, 20, 17825, 17825, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 17825, 17825, [2436, 2564, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 32⟩, 16, 17825, 17825, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 17825, 17825, [2450, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 17825, 17825, [2599]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 8 3 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨2298, 64666, 242120, 2520800⟩
def ps12 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 101⟩, 51, 3361, 22687, [2422, 2490, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 77⟩, 39, 3961, 17825, [2409, 2422, 2477, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 41⟩, 21, 17825, 17825, [2410, 2426, 2494, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 17825, 17825, [2435, 2559, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 76⟩, 38, 22687, 22687, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 17825, 17825, [2447, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 17825, 17825, [2599]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 9 3 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨2678, 69416, 278560, 3024960⟩
def ps16 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 121⟩, 61, 3361, 22687, [2420, 2480, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 99⟩, 50, 3521, 17825, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 90⟩, 45, 22687, 22687, [2410, 2427, 2499, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 50⟩, 25, 17825, 17825, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 2⟩, 1, 17825, 17825, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 17825, 17825, [2531, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 101⟩, 51, 3361, 22687, [2409, 2421, 2472, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 17825, 17825, [2444, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 17825, 17825, [2599]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 11 3 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨3438, 92914, 378224, 4739104⟩
def ps24 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 187⟩, 94, 3568, 22687, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 155⟩, 78, 5042, 22687, [2409, 2421, 2472, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 147⟩, 74, 22687, 22687, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 114⟩, 57, 17825, 17825, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 71⟩, 36, 17825, 17825, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 23⟩, 12, 17825, 17825, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 17825, 17825, [2452, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 170⟩, 85, 3900, 22687, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 75⟩, 38, 17825, 17825, [2408, 2417, 2455, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 1⟩, 1, 17825, 17825, [2421, 2485, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 92⟩, 46, 17825, 17825, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 3, 1⟩, 1, 17825, 17825, [2435, 2559, 2599]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 17825, 17825, [2584, 2599]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 14 4 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg20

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
namespace Reg21
abbrev u : Bank := ⟨bankAt 2 19486,19486⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 13779, 13779, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 812⟩, 13779, 13779, [2599]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 21956, 30718, 253318⟩
def ps8 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 14⟩, 7, 13779, 13779, [2409, 2422, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 13779, 13779, [2428, 2522, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 13779, 13779, [2599]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 2 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1054, 25946, 53660, 662524⟩
def ps12 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 35⟩, 18, 13779, 13779, [2409, 2422, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 18⟩, 9, 13779, 13779, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 13779, 13779, [2414, 2447, 2588, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 13779, 13779, [2599]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 3 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 30696, 83128, 1149674⟩
def ps16 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 60⟩, 30, 13779, 13779, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 45⟩, 23, 13779, 13779, [2409, 2422, 2477, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 27⟩, 14, 13779, 13779, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 7⟩, 4, 13779, 13779, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 13779, 13779, [2458, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 13779, 13779, [2599]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 5 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2004, 43806, 156660, 2494208⟩
def ps24 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 129⟩, 65, 17537, 17537, [2408, 2417, 2455, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 103⟩, 52, 13779, 13779, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 87⟩, 44, 13779, 13779, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 69⟩, 35, 13779, 13779, [2408, 2417, 2455, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 47⟩, 24, 13779, 13779, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 23⟩, 12, 13779, 13779, [2408, 2417, 2455, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 13779, 13779, [2423, 2496, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 13779, 13779, [2469, 2599]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 8 2 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg21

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
namespace Reg22
abbrev u : Bank := ⟨bankAt 2 16042,16042⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 11343, 11343, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 669⟩, 11343, 11343, [2599]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 17942, 24682, 160420⟩
def ps8 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 11⟩, 6, 11343, 11343, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 11⟩, 6, 11343, 11343, [2439, 2581, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 11⟩, 6, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 11343, 11343, [2426, 2511, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 1⟩, 1, 11343, 11343, [2432, 2543, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11343, 11343, [2599]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 2 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1054, 21172, 44180, 433134⟩
def ps12 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 28⟩, 14, 11343, 11343, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 28⟩, 14, 11343, 11343, [2436, 2565, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 28⟩, 14, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 15⟩, 8, 11343, 11343, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 15⟩, 8, 11343, 11343, [2410, 2427, 2499, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 1⟩, 1, 11343, 11343, [2409, 2422, 2477, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 1⟩, 1, 11343, 11343, [2422, 2490, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11343, 11343, [2599]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 3 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 25162, 70216, 770016⟩
def ps16 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 49⟩, 25, 11343, 11343, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 49⟩, 25, 11343, 11343, [2432, 2543, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 49⟩, 25, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 37⟩, 19, 11343, 11343, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 37⟩, 19, 11343, 11343, [2439, 2580, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 37⟩, 19, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 24⟩, 12, 11343, 11343, [2410, 2427, 2499, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 24⟩, 12, 11343, 11343, [2416, 2459, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 8⟩, 4, 11343, 11343, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 8⟩, 4, 11343, 11343, [2423, 2496, 2599]⟩, ⟨⟨2, 1, 8⟩, ⟨5, 1, 1⟩, 1, 11343, 11343, [2409, 2422, 2477, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 1⟩, 1, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11343, 11343, [2599]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 5 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2194, 36182, 135132, 1700452⟩
def ps24 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 107⟩, 54, 14438, 14438, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 107⟩, 54, 11343, 11343, [2417, 2464, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 107⟩, 54, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 88⟩, 44, 11343, 11343, [2409, 2421, 2472, 2599]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 88⟩, 44, 11343, 11343, [2432, 2543, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 88⟩, 44, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 76⟩, 38, 11343, 11343, [2409, 2422, 2477, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 76⟩, 38, 11343, 11343, [2409, 2422, 2477, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 62⟩, 31, 11343, 11343, [2409, 2422, 2477, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 62⟩, 31, 11343, 11343, [2417, 2463, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 46⟩, 23, 11343, 11343, [2409, 2421, 2472, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 46⟩, 23, 11343, 11343, [2425, 2507, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 27⟩, 14, 11343, 11343, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 27⟩, 14, 11343, 11343, [2435, 2559, 2599]⟩, ⟨⟨2, 1, 15⟩, ⟨8, 1, 5⟩, 3, 11343, 11343, [2408, 2417, 2455, 2599]⟩, ⟨⟨3, 1, 1⟩, ⟨8, 1, 5⟩, 3, 11343, 11343, [2446, 2599]⟩, ⟨⟨2, 1, 7⟩, ⟨9, 1, 1⟩, 1, 11343, 11343, [2422, 2490, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨9, 1, 1⟩, 1, 11343, 11343, [2599]⟩, ⟨⟨2, 1, 7⟩, ⟨2, 2, 1⟩, 1, 11343, 11343, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11343, 11343, [2599]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 9 2 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg22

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
namespace Reg23
abbrev u : Bank := ⟨bankAt 2 11864,11864⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 8389, 8389, [2599]⟩
def prB : Probe := ⟨⟨1, 0, 495⟩, 8389, 8389, [2599]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨864, 13194, 17912, 83048⟩
def ps8 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 8⟩, 4, 8389, 8389, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 8⟩, 4, 8389, 8389, [2415, 2453, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 8⟩, 4, 8389, 8389, [2410, 2427, 2499, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 8⟩, 4, 8389, 8389, [2487, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 8389, 8389, [2421, 2485, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 8389, 8389, [2436, 2564, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 8389, 8389, [2438, 2576, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 8389, 8389, [2532, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8389, 8389, [2599]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 2 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1244, 15664, 36456, 237280⟩
def ps12 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 21⟩, 11, 8389, 8389, [2413, 2442, 2565, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 21⟩, 11, 8389, 8389, [2417, 2463, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 21⟩, 11, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 21⟩, 11, 8389, 8389, [2478, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 12⟩, 6, 8389, 8389, [2409, 2422, 2477, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 12⟩, 6, 8389, 8389, [2420, 2480, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 12⟩, 6, 8389, 8389, [2419, 2475, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 12⟩, 6, 8389, 8389, [2506, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 2⟩, 1, 8389, 8389, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 2⟩, 1, 8389, 8389, [2425, 2506, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 2⟩, 1, 8389, 8389, [2434, 2553, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 2⟩, 1, 8389, 8389, [2539, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 1⟩, 1, 8389, 8389, [2459, 2599]⟩, ⟨⟨3, 1, 14⟩, ⟨4, 1, 1⟩, 1, 8389, 8389, [2413, 2442, 2565, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 1⟩, 1, 8389, 8389, [2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8389, 8389, [2573, 2599]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 4 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1434, 18514, 55232, 415240⟩
def ps16 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 36⟩, 18, 8389, 8389, [2409, 2421, 2472, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 36⟩, 18, 8389, 8389, [2409, 2422, 2477, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 36⟩, 18, 8389, 8389, [2430, 2533, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 36⟩, 18, 8389, 8389, [2433, 2548, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 36⟩, 18, 8389, 8389, [2540, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 20⟩, 10, 8389, 8389, [2411, 2432, 2521, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 20⟩, 10, 8389, 8389, [2423, 2496, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 20⟩, 10, 8389, 8389, [2426, 2511, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 20⟩, 10, 8389, 8389, [2518, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 10⟩, 5, 8389, 8389, [2410, 2427, 2499, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 10⟩, 5, 8389, 8389, [2430, 2532, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 10⟩, 5, 8389, 8389, [2412, 2437, 2543, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 10⟩, 5, 8389, 8389, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 8389, 8389, [2420, 2480, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 8389, 8389, [2412, 2437, 2543, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 8389, 8389, [2493, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 8389, 8389, [2449, 2599]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 5 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2384, 27824, 112192, 996576⟩
def ps24 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 85⟩, 43, 8389, 8389, [2417, 2464, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 85⟩, 43, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 85⟩, 43, 8389, 8389, [2417, 2464, 2599]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 85⟩, 43, 8389, 8389, [2409, 2422, 2477, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 85⟩, 43, 8389, 8389, [2485, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 63⟩, 32, 8389, 8389, [2409, 2421, 2472, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 63⟩, 32, 8389, 8389, [2412, 2438, 2548, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 63⟩, 32, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 63⟩, 32, 8389, 8389, [2476, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 55⟩, 28, 8389, 8389, [2409, 2422, 2477, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 55⟩, 28, 8389, 8389, [2418, 2469, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 55⟩, 28, 8389, 8389, [2420, 2480, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 55⟩, 28, 8389, 8389, [2499, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 45⟩, 23, 8389, 8389, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 45⟩, 23, 8389, 8389, [2422, 2490, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 45⟩, 23, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 45⟩, 23, 8389, 8389, [2594, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 34⟩, 17, 8389, 8389, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 34⟩, 17, 8389, 8389, [2429, 2527, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 34⟩, 17, 8389, 8389, [2423, 2496, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 34⟩, 17, 8389, 8389, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 21⟩, 11, 8389, 8389, [2407, 2411, 2428, 2500, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 21⟩, 11, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 21⟩, 11, 8389, 8389, [2483, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 6⟩, 3, 8389, 8389, [2408, 2416, 2450, 2594, 2599]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 6⟩, 3, 8389, 8389, [2417, 2463, 2599]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 6⟩, 3, 8389, 8389, [2499, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨10, 1, 1⟩, 1, 8389, 8389, [2437, 2570, 2599]⟩, ⟨⟨3, 1, 9⟩, ⟨10, 1, 1⟩, 1, 8389, 8389, [2407, 2412, 2433, 2522, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨10, 1, 1⟩, 1, 8389, 8389, [2599]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 14⟩, 7, 8389, 8389, [2408, 2417, 2455, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 14⟩, 7, 8389, 8389, [2414, 2447, 2588, 2599]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 14⟩, 7, 8389, 8389, [2410, 2427, 2499, 2599]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 14⟩, 7, 8389, 8389, [2455, 2599]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 2, 1⟩, 1, 8389, 8389, [2421, 2484, 2599]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 2, 1⟩, 1, 8389, 8389, [2430, 2533, 2599]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 2, 1⟩, 1, 8389, 8389, [2410, 2427, 2499, 2599]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 2, 1⟩, 1, 8389, 8389, [2545, 2599]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 8389, 8389, [2457, 2599]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 10 3 ps24 e := by decide +kernel
theorem go24 : u.Fit 24 := by decide +kernel
end Reg23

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
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 17975 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 56306⟩, ⟨12, 833333334, 64666⟩, ⟨16, 625000000, 69416⟩, ⟨24, 416666667, 92914⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 73840 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 210152⟩, ⟨12, 833333334, 242120⟩, ⟨16, 625000000, 278560⟩, ⟨24, 416666667, 378224⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 717362 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2117472⟩, ⟨12, 833333334, 2520800⟩, ⟨16, 625000000, 3024960⟩, ⟨24, 416666667, 4739104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨703, 17975, 73840, 717362⟩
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
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 19357 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 56306⟩, ⟨12, 833333334, 64666⟩, ⟨16, 625000000, 69416⟩, ⟨24, 416666667, 92914⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 79813 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 210152⟩, ⟨12, 833333334, 242120⟩, ⟨16, 625000000, 278560⟩, ⟨24, 416666667, 378224⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 651941 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2117472⟩, ⟨12, 833333334, 2520800⟩, ⟨16, 625000000, 3024960⟩, ⟨24, 416666667, 4739104⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨815, 19357, 79813, 651941⟩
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
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 10712 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 21956⟩, ⟨12, 833333334, 25946⟩, ⟨16, 625000000, 30696⟩, ⟨24, 416666667, 43806⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 38325 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 30718⟩, ⟨12, 833333334, 53660⟩, ⟨16, 625000000, 83128⟩, ⟨24, 416666667, 156660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 348057 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 253318⟩, ⟨12, 833333334, 662524⟩, ⟨16, 625000000, 1149674⟩, ⟨24, 416666667, 2494208⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨509, 10712, 38325, 348057⟩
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
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 11669 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 21956⟩, ⟨12, 833333334, 25946⟩, ⟨16, 625000000, 30696⟩, ⟨24, 416666667, 43806⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 42433 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 30718⟩, ⟨12, 833333334, 53660⟩, ⟨16, 625000000, 83128⟩, ⟨24, 416666667, 156660⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 297486 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 253318⟩, ⟨12, 833333334, 662524⟩, ⟨16, 625000000, 1149674⟩, ⟨24, 416666667, 2494208⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨622, 11669, 42433, 297486⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg21
namespace Reg22
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 513 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1054⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 9190 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17942⟩, ⟨12, 833333334, 21172⟩, ⟨16, 625000000, 25162⟩, ⟨24, 416666667, 36182⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 33439 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 24682⟩, ⟨12, 833333334, 44180⟩, ⟨16, 625000000, 70216⟩, ⟨24, 416666667, 135132⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 267223 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 160420⟩, ⟨12, 833333334, 433134⟩, ⟨16, 625000000, 770016⟩, ⟨24, 416666667, 1700452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨513, 9190, 33439, 267223⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 626 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 864⟩, ⟨12, 833333334, 1054⟩, ⟨16, 625000000, 1434⟩, ⟨24, 416666667, 2194⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 9890 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17942⟩, ⟨12, 833333334, 21172⟩, ⟨16, 625000000, 25162⟩, ⟨24, 416666667, 36182⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 36425 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 24682⟩, ⟨12, 833333334, 44180⟩, ⟨16, 625000000, 70216⟩, ⟨24, 416666667, 135132⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 225590 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 160420⟩, ⟨12, 833333334, 433134⟩, ⟨16, 625000000, 770016⟩, ⟨24, 416666667, 1700452⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨626, 9890, 36425, 225590⟩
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
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 7384 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 13194⟩, ⟨12, 833333334, 15664⟩, ⟨16, 625000000, 18514⟩, ⟨24, 416666667, 27824⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 27790 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17912⟩, ⟨12, 833333334, 36456⟩, ⟨16, 625000000, 55232⟩, ⟨24, 416666667, 112192⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 182846 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 83048⟩, ⟨12, 833333334, 237280⟩, ⟨16, 625000000, 415240⟩, ⟨24, 416666667, 996576⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨525, 7384, 27790, 182846⟩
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
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 7773 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 13194⟩, ⟨12, 833333334, 15664⟩, ⟨16, 625000000, 18514⟩, ⟨24, 416666667, 27824⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 29415 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 17912⟩, ⟨12, 833333334, 36456⟩, ⟨16, 625000000, 55232⟩, ⟨24, 416666667, 112192⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 152056 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 83048⟩, ⟨12, 833333334, 237280⟩, ⟨16, 625000000, 415240⟩, ⟨24, 416666667, 996576⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨637, 7773, 29415, 152056⟩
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
