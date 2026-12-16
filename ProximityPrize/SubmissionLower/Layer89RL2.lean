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
abbrev u : Bank := ⟨bankAt 2 21120,21120⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 14934, 14934, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 881⟩, 14934, 14934, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨2298, 53830, 203136, 1900800⟩
def ps8 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 91⟩, 46, 2816, 19008, [2404, 2453, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 76⟩, 38, 2816, 19008, [2398, 2420, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 65⟩, 33, 14934, 14934, [2397, 2414, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 31⟩, 16, 14934, 14934, [2396, 2409, 2467, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 14934, 14934, [2438, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 62⟩, 31, 14934, 14934, [2398, 2420, 2517, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 14934, 14934, [2451, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 14934, 14934, [2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 9 3 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨2678, 60100, 231168, 2386560⟩
def ps12 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 110⟩, 55, 2816, 19008, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 91⟩, 46, 3319, 14934, [2395, 2403, 2439, 2597, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 73⟩, 37, 14934, 14934, [2397, 2414, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 38⟩, 19, 14934, 14934, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 14934, 14934, [2407, 2469, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 95⟩, 48, 3319, 14934, [2397, 2415, 2494, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 14934, 14934, [2448, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 14934, 14934, [2616, 2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 10 3 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨3058, 64660, 266976, 2999040⟩
def ps16 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 143⟩, 72, 3319, 14934, [2419, 2535, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 117⟩, 59, 3687, 14934, [2395, 2404, 2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 109⟩, 55, 4224, 19008, [2397, 2414, 2489, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 90⟩, 45, 14934, 14934, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 56⟩, 28, 14934, 14934, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 17⟩, 9, 14934, 14934, [2395, 2404, 2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 14934, 14934, [2462, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 119⟩, 60, 3755, 19008, [2398, 2420, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 43⟩, 22, 14934, 14934, [2395, 2404, 2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 14934, 14934, [2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 14934, 14934, [2421, 2545, 2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 12 3 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨4112, 93190, 375744, 4815360⟩
def ps24 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 229⟩, 115, 4179, 14934, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 189⟩, 95, 4693, 19008, [2396, 2409, 2466, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 167⟩, 84, 19008, 19008, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 142⟩, 71, 14934, 14934, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 110⟩, 55, 14934, 14934, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 74⟩, 37, 14934, 14934, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨15, 1, 34⟩, 17, 14934, 14934, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨16, 1, 1⟩, 1, 14934, 14934, [2410, 2485, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 205⟩, 103, 4224, 19008, [2395, 2404, 2444, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 139⟩, 70, 14934, 14934, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 2, 51⟩, 26, 14934, 14934, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨15, 2, 1⟩, 1, 14934, 14934, [2432, 2607, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 158⟩, 79, 17130, 19008, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 3, 1⟩, 1, 14934, 14934, [2415, 2513, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 14934, 14934, [2403, 2447, 2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 16 4 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 20202,20202⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 14285, 14285, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 842⟩, 14285, 14285, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨1054, 26472, 53364, 666666⟩
def ps8 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 34⟩, 17, 14285, 14285, [2397, 2415, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 16⟩, 8, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 14285, 14285, [2411, 2491, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 14285, 14285, [2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 3 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1434, 30842, 81672, 1131312⟩
def ps12 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 57⟩, 29, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 41⟩, 21, 14285, 14285, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 23⟩, 12, 14285, 14285, [2396, 2409, 2466, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 2⟩, 1, 14285, 14285, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 14285, 14285, [2471, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 14285, 14285, [2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 5 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1624, 36352, 111378, 1717170⟩
def ps16 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 86⟩, 43, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 71⟩, 36, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 54⟩, 27, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 35⟩, 18, 14285, 14285, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 13⟩, 7, 14285, 14285, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 14285, 14285, [2432, 2607, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 14285, 14285, [2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 6 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2384, 50982, 197574, 3272724⟩
def ps24 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 163⟩, 82, 18182, 18182, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 140⟩, 70, 18182, 18182, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 126⟩, 63, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 109⟩, 55, 14285, 14285, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 89⟩, 45, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 66⟩, 33, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 39⟩, 20, 14285, 14285, [2395, 2403, 2439, 2597, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨9, 1, 6⟩, 3, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨10, 1, 1⟩, 1, 14285, 14285, [2444, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 16⟩, 8, 14285, 14285, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 2, 1⟩, 1, 14285, 14285, [2398, 2420, 2517, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 14285, 14285, [2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 10 3 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 16882,16882⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 11937, 11937, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 704⟩, 11937, 11937, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨1054, 21822, 44996, 438932⟩
def ps8 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 27⟩, 14, 11937, 11937, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 27⟩, 14, 11937, 11937, [2426, 2573, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 27⟩, 14, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 14⟩, 7, 11937, 11937, [2398, 2420, 2517, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 14⟩, 7, 11937, 11937, [2405, 2458, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 1⟩, 1, 11937, 11937, [2409, 2480, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 1⟩, 1, 11937, 11937, [2426, 2573, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11937, 11937, [2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 3 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1434, 25622, 69256, 776572⟩
def ps12 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 47⟩, 24, 11937, 11937, [2396, 2409, 2467, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 47⟩, 24, 11937, 11937, [2424, 2562, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 47⟩, 24, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 34⟩, 17, 11937, 11937, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 34⟩, 17, 11937, 11937, [2398, 2420, 2517, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 20⟩, 10, 11937, 11937, [2398, 2420, 2517, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 20⟩, 10, 11937, 11937, [2409, 2480, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 3⟩, 2, 11937, 11937, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 3⟩, 2, 11937, 11937, [2417, 2524, 2619]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 11937, 11937, [2421, 2546, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11937, 11937, [2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 5 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1624, 30182, 94778, 1181740⟩
def ps16 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 71⟩, 36, 11937, 11937, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 71⟩, 36, 11937, 11937, [2418, 2529, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 71⟩, 36, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 46⟩, 23, 11937, 11937, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 46⟩, 23, 11937, 11937, [2401, 2437, 2596, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 31⟩, 16, 11937, 11937, [2396, 2409, 2467, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 31⟩, 16, 11937, 11937, [2411, 2491, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 13⟩, 7, 11937, 11937, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 13⟩, 7, 11937, 11937, [2419, 2535, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨6, 1, 1⟩, 1, 11937, 11937, [2397, 2414, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 11937, 11937, [2543, 2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 6 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2384, 42912, 171742, 2312834⟩
def ps24 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 138⟩, 69, 15194, 15194, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 138⟩, 69, 11937, 11937, [2401, 2436, 2591, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 138⟩, 69, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 109⟩, 55, 11937, 11937, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 109⟩, 55, 11937, 11937, [2420, 2541, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 109⟩, 55, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 96⟩, 48, 11937, 11937, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 96⟩, 48, 11937, 11937, [2400, 2431, 2568, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 81⟩, 41, 11937, 11937, [2396, 2409, 2466, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 81⟩, 41, 11937, 11937, [2408, 2475, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 63⟩, 32, 11937, 11937, [2395, 2403, 2439, 2597, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 63⟩, 32, 11937, 11937, [2416, 2519, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨8, 1, 42⟩, 21, 11937, 11937, [2394, 2398, 2416, 2496, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨8, 1, 42⟩, 21, 11937, 11937, [2425, 2568, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨9, 1, 18⟩, 9, 11937, 11937, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨9, 1, 18⟩, 9, 11937, 11937, [2434, 2618, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨10, 1, 1⟩, 1, 11937, 11937, [2398, 2420, 2517, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨10, 1, 1⟩, 1, 11937, 11937, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 27⟩, 14, 11937, 11937, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 2, 27⟩, 14, 11937, 11937, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 2, 1⟩, 1, 11937, 11937, [2399, 2425, 2540, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 2, 1⟩, 1, 11937, 11937, [2405, 2458, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 11937, 11937, [2552, 2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 10 3 ps24 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 2 12830,12830⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨37, 0, 1⟩, 9072, 9072, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 535⟩, 9072, 9072, [2619]⟩
theorem ordok : OrdinaryOK u 24 prA prB := by decide +kernel
abbrev c8 : Four := ⟨1054, 16440, 33436, 243770⟩
def ps8 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 20⟩, 10, 9072, 9072, [2398, 2421, 2522, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 20⟩, 10, 9072, 9072, [2408, 2475, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 20⟩, 10, 9072, 9072, [2406, 2464, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 20⟩, 10, 9072, 9072, [2484, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 10⟩, 5, 9072, 9072, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 10⟩, 5, 9072, 9072, [2412, 2496, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 10⟩, 5, 9072, 9072, [2418, 2530, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 10⟩, 5, 9072, 9072, [2514, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 9072, 9072, [2404, 2453, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 9072, 9072, [2429, 2590, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 9072, 9072, [2415, 2513, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9072, 9072, [2619]⟩]
theorem ok8 : Entries4 u 8 5 ps8 := by decide +kernel
theorem guard8 : ∀e∈es, Guard4 u c8 3 2 ps8 e := by decide +kernel
theorem go8 : u.Fit 8 := by decide +kernel
abbrev c12 : Four := ⟨1434, 19100, 53912, 423390⟩
def ps12 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 34⟩, 17, 9072, 9072, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 34⟩, 17, 9072, 9072, [2402, 2441, 2614, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 34⟩, 17, 9072, 9072, [2396, 2409, 2466, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 34⟩, 17, 9072, 9072, [2467, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 25⟩, 13, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 25⟩, 13, 9072, 9072, [2407, 2469, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 25⟩, 13, 9072, 9072, [2409, 2479, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 25⟩, 13, 9072, 9072, [2495, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 16⟩, 8, 9072, 9072, [2398, 2421, 2522, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 16⟩, 8, 9072, 9072, [2418, 2529, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 16⟩, 8, 9072, 9072, [2399, 2425, 2540, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 16⟩, 8, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 4⟩, 2, 9072, 9072, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 4⟩, 2, 9072, 9072, [2422, 2551, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 4⟩, 2, 9072, 9072, [2414, 2508, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 4⟩, 2, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 9072, 9072, [2441, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨5, 1, 1⟩, 1, 9072, 9072, [2413, 2502, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 1⟩, 1, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9072, 9072, [2509, 2619]⟩]
theorem ok12 : Entries4 u 12 5 ps12 := by decide +kernel
theorem guard12 : ∀e∈es, Guard4 u c12 5 2 ps12 e := by decide +kernel
theorem go12 : u.Fit 12 := by decide +kernel
abbrev c16 : Four := ⟨1624, 22710, 75382, 667160⟩
def ps16 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 53⟩, 27, 9072, 9072, [2398, 2420, 2517, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 53⟩, 27, 9072, 9072, [2399, 2426, 2545, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 53⟩, 27, 9072, 9072, [2421, 2546, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 53⟩, 27, 9072, 9072, [2425, 2568, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 53⟩, 27, 9072, 9072, [2528, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 36⟩, 18, 9072, 9072, [2397, 2414, 2490, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 36⟩, 18, 9072, 9072, [2410, 2486, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 36⟩, 18, 9072, 9072, [2414, 2508, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 36⟩, 18, 9072, 9072, [2504, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 26⟩, 13, 9072, 9072, [2397, 2415, 2494, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 26⟩, 13, 9072, 9072, [2417, 2524, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 26⟩, 13, 9072, 9072, [2402, 2442, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 26⟩, 13, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 14⟩, 7, 9072, 9072, [2395, 2404, 2443, 2615, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 14⟩, 7, 9072, 9072, [2423, 2557, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 14⟩, 7, 9072, 9072, [2420, 2540, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 14⟩, 7, 9072, 9072, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 1⟩, 1, 9072, 9072, [2396, 2409, 2467, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨6, 1, 1⟩, 1, 9072, 9072, [2402, 2442, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 9072, 9072, [2501, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 9072, 9072, [2423, 2556, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 9072, 9072, [2619]⟩]
theorem ok16 : Entries4 u 16 5 ps16 := by decide +kernel
theorem guard16 : ∀e∈es, Guard4 u c16 6 2 ps16 e := by decide +kernel
theorem go16 : u.Fit 16 := by decide +kernel
abbrev c24 : Four := ⟨2574, 33730, 143248, 1411300⟩
def ps24 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 111⟩, 56, 9072, 9072, [2403, 2447, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 111⟩, 56, 9072, 9072, [2396, 2409, 2466, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 111⟩, 56, 9072, 9072, [2406, 2463, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 111⟩, 56, 9072, 9072, [2399, 2426, 2545, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 111⟩, 56, 9072, 9072, [2468, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 89⟩, 45, 9072, 9072, [2396, 2409, 2467, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 89⟩, 45, 9072, 9072, [2399, 2426, 2545, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 89⟩, 45, 9072, 9072, [2395, 2404, 2444, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 89⟩, 45, 9072, 9072, [2457, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 71⟩, 36, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 71⟩, 36, 9072, 9072, [2407, 2469, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 71⟩, 36, 9072, 9072, [2416, 2518, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 71⟩, 36, 9072, 9072, [2496, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 61⟩, 31, 9072, 9072, [2395, 2404, 2444, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 61⟩, 31, 9072, 9072, [2415, 2513, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 61⟩, 31, 9072, 9072, [2409, 2480, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 61⟩, 31, 9072, 9072, [2585, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 48⟩, 24, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 48⟩, 24, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 48⟩, 24, 9072, 9072, [2462, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 33⟩, 17, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 33⟩, 17, 9072, 9072, [2401, 2436, 2591, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 33⟩, 17, 9072, 9072, [2477, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨10, 1, 16⟩, 8, 9072, 9072, [2394, 2399, 2421, 2518, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨10, 1, 16⟩, 8, 9072, 9072, [2408, 2475, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨10, 1, 16⟩, 8, 9072, 9072, [2491, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨11, 1, 1⟩, 1, 9072, 9072, [2403, 2448, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨11, 1, 1⟩, 1, 9072, 9072, [2404, 2452, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨11, 1, 1⟩, 1, 9072, 9072, [2580, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 43⟩, 22, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 43⟩, 22, 9072, 9072, [2400, 2431, 2568, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 43⟩, 22, 9072, 9072, [2397, 2415, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 43⟩, 22, 9072, 9072, [2441, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 2, 1⟩, 1, 9072, 9072, [2414, 2507, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨7, 2, 1⟩, 1, 9072, 9072, [2409, 2480, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨7, 2, 1⟩, 1, 9072, 9072, [2453, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 9072, 9072, [2394, 2398, 2416, 2495, 2619]⟩]
theorem ok24 : Entries4 u 24 5 ps24 := by decide +kernel
theorem guard24 : ∀e∈es, Guard4 u c24 11 3 ps24 e := by decide +kernel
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
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 749 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2298⟩, ⟨12, 833333334, 2678⟩, ⟨16, 625000000, 3058⟩, ⟨24, 416666667, 4112⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 17065 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 53830⟩, ⟨12, 833333334, 60100⟩, ⟨16, 625000000, 64660⟩, ⟨24, 416666667, 93190⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 70636 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 203136⟩, ⟨12, 833333334, 231168⟩, ⟨16, 625000000, 266976⟩, ⟨24, 416666667, 375744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 719965 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1900800⟩, ⟨12, 833333334, 2386560⟩, ⟨16, 625000000, 2999040⟩, ⟨24, 416666667, 4815360⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨749, 17065, 70636, 719965⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 853 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 2298⟩, ⟨12, 833333334, 2678⟩, ⟨16, 625000000, 3058⟩, ⟨24, 416666667, 4112⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 17590 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 53830⟩, ⟨12, 833333334, 60100⟩, ⟨16, 625000000, 64660⟩, ⟨24, 416666667, 93190⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 72719 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 203136⟩, ⟨12, 833333334, 231168⟩, ⟨16, 625000000, 266976⟩, ⟨24, 416666667, 375744⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 614177 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1900800⟩, ⟨12, 833333334, 2386560⟩, ⟨16, 625000000, 2999040⟩, ⟨24, 416666667, 4815360⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨853, 17590, 72719, 614177⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg20
namespace Reg21
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 538 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 12133 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 26472⟩, ⟨12, 833333334, 30842⟩, ⟨16, 625000000, 36352⟩, ⟨24, 416666667, 50982⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 45373 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 53364⟩, ⟨12, 833333334, 81672⟩, ⟨16, 625000000, 111378⟩, ⟨24, 416666667, 197574⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 502560 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 666666⟩, ⟨12, 833333334, 1131312⟩, ⟨16, 625000000, 1717170⟩, ⟨24, 416666667, 3272724⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨538, 12133, 45373, 502560⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 642 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 12595 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 26472⟩, ⟨12, 833333334, 30842⟩, ⟨16, 625000000, 36352⟩, ⟨24, 416666667, 50982⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 47178 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 53364⟩, ⟨12, 833333334, 81672⟩, ⟨16, 625000000, 111378⟩, ⟨24, 416666667, 197574⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 401370 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 666666⟩, ⟨12, 833333334, 1131312⟩, ⟨16, 625000000, 1717170⟩, ⟨24, 416666667, 3272724⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨642, 12595, 47178, 401370⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg21
namespace Reg22
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 538 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 10579 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 21822⟩, ⟨12, 833333334, 25622⟩, ⟨16, 625000000, 30182⟩, ⟨24, 416666667, 42912⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 40281 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 44996⟩, ⟨12, 833333334, 69256⟩, ⟨16, 625000000, 94778⟩, ⟨24, 416666667, 171742⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 390004 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 438932⟩, ⟨12, 833333334, 776572⟩, ⟨16, 625000000, 1181740⟩, ⟨24, 416666667, 2312834⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨538, 10579, 40281, 390004⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 642 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 10808 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 21822⟩, ⟨12, 833333334, 25622⟩, ⟨16, 625000000, 30182⟩, ⟨24, 416666667, 42912⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 41078 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 44996⟩, ⟨12, 833333334, 69256⟩, ⟨16, 625000000, 94778⟩, ⟨24, 416666667, 171742⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 305443 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 438932⟩, ⟨12, 833333334, 776572⟩, ⟨16, 625000000, 1181740⟩, ⟨24, 416666667, 2312834⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨642, 10808, 41078, 305443⟩
theorem L11 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 11) (N11.get j) := by
  fin_cases j
  · exact L11_0
  · exact L11_1
  · exact L11_2
  · exact L11_3
end Reg22
namespace Reg23
theorem L8_0 : Ledger u 5 24 es 0 28 (freeShape 8) 541 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2574⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_1 : Ledger u 5 24 es 1 28 (freeShape 8) 8712 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16440⟩, ⟨12, 833333334, 19100⟩, ⟨16, 625000000, 22710⟩, ⟨24, 416666667, 33730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_2 : Ledger u 5 24 es 2 28 (freeShape 8) 34039 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 33436⟩, ⟨12, 833333334, 53912⟩, ⟨16, 625000000, 75382⟩, ⟨24, 416666667, 143248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L8_3 : Ledger u 5 24 es 3 28 (freeShape 8) 270682 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 243770⟩, ⟨12, 833333334, 423390⟩, ⟨16, 625000000, 667160⟩, ⟨24, 416666667, 1411300⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N8 : Four := ⟨541, 8712, 34039, 270682⟩
theorem L8 (j:Fin 4): Ledger u 5 24 es j 28 (freeShape 8) (N8.get j) := by
  fin_cases j
  · exact L8_0
  · exact L8_1
  · exact L8_2
  · exact L8_3
theorem L11_0 : Ledger u 5 24 es 0 28 (freeShape 11) 646 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 1054⟩, ⟨12, 833333334, 1434⟩, ⟨16, 625000000, 1624⟩, ⟨24, 416666667, 2574⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_1 : Ledger u 5 24 es 1 28 (freeShape 11) 8658 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 16440⟩, ⟨12, 833333334, 19100⟩, ⟨16, 625000000, 22710⟩, ⟨24, 416666667, 33730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_2 : Ledger u 5 24 es 2 28 (freeShape 11) 33606 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 33436⟩, ⟨12, 833333334, 53912⟩, ⟨16, 625000000, 75382⟩, ⟨24, 416666667, 143248⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
theorem L11_3 : Ledger u 5 24 es 3 28 (freeShape 11) 206417 := by
  refine ⟨⟨10000000000, 2000000000, [⟨8, 1250000000, 243770⟩, ⟨12, 833333334, 423390⟩, ⟨16, 625000000, 667160⟩, ⟨24, 416666667, 1411300⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c8, ps8, _, _, rfl, ok8, guard8, go8, by decide, by decide⟩
  · exact ⟨by decide +kernel, c12, ps12, _, _, rfl, ok12, guard12, go12, by decide, by decide⟩
  · exact ⟨by decide +kernel, c16, ps16, _, _, rfl, ok16, guard16, go16, by decide, by decide⟩
  · exact ⟨by decide +kernel, c24, ps24, _, _, rfl, ok24, guard24, go24, by decide, by decide⟩
def N11 : Four := ⟨646, 8658, 33606, 206417⟩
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
