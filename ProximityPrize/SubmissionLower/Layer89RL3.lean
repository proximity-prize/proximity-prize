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
namespace Reg30
abbrev u : Bank := ⟨bankAt 3 46538,46538⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 32907, 32907, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 763⟩, 32907, 32907, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨4579, 102190, 393778, 3443812⟩
def ps27 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 75⟩, 38, 5454, 42722, [2417, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 59⟩, 30, 7817, 41996, [2413, 2459, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 35⟩, 18, 32907, 33816, [2430, 2541, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 32726, 33088, [2444, 2610, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 22⟩, 11, 33088, 33088, [2403, 2411, 2441, 2555, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 32726, 33088, [2460, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 32907, 32907, [2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 11 3 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨5252, 117814, 446241, 4188420⟩
def ps36 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 91⟩, 46, 5998, 42359, [2429, 2536, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 85⟩, 43, 7452, 41814, [2512, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 62⟩, 31, 39088, 39088, [2408, 2434, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 38⟩, 19, 33270, 33270, [2441, 2595, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 32726, 33088, [2445, 2615, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 58⟩, 29, 34725, 34725, [2406, 2425, 2497, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 32726, 33088, [2459, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 32907, 32907, [2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 13 3 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨6120, 134306, 524379, 5212256⟩
def ps47 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 113⟩, 57, 6544, 41996, [2411, 2449, 2593, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 101⟩, 51, 8362, 41450, [2467, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 78⟩, 39, 39088, 39088, [2407, 2430, 2517, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 54⟩, 27, 33453, 33453, [2431, 2546, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 30⟩, 15, 32907, 32907, [2467, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 32726, 33088, [2497, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 96⟩, 48, 8180, 41632, [2405, 2421, 2481, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 32726, 33088, [2423, 2507, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 32907, 32907, [2564, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 15 4 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨7422, 157842, 661767, 7353004⟩
def ps61 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 159⟩, 80, 7816, 41450, [2410, 2444, 2573, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 147⟩, 74, 9635, 40724, [2470, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 124⟩, 62, 40542, 40542, [2407, 2430, 2517, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 100⟩, 50, 35997, 35997, [2410, 2444, 2573, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 76⟩, 38, 33634, 33634, [2427, 2526, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 53⟩, 27, 32907, 33270, [2452, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 29⟩, 15, 32907, 33088, [2480, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 32907, 32907, [2503, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 150⟩, 75, 8907, 41086, [2441, 2595, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 2, 1⟩, 1, 32907, 32907, [2408, 2434, 2533, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 43⟩, 22, 32907, 33089, [2403, 2410, 2437, 2539, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 3, 1⟩, 1, 32907, 32907, [2454, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 32907, 32907, [2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 18 4 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg30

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
namespace Reg31
abbrev u : Bank := ⟨bankAt 3 36852,36852⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 26058, 26058, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 605⟩, 26058, 26058, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 41192, 56602, 368520⟩
def ps27 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 11⟩, 6, 26058, 26058, [2405, 2420, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 26058, 26058, [2426, 2521, 2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 48570, 99379, 995004⟩
def ps36 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 28⟩, 14, 26202, 26202, [2406, 2424, 2493, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 14⟩, 7, 26058, 26058, [2404, 2416, 2461, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 26058, 26058, [2414, 2464, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 26058, 26058, [2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3277, 59420, 165183, 1916304⟩
def ps47 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 53⟩, 27, 26634, 26634, [2403, 2410, 2437, 2539, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 47⟩, 24, 26489, 26489, [2428, 2531, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 28⟩, 14, 26201, 26201, [2410, 2444, 2573, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 10⟩, 5, 26058, 26058, [2404, 2415, 2457, 2615, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 26058, 26058, [2434, 2561, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 26058, 26058, [2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4579, 78516, 268512, 3537792⟩
def ps61 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 97⟩, 49, 29657, 29657, [2407, 2429, 2513, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 80⟩, 40, 27353, 27353, [2424, 2511, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 62⟩, 31, 26490, 26490, [2411, 2449, 2593, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 43⟩, 22, 26202, 26202, [2402, 2406, 2421, 2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 25⟩, 13, 26058, 26058, [2403, 2411, 2441, 2555, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 6⟩, 3, 26058, 26058, [2409, 2439, 2553, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 1⟩, 1, 26058, 26058, [2454, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 12⟩, 6, 26058, 26058, [2516, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 26058, 26058, [2550, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 26058, 26058, [2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 11 3 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg31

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
namespace Reg32
abbrev u : Bank := ⟨bankAt 3 30394,30394⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 21491, 21491, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 499⟩, 21491, 21491, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 33866, 46194, 243152⟩
def ps27 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 9⟩, 5, 21609, 21609, [2405, 2420, 2477, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 9⟩, 5, 21491, 21491, [2424, 2512, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 9⟩, 5, 21491, 21491, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 1⟩, 1, 21491, 21491, [2423, 2507, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 1⟩, 1, 21491, 21491, [2413, 2459, 2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 39942, 82513, 668668⟩
def ps36 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 23⟩, 12, 21846, 21846, [2407, 2430, 2517, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 23⟩, 12, 21610, 21610, [2423, 2507, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 23⟩, 12, 21491, 21491, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 12⟩, 6, 21610, 21610, [2405, 2420, 2477, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 12⟩, 6, 21491, 21491, [2428, 2531, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 12⟩, 6, 21491, 21491, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 1⟩, 1, 21491, 21491, [2409, 2440, 2557, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 1⟩, 1, 21491, 21491, [2406, 2425, 2497, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 21491, 21491, [2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3277, 49056, 141326, 1306942⟩
def ps47 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 44⟩, 22, 22559, 22559, [2407, 2429, 2513, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 44⟩, 22, 21966, 21966, [2418, 2483, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 44⟩, 22, 21610, 21610, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 41⟩, 21, 22084, 22084, [2405, 2420, 2477, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 41⟩, 21, 21610, 21610, [2562, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 26⟩, 13, 21728, 21728, [2417, 2478, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 26⟩, 13, 21609, 21609, [2407, 2430, 2517, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 11⟩, 6, 21609, 21609, [2406, 2425, 2497, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 11⟩, 6, 21491, 21491, [2405, 2421, 2481, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 1⟩, 1, 21491, 21491, [2422, 2502, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 1⟩, 1, 21491, 21491, [2430, 2541, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 21491, 21491, [2571, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4579, 64680, 233714, 2401126⟩
def ps61 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 80⟩, 40, 24459, 24459, [2407, 2430, 2517, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 80⟩, 40, 23390, 23390, [2410, 2444, 2573, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 80⟩, 40, 21965, 21965, [2619]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 1, 73⟩, 37, 23035, 23035, [2411, 2449, 2593, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 73⟩, 37, 21847, 21847, [2547, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 57⟩, 29, 22441, 22441, [2420, 2492, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 57⟩, 29, 21846, 21846, [2407, 2430, 2517, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 42⟩, 21, 21965, 21965, [2409, 2439, 2553, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 42⟩, 21, 21610, 21610, [2405, 2420, 2477, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 27⟩, 14, 21728, 21728, [2405, 2420, 2477, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 27⟩, 14, 21491, 21491, [2410, 2444, 2574, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 11⟩, 6, 21609, 21609, [2404, 2416, 2461, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 11⟩, 6, 21491, 21491, [2420, 2493, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨8, 1, 1⟩, 1, 21491, 21491, [2404, 2416, 2461, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 1⟩, 1, 21491, 21491, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 9⟩, 5, 21491, 21491, [2419, 2488, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 2, 1⟩, 1, 21491, 21491, [2452, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 21491, 21491, [2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 11 3 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg32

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
namespace Reg33
abbrev u : Bank := ⟨bankAt 3 22786,22786⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 16111, 16111, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 374⟩, 16111, 16111, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨1975, 25390, 34636, 136716⟩
def ps27 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 7⟩, 4, 16556, 16556, [2410, 2445, 2577, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 7⟩, 4, 16289, 16289, [2406, 2425, 2497, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 7⟩, 4, 16200, 16200, [2423, 2506, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 7⟩, 4, 16111, 16111, [2419, 2487, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 7⟩, 4, 16111, 16111, [2515, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 16378, 16378, [2420, 2492, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 1⟩, 1, 16200, 16200, [2421, 2497, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 1⟩, 1, 16111, 16111, [2410, 2444, 2573, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 1⟩, 1, 16111, 16111, [2475, 2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2409, 29730, 61372, 364576⟩
def ps36 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 17⟩, 9, 16912, 16912, [2412, 2454, 2613, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 17⟩, 9, 16556, 16556, [2404, 2415, 2457, 2616, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 17⟩, 9, 16378, 16378, [2418, 2482, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 17⟩, 9, 16200, 16200, [2411, 2449, 2593, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 17⟩, 9, 16111, 16111, [2502, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 9⟩, 5, 16556, 16556, [2404, 2416, 2461, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 9⟩, 5, 16289, 16289, [2403, 2410, 2437, 2539, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨2, 1, 9⟩, 5, 16200, 16200, [2423, 2507, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨2, 1, 9⟩, 5, 16111, 16111, [2425, 2516, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 9⟩, 5, 16111, 16111, [2530, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 16378, 16378, [2403, 2410, 2437, 2539, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 16200, 16200, [2408, 2435, 2537, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 1⟩, 1, 16111, 16111, [2403, 2410, 2437, 2539, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 1⟩, 1, 16111, 16111, [2480, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 16111, 16111, [2516, 2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3711, 37108, 115905, 751938⟩
def ps47 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 34⟩, 17, 17713, 17713, [2419, 2488, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 34⟩, 17, 17090, 17090, [2405, 2420, 2477, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 34⟩, 17, 16645, 16645, [2414, 2463, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 34⟩, 17, 16378, 16378, [2402, 2406, 2421, 2478, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 34⟩, 17, 16200, 16200, [2483, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 25⟩, 13, 17001, 17001, [2437, 2575, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 25⟩, 13, 16556, 16556, [2433, 2556, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 25⟩, 13, 16289, 16289, [2419, 2488, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 25⟩, 13, 16111, 16111, [2478, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 13⟩, 7, 16556, 16556, [2414, 2464, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 13⟩, 7, 16289, 16289, [2419, 2488, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 13⟩, 7, 16200, 16200, [2415, 2468, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 13⟩, 7, 16111, 16111, [2492, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 2⟩, 1, 16289, 16289, [2404, 2416, 2461, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 2⟩, 1, 16200, 16200, [2417, 2478, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 2⟩, 1, 16111, 16111, [2423, 2507, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 2⟩, 1, 16111, 16111, [2514, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 1⟩, 1, 16289, 16289, [2444, 2609, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨6, 1, 1⟩, 1, 16111, 16111, [2427, 2526, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨6, 1, 1⟩, 1, 16111, 16111, [2487, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 16111, 16111, [2430, 2541, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 16111, 16111, [2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 9 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨5013, 50996, 198088, 1481090⟩
def ps61 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 66⟩, 33, 17802, 17802, [2428, 2532, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 66⟩, 33, 17535, 17535, [2409, 2440, 2557, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 66⟩, 33, 17268, 17268, [2410, 2444, 2573, 2619]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 66⟩, 33, 16912, 16912, [2423, 2507, 2619]⟩, ⟨⟨6, 1, 9⟩, ⟨1, 1, 66⟩, 33, 16645, 16645, [2442, 2599, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 66⟩, 33, 16378, 16378, [2451, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 55⟩, 28, 17446, 17446, [2446, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 55⟩, 28, 17001, 17001, [2437, 2575, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 55⟩, 28, 16556, 16556, [2419, 2488, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 55⟩, 28, 16200, 16200, [2465, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 43⟩, 22, 17179, 17179, [2425, 2516, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 43⟩, 22, 16734, 16734, [2423, 2507, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨5, 1, 43⟩, 22, 16378, 16378, [2414, 2463, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨5, 1, 43⟩, 22, 16200, 16200, [2472, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 32⟩, 16, 16823, 16823, [2413, 2458, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 32⟩, 16, 16467, 16467, [2418, 2483, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 32⟩, 16, 16200, 16200, [2417, 2478, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 32⟩, 16, 16111, 16111, [2486, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 20⟩, 10, 16467, 16467, [2403, 2411, 2441, 2554, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 20⟩, 10, 16289, 16289, [2416, 2473, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨7, 1, 20⟩, 10, 16200, 16200, [2424, 2511, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨7, 1, 20⟩, 10, 16111, 16111, [2500, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 9⟩, 5, 16289, 16289, [2403, 2411, 2441, 2554, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨8, 1, 9⟩, 5, 16200, 16200, [2423, 2507, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨8, 1, 9⟩, 5, 16111, 16111, [2414, 2463, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 9⟩, 5, 16111, 16111, [2584, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 1⟩, 1, 16200, 16200, [2417, 2477, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 1⟩, 1, 16111, 16111, [2413, 2459, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 1⟩, 1, 16111, 16111, [2474, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 13⟩, 7, 16289, 16289, [2430, 2541, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 13⟩, 7, 16200, 16200, [2427, 2526, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 2, 13⟩, 7, 16111, 16111, [2414, 2464, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 2, 13⟩, 7, 16111, 16111, [2444, 2609, 2619]⟩, ⟨⟨2, 1, 25⟩, ⟨5, 2, 1⟩, 1, 16200, 16200, [2419, 2488, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 2, 1⟩, 1, 16111, 16111, [2432, 2551, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 2, 1⟩, 1, 16111, 16111, [2547, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 16111, 16111, [2449, 2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 12 3 ps61 e := by decide +kernel
theorem go61 : u.Fit 61 := by decide +kernel
end Reg33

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
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 8723 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 102190⟩, ⟨36, 277777778, 117814⟩, ⟨47, 212765958, 134306⟩, ⟨61, 163934427, 157842⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 36923 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 393778⟩, ⟨36, 277777778, 446241⟩, ⟨47, 212765958, 524379⟩, ⟨61, 163934427, 661767⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 301141 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3443812⟩, ⟨36, 277777778, 4188420⟩, ⟨47, 212765958, 5212256⟩, ⟨61, 163934427, 7353004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨430, 8723, 36923, 301141⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 360 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4579⟩, ⟨36, 277777778, 5252⟩, ⟨47, 212765958, 6120⟩, ⟨61, 163934427, 7422⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 14520 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 102190⟩, ⟨36, 277777778, 117814⟩, ⟨47, 212765958, 134306⟩, ⟨61, 163934427, 157842⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 63552 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 393778⟩, ⟨36, 277777778, 446241⟩, ⟨47, 212765958, 524379⟩, ⟨61, 163934427, 661767⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 1026004 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3443812⟩, ⟨36, 277777778, 4188420⟩, ⟨47, 212765958, 5212256⟩, ⟨61, 163934427, 7353004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨360, 14520, 63552, 1026004⟩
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
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5844 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 41192⟩, ⟨36, 277777778, 48570⟩, ⟨47, 212765958, 59420⟩, ⟨61, 163934427, 78516⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 22691 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 56602⟩, ⟨36, 277777778, 99379⟩, ⟨47, 212765958, 165183⟩, ⟨61, 163934427, 268512⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 166477 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 368520⟩, ⟨36, 277777778, 995004⟩, ⟨47, 212765958, 1916304⟩, ⟨61, 163934427, 3537792⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨344, 5844, 22691, 166477⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 273 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 11841 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 41192⟩, ⟨36, 277777778, 48570⟩, ⟨47, 212765958, 59420⟩, ⟨61, 163934427, 78516⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 50181 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 56602⟩, ⟨36, 277777778, 99379⟩, ⟨47, 212765958, 165183⟩, ⟨61, 163934427, 268512⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 740474 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 368520⟩, ⟨36, 277777778, 995004⟩, ⟨47, 212765958, 1916304⟩, ⟨61, 163934427, 3537792⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨273, 11841, 50181, 740474⟩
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
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5072 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 33866⟩, ⟨36, 277777778, 39942⟩, ⟨47, 212765958, 49056⟩, ⟨61, 163934427, 64680⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 19969 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 46194⟩, ⟨36, 277777778, 82513⟩, ⟨47, 212765958, 141326⟩, ⟨61, 163934427, 233714⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 130951 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 243152⟩, ⟨36, 277777778, 668668⟩, ⟨47, 212765958, 1306942⟩, ⟨61, 163934427, 2401126⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨344, 5072, 19969, 130951⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 273 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3277⟩, ⟨61, 163934427, 4579⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 11204 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 33866⟩, ⟨36, 277777778, 39942⟩, ⟨47, 212765958, 49056⟩, ⟨61, 163934427, 64680⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 48032 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 46194⟩, ⟨36, 277777778, 82513⟩, ⟨47, 212765958, 141326⟩, ⟨61, 163934427, 233714⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 604360 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 243152⟩, ⟨36, 277777778, 668668⟩, ⟨47, 212765958, 1306942⟩, ⟨61, 163934427, 2401126⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨273, 11204, 48032, 604360⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg32
namespace Reg33
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 349 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 4180 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 25390⟩, ⟨36, 277777778, 29730⟩, ⟨47, 212765958, 37108⟩, ⟨61, 163934427, 50996⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 16801 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 34636⟩, ⟨36, 277777778, 61372⟩, ⟨47, 212765958, 115905⟩, ⟨61, 163934427, 198088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 93385 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 136716⟩, ⟨36, 277777778, 364576⟩, ⟨47, 212765958, 751938⟩, ⟨61, 163934427, 1481090⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨349, 4180, 16801, 93385⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 278 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1975⟩, ⟨36, 277777778, 2409⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 10468 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 25390⟩, ⟨36, 277777778, 29730⟩, ⟨47, 212765958, 37108⟩, ⟨61, 163934427, 50996⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 45539 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 34636⟩, ⟨36, 277777778, 61372⟩, ⟨47, 212765958, 115905⟩, ⟨61, 163934427, 198088⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 448294 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 136716⟩, ⟨36, 277777778, 364576⟩, ⟨47, 212765958, 751938⟩, ⟨61, 163934427, 1481090⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨278, 10468, 45539, 448294⟩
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
