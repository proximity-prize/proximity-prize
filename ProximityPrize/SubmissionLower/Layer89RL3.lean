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
abbrev u : Bank := ⟨bankAt 3 56038,56038⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 39624, 39624, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 919⟩, 39624, 39624, [2659]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨4769, 122472, 459648, 4258888⟩
def ps27 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 77⟩, 39, 5691, 51881, [2425, 2467, 2631, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 61⟩, 31, 7661, 51224, [2419, 2438, 2512, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 33⟩, 17, 39624, 40500, [2419, 2439, 2516, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 1⟩, 1, 39406, 39842, [2466, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 24⟩, 12, 39842, 39842, [2419, 2438, 2512, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩, 1, 39406, 39842, [2483, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 39624, 39624, [2659]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 11 3 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨5470, 140100, 528028, 5043420⟩
def ps36 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 91⟩, 46, 6129, 51662, [2419, 2439, 2516, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 67⟩, 34, 49254, 50130, [2417, 2428, 2471, 2638, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 39⟩, 20, 39624, 40281, [2452, 2601, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 39406, 39842, [2473, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 63⟩, 32, 41593, 43782, [2418, 2434, 2496, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 39406, 39842, [2488, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 39624, 39624, [2659]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 13 3 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨6374, 156372, 616978, 6500408⟩
def ps47 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 117⟩, 59, 7004, 51224, [2435, 2517, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 110⟩, 55, 8537, 50567, [2516, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 83⟩, 42, 48598, 49473, [2419, 2439, 2516, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 55⟩, 28, 39843, 40718, [2446, 2571, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 28⟩, 14, 39624, 39624, [2488, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 1⟩, 1, 39406, 39842, [2536, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 99⟩, 50, 8317, 50786, [2427, 2478, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 39406, 39842, [2459, 2636, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 39624, 39624, [2606, 2659]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 15 4 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨7730, 182126, 761966, 8854004⟩
def ps61 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 159⟩, 80, 8098, 50567, [2418, 2433, 2492, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 153⟩, 77, 9851, 49911, [2501, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 126⟩, 63, 10944, 49693, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 99⟩, 50, 42032, 43344, [2418, 2433, 2491, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 71⟩, 36, 40061, 40499, [2439, 2537, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 44⟩, 22, 39842, 39842, [2469, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 17⟩, 9, 39624, 39624, [2502, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 1⟩, 1, 39624, 39624, [2553, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 155⟩, 78, 9193, 50130, [2472, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 2, 1⟩, 1, 39624, 39624, [2452, 2602, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 32⟩, 16, 39624, 39624, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 3, 1⟩, 1, 39624, 39624, [2501, 2659]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 39624, 39624, [2659]⟩]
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
abbrev u : Bank := ⟨bankAt 3 44004,44004⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 31115, 31115, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 722⟩, 31115, 31115, [2659]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2057, 47620, 60460, 352032⟩
def ps27 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 9⟩, 5, 31115, 31115, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 1⟩, 1, 31115, 31115, [2453, 2607, 2659]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2509, 55756, 108578, 1144104⟩
def ps36 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 27⟩, 14, 31286, 31286, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 11⟩, 6, 31115, 31115, [2416, 2423, 2450, 2555, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 31115, 31115, [2445, 2567, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 31115, 31115, [2659]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3413, 68412, 182187, 2376216⟩
def ps47 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 55⟩, 28, 31974, 31974, [2419, 2438, 2512, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 46⟩, 23, 31459, 31459, [2439, 2536, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 25⟩, 13, 31115, 31115, [2423, 2458, 2594, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 4⟩, 2, 31115, 31115, [2417, 2428, 2471, 2637, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 1⟩, 1, 31115, 31115, [2472, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 31115, 31115, [2659]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4317, 88752, 294072, 4356396⟩
def ps61 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 100⟩, 50, 36272, 36272, [2418, 2434, 2496, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 79⟩, 40, 32490, 32490, [2435, 2517, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 58⟩, 29, 31630, 31630, [2422, 2453, 2574, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 37⟩, 19, 31286, 31286, [2417, 2428, 2471, 2637, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 15⟩, 8, 31115, 31115, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 1⟩, 1, 31115, 31115, [2441, 2547, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 2⟩, 1, 31115, 31115, [2547, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 2, 1⟩, 1, 31115, 31115, [2574, 2659]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 10 3 ps61 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 3 36270,36270⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 25646, 25646, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 595⟩, 25646, 25646, [2659]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2057, 39434, 50669, 253890⟩
def ps27 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 8⟩, 4, 25787, 25787, [2420, 2443, 2532, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 8⟩, 4, 25646, 25646, [2448, 2581, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 8⟩, 4, 25646, 25646, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 1⟩, 1, 25646, 25646, [2423, 2458, 2594, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 1⟩, 1, 25646, 25646, [2627, 2659]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2509, 45762, 91053, 761670⟩
def ps36 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 22⟩, 11, 25929, 25929, [2417, 2428, 2471, 2638, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 22⟩, 11, 25788, 25788, [2442, 2552, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 22⟩, 11, 25646, 25646, [2659]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 10⟩, 5, 25787, 25787, [2419, 2438, 2512, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 10⟩, 5, 25646, 25646, [2418, 2434, 2496, 2659]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 1⟩, 1, 25646, 25646, [2419, 2438, 2512, 2659]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 1⟩, 1, 25646, 25646, [2536, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 25646, 25646, [2659]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3413, 56158, 153308, 1595880⟩
def ps47 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 45⟩, 23, 26920, 26920, [2420, 2443, 2532, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 45⟩, 23, 26212, 26212, [2440, 2542, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 45⟩, 23, 25788, 25788, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨2, 1, 40⟩, 20, 26212, 26212, [2417, 2429, 2476, 2658, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 40⟩, 20, 25788, 25788, [2594, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 22⟩, 11, 25929, 25929, [2425, 2467, 2631, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 22⟩, 11, 25646, 25646, [2427, 2477, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 5⟩, 3, 25646, 25646, [2416, 2423, 2451, 2559, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 5⟩, 3, 25646, 25646, [2427, 2478, 2659]⟩, ⟨⟨2, 1, 7⟩, ⟨5, 1, 1⟩, 1, 25646, 25646, [2420, 2444, 2537, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 1⟩, 1, 25646, 25646, [2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 25646, 25646, [2631, 2659]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4317, 73334, 252589, 2974140⟩
def ps61 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 83⟩, 42, 29755, 29755, [2422, 2453, 2574, 2659]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 83⟩, 42, 28196, 28196, [2433, 2507, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 83⟩, 42, 26212, 26212, [2659]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 1, 70⟩, 35, 27203, 27203, [2418, 2433, 2492, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 1, 70⟩, 35, 26070, 26070, [2578, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 53⟩, 27, 26496, 26496, [2429, 2488, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 53⟩, 27, 25929, 25929, [2429, 2488, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 35⟩, 18, 25929, 25929, [2418, 2434, 2496, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 35⟩, 18, 25787, 25787, [2427, 2478, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 18⟩, 9, 25787, 25787, [2417, 2428, 2471, 2638, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 18⟩, 9, 25646, 25646, [2436, 2521, 2659]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 1⟩, 1, 25646, 25646, [2423, 2458, 2594, 2659]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 1⟩, 1, 25646, 25646, [2452, 2601, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 2⟩, 1, 25646, 25646, [2460, 2642, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 2, 1⟩, 1, 25646, 25646, [2485, 2659]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 10 3 ps61 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 3 26920,26920⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨34, 0, 1⟩, 19035, 19035, [2659]⟩
def prB : Probe := ⟨⟨1, 0, 442⟩, 19035, 19035, [2659]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2057, 29180, 37205, 134600⟩
def ps27 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 6⟩, 3, 19456, 19456, [2422, 2453, 2573, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 6⟩, 3, 19245, 19245, [2426, 2473, 2656, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨1, 1, 6⟩, 3, 19140, 19140, [2418, 2434, 2496, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 6⟩, 3, 19035, 19035, [2485, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 1⟩, 1, 19245, 19245, [2445, 2567, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨2, 1, 1⟩, 1, 19140, 19140, [2416, 2423, 2450, 2555, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨2, 1, 1⟩, 1, 19035, 19035, [2451, 2597, 2659]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 5 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2509, 33700, 68239, 403800⟩
def ps36 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 16⟩, 8, 19876, 19876, [2419, 2439, 2516, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 16⟩, 8, 19455, 19455, [2421, 2448, 2553, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 16⟩, 8, 19245, 19245, [2443, 2557, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 16⟩, 8, 19140, 19140, [2446, 2572, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 16⟩, 8, 19035, 19035, [2552, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 8⟩, 4, 19456, 19456, [2420, 2443, 2532, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 8⟩, 4, 19245, 19245, [2428, 2482, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 8⟩, 4, 19140, 19140, [2424, 2463, 2615, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 8⟩, 4, 19035, 19035, [2501, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 19245, 19245, [2432, 2502, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 19140, 19140, [2446, 2571, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 19035, 19035, [2420, 2443, 2533, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 19035, 19035, [2637, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 19035, 19035, [2585, 2659]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 6 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3413, 41384, 120022, 861440⟩
def ps47 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 33⟩, 17, 21033, 21033, [2423, 2458, 2594, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 33⟩, 17, 19981, 19981, [2419, 2438, 2512, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 33⟩, 17, 19561, 19561, [2436, 2522, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 33⟩, 17, 19245, 19245, [2435, 2517, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 33⟩, 17, 19140, 19140, [2531, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 20⟩, 10, 19771, 19771, [2434, 2512, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 20⟩, 10, 19455, 19455, [2441, 2547, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 20⟩, 10, 19140, 19140, [2440, 2541, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 20⟩, 10, 19035, 19035, [2519, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 7⟩, 4, 19350, 19350, [2416, 2424, 2455, 2575, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 7⟩, 4, 19245, 19245, [2432, 2502, 2659]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 7⟩, 4, 19035, 19035, [2440, 2542, 2659]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 7⟩, 4, 19035, 19035, [2537, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 1⟩, 1, 19245, 19245, [2436, 2522, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨5, 1, 1⟩, 1, 19035, 19035, [2424, 2463, 2614, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨5, 1, 1⟩, 1, 19035, 19035, [2493, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 19035, 19035, [2455, 2616, 2659]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 8 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨4769, 55396, 209010, 1695960⟩
def ps61 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 64⟩, 32, 21454, 21454, [2431, 2497, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 64⟩, 32, 21033, 21033, [2419, 2439, 2516, 2659]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 64⟩, 32, 20402, 20402, [2428, 2482, 2659]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 64⟩, 32, 19771, 19771, [2419, 2439, 2516, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 64⟩, 32, 19350, 19350, [2496, 2659]⟩, ⟨⟨2, 1, 25⟩, ⟨3, 1, 63⟩, 32, 20823, 20823, [2421, 2448, 2553, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 63⟩, 32, 19666, 19666, [2425, 2468, 2635, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 63⟩, 32, 19245, 19245, [2572, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 50⟩, 25, 20717, 20717, [2450, 2592, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨4, 1, 50⟩, 25, 19771, 19771, [2417, 2428, 2471, 2638, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 1, 50⟩, 25, 19140, 19140, [2442, 2552, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 37⟩, 19, 20086, 20086, [2433, 2507, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 37⟩, 19, 19561, 19561, [2442, 2552, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 37⟩, 19, 19140, 19140, [2419, 2439, 2516, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 37⟩, 19, 19035, 19035, [2597, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 24⟩, 12, 19561, 19561, [2422, 2453, 2573, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 24⟩, 12, 19350, 19350, [2439, 2536, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 24⟩, 12, 19140, 19140, [2427, 2477, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 24⟩, 12, 19035, 19035, [2615, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 11⟩, 6, 19350, 19350, [2417, 2429, 2475, 2653, 2659]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 11⟩, 6, 19140, 19140, [2442, 2552, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 11⟩, 6, 19035, 19035, [2440, 2541, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 11⟩, 6, 19035, 19035, [2633, 2659]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 1⟩, 1, 19140, 19140, [2428, 2483, 2659]⟩, ⟨⟨3, 1, 19⟩, ⟨8, 1, 1⟩, 1, 19035, 19035, [2432, 2502, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨8, 1, 1⟩, 1, 19035, 19035, [2509, 2659]⟩, ⟨⟨2, 1, 25⟩, ⟨2, 2, 4⟩, 2, 19140, 19140, [2421, 2448, 2553, 2659]⟩, ⟨⟨4, 1, 9⟩, ⟨2, 2, 4⟩, 2, 19035, 19035, [2435, 2517, 2659]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 4⟩, 2, 19035, 19035, [2549, 2659]⟩, ⟨⟨2, 1, 19⟩, ⟨4, 2, 1⟩, 1, 19035, 19035, [2430, 2493, 2659]⟩, ⟨⟨5, 1, 1⟩, ⟨4, 2, 1⟩, 1, 19035, 19035, [2495, 2659]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 19035, 19035, [2529, 2659]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 11 3 ps61 e := by decide +kernel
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
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 438 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4769⟩, ⟨36, 277777778, 5470⟩, ⟨47, 212765958, 6374⟩, ⟨61, 163934427, 7730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 10252 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 122472⟩, ⟨36, 277777778, 140100⟩, ⟨47, 212765958, 156372⟩, ⟨61, 163934427, 182126⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 43295 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 459648⟩, ⟨36, 277777778, 528028⟩, ⟨47, 212765958, 616978⟩, ⟨61, 163934427, 761966⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 395661 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4258888⟩, ⟨36, 277777778, 5043420⟩, ⟨47, 212765958, 6500408⟩, ⟨61, 163934427, 8854004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨438, 10252, 43295, 395661⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 387 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4769⟩, ⟨36, 277777778, 5470⟩, ⟨47, 212765958, 6374⟩, ⟨61, 163934427, 7730⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 12510 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 122472⟩, ⟨36, 277777778, 140100⟩, ⟨47, 212765958, 156372⟩, ⟨61, 163934427, 182126⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 53779 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 459648⟩, ⟨36, 277777778, 528028⟩, ⟨47, 212765958, 616978⟩, ⟨61, 163934427, 761966⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 774519 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 4258888⟩, ⟨36, 277777778, 5043420⟩, ⟨47, 212765958, 6500408⟩, ⟨61, 163934427, 8854004⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨387, 12510, 53779, 774519⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg30
namespace Reg31
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 346 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4317⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 6794 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 47620⟩, ⟨36, 277777778, 55756⟩, ⟨47, 212765958, 68412⟩, ⟨61, 163934427, 88752⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 26254 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 60460⟩, ⟨36, 277777778, 108578⟩, ⟨47, 212765958, 182187⟩, ⟨61, 163934427, 294072⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 222538 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 352032⟩, ⟨36, 277777778, 1144104⟩, ⟨47, 212765958, 2376216⟩, ⟨61, 163934427, 4356396⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨346, 6794, 26254, 222538⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 295 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4317⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 9223 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 47620⟩, ⟨36, 277777778, 55756⟩, ⟨47, 212765958, 68412⟩, ⟨61, 163934427, 88752⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 37473 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 60460⟩, ⟨36, 277777778, 108578⟩, ⟨47, 212765958, 182187⟩, ⟨61, 163934427, 294072⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 520038 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 352032⟩, ⟨36, 277777778, 1144104⟩, ⟨47, 212765958, 2376216⟩, ⟨61, 163934427, 4356396⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨295, 9223, 37473, 520038⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg31
namespace Reg32
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 346 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4317⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5909 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 39434⟩, ⟨36, 277777778, 45762⟩, ⟨47, 212765958, 56158⟩, ⟨61, 163934427, 73334⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 23142 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 50669⟩, ⟨36, 277777778, 91053⟩, ⟨47, 212765958, 153308⟩, ⟨61, 163934427, 252589⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 175994 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 253890⟩, ⟨36, 277777778, 761670⟩, ⟨47, 212765958, 1595880⟩, ⟨61, 163934427, 2974140⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨346, 5909, 23142, 175994⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 295 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4317⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 8448 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 39434⟩, ⟨36, 277777778, 45762⟩, ⟨47, 212765958, 56158⟩, ⟨61, 163934427, 73334⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 34834 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 50669⟩, ⟨36, 277777778, 91053⟩, ⟨47, 212765958, 153308⟩, ⟨61, 163934427, 252589⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 421206 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 253890⟩, ⟨36, 277777778, 761670⟩, ⟨47, 212765958, 1595880⟩, ⟨61, 163934427, 2974140⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨295, 8448, 34834, 421206⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg32
namespace Reg33
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 348 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4769⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 4839 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 29180⟩, ⟨36, 277777778, 33700⟩, ⟨47, 212765958, 41384⟩, ⟨61, 163934427, 55396⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 19391 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 37205⟩, ⟨36, 277777778, 68239⟩, ⟨47, 212765958, 120022⟩, ⟨61, 163934427, 209010⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 123961 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 134600⟩, ⟨36, 277777778, 403800⟩, ⟨47, 212765958, 861440⟩, ⟨61, 163934427, 1695960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨348, 4839, 19391, 123961⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 297 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2057⟩, ⟨36, 277777778, 2509⟩, ⟨47, 212765958, 3413⟩, ⟨61, 163934427, 4769⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 7511 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 29180⟩, ⟨36, 277777778, 33700⟩, ⟨47, 212765958, 41384⟩, ⟨61, 163934427, 55396⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 31653 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 37205⟩, ⟨36, 277777778, 68239⟩, ⟨47, 212765958, 120022⟩, ⟨61, 163934427, 209010⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 305960 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 134600⟩, ⟨36, 277777778, 403800⟩, ⟨47, 212765958, 861440⟩, ⟨61, 163934427, 1695960⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨297, 7511, 31653, 305960⟩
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
