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
abbrev u : Bank := ⟨bankAt 3 43916,43916⟩
abbrev es : List Point := [⟨0, 0, 0⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 31053, 31053, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 720⟩, 31053, 31053, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨5252, 109966, 416037, 3864608⟩
def ps27 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 89⟩, 45, 6901, 31053, [2398, 2418, 2498, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 1, 71⟩, 36, 8783, 39524, [2398, 2418, 2497, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 56⟩, 28, 31053, 31053, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 25⟩, 13, 31053, 31053, [2396, 2408, 2456, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 1⟩, 1, 31053, 31053, [2449, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 52⟩, 26, 31053, 31053, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨6, 2, 1⟩, 1, 31053, 31053, [2464, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 31053, 31053, [2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 9 3 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨6120, 124722, 473312, 4655096⟩
def ps36 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 107⟩, 54, 6901, 31053, [2401, 2433, 2561, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 85⟩, 43, 10351, 31053, [2396, 2408, 2455, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 62⟩, 31, 31053, 31053, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 30⟩, 15, 31053, 31053, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 1⟩, 1, 31053, 31053, [2423, 2544, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 86⟩, 43, 39524, 39524, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 2, 5⟩, 3, 31053, 31053, [2396, 2408, 2456, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 1⟩, 1, 31053, 31053, [2462, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 31053, 31053, [2616, 2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 10 3 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨6988, 138610, 565094, 5928660⟩
def ps47 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 136⟩, 68, 7590, 39524, [2402, 2438, 2582, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨7, 1, 114⟩, 57, 8783, 39524, [2400, 2428, 2539, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 107⟩, 54, 8783, 39524, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 1, 87⟩, 44, 31053, 31053, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 57⟩, 29, 31053, 31053, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 22⟩, 11, 31053, 31053, [2396, 2408, 2455, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 1⟩, 1, 31053, 31053, [2439, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 118⟩, 59, 8783, 39524, [2399, 2422, 2514, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 2, 44⟩, 22, 31053, 31053, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 2, 1⟩, 1, 31053, 31053, [2424, 2549, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 1⟩, 1, 31053, 31053, [2405, 2453, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 12 3 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨8724, 180356, 731926, 8519704⟩
def ps61 : List Entry := [⟨⟨0, 0, 0⟩, ⟨1, 1, 195⟩, 98, 8783, 39524, [2398, 2418, 2498, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨8, 1, 166⟩, 83, 9759, 39524, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 1, 148⟩, 74, 39524, 39524, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨11, 1, 127⟩, 64, 31053, 31053, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 1, 99⟩, 50, 31053, 31053, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨13, 1, 66⟩, 33, 31053, 31053, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 1, 30⟩, 15, 31053, 31053, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨15, 1, 1⟩, 1, 31053, 31053, [2411, 2483, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨2, 2, 175⟩, 88, 9517, 39524, [2394, 2398, 2413, 2473, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨9, 2, 119⟩, 60, 31053, 31053, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨12, 2, 43⟩, 22, 31053, 31053, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨14, 2, 1⟩, 1, 31053, 31053, [2437, 2616, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨3, 3, 113⟩, 57, 31053, 31053, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨10, 3, 1⟩, 1, 31053, 31053, [2403, 2443, 2603, 2619]⟩, ⟨⟨0, 0, 0⟩, ⟨4, 4, 1⟩, 1, 31053, 31053, [2465, 2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 15 4 ps61 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 3 41870,41870⟩
abbrev es : List Point := [⟨2, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 29607, 29607, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 687⟩, 29607, 29607, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2409, 54022, 107440, 1172360⟩
def ps27 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 29⟩, 15, 29607, 29607, [2397, 2413, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 13⟩, 7, 29607, 29607, [2396, 2408, 2455, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 1⟩, 1, 29607, 29607, [2419, 2523, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 29607, 29607, [2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 3 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2843, 62702, 159185, 2009760⟩
def ps36 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 49⟩, 25, 29607, 29607, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 35⟩, 18, 29607, 29607, [2397, 2413, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 18⟩, 9, 29607, 29607, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 1⟩, 1, 29607, 29607, [2402, 2438, 2582, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 29607, 29607, [2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 4 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3711, 76590, 237000, 3349600⟩
def ps47 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 81⟩, 41, 29607, 29607, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 1, 68⟩, 34, 29607, 29607, [2396, 2408, 2456, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 52⟩, 26, 29607, 29607, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 35⟩, 18, 29607, 29607, [2395, 2402, 2430, 2542, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 15⟩, 8, 29607, 29607, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 1⟩, 1, 29607, 29607, [2418, 2519, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 29607, 29607, [2596, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 6 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨5013, 99592, 369720, 5568710⟩
def ps61 : List Entry := [⟨⟨2, 1, 1⟩, ⟨1, 1, 134⟩, 67, 37683, 37683, [2396, 2408, 2456, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 1, 111⟩, 56, 29607, 29607, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨4, 1, 97⟩, 49, 29607, 29607, [2396, 2408, 2456, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨5, 1, 80⟩, 40, 29607, 29607, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨6, 1, 61⟩, 31, 29607, 29607, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨7, 1, 39⟩, 20, 29607, 29607, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨8, 1, 12⟩, 6, 29607, 29607, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨9, 1, 1⟩, 1, 29607, 29607, [2430, 2580, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 29607, 29607, [2414, 2499, 2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 9 2 ps61 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 3 35032,35032⟩
abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 24771, 24771, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 575⟩, 24771, 24771, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2409, 44580, 89814, 770704⟩
def ps27 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 23⟩, 12, 24771, 24771, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 23⟩, 12, 24771, 24771, [2419, 2523, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 23⟩, 12, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 11⟩, 6, 24771, 24771, [2397, 2413, 2477, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨2, 1, 11⟩, 6, 24771, 24771, [2397, 2413, 2476, 2619]⟩, ⟨⟨2, 1, 11⟩, ⟨3, 1, 1⟩, 1, 24771, 24771, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨3, 1, 1⟩, 1, 24771, 24771, [2509, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 24771, 24771, [2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 3 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨2843, 51958, 132746, 1366248⟩
def ps36 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 40⟩, 20, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 40⟩, 20, 24771, 24771, [2415, 2504, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 40⟩, 20, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 1, 29⟩, 15, 24771, 24771, [2397, 2413, 2477, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 1, 29⟩, 15, 24771, 24771, [2425, 2554, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 1, 29⟩, 15, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 15⟩, 8, 24771, 24771, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨3, 1, 15⟩, 8, 24771, 24771, [2398, 2418, 2498, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 1⟩, 1, 24771, 24771, [2398, 2418, 2498, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 1⟩, 1, 24771, 24771, [2411, 2484, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 24771, 24771, [2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 4 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨3711, 63676, 202810, 2312112⟩
def ps47 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 67⟩, 34, 24771, 24771, [2396, 2408, 2456, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 67⟩, 34, 24771, 24771, [2412, 2488, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 67⟩, 34, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 44⟩, 22, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 44⟩, 22, 24771, 24771, [2422, 2539, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 44⟩, 22, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 31⟩, 16, 24771, 24771, [2396, 2408, 2456, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨4, 1, 31⟩, 16, 24771, 24771, [2402, 2438, 2582, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 15⟩, 8, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 15⟩, 8, 24771, 24771, [2409, 2474, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 1⟩, 1, 24771, 24771, [2406, 2458, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 1⟩, 1, 24771, 24771, [2432, 2589, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 24771, 24771, [2509, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 6 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨5013, 83206, 320274, 3888552⟩
def ps61 : List Entry := [⟨⟨2, 1, 15⟩, ⟨1, 1, 112⟩, 56, 31529, 31529, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨1, 1, 112⟩, 56, 24771, 24771, [2400, 2428, 2540, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 112⟩, 56, 24771, 24771, [2606, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨3, 1, 94⟩, 47, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨3, 1, 94⟩, 47, 24771, 24771, [2411, 2483, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 94⟩, 47, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨4, 1, 83⟩, 42, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨4, 1, 83⟩, 42, 24771, 24771, [2416, 2509, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 83⟩, 42, 24771, 24771, [2619]⟩, ⟨⟨2, 1, 15⟩, ⟨5, 1, 71⟩, 36, 24771, 24771, [2396, 2408, 2456, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨5, 1, 71⟩, 36, 24771, 24771, [2397, 2413, 2477, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨6, 1, 56⟩, 28, 24771, 24771, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨6, 1, 56⟩, 28, 24771, 24771, [2404, 2448, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨7, 1, 39⟩, 20, 24771, 24771, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨7, 1, 39⟩, 20, 24771, 24771, [2413, 2493, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨8, 1, 19⟩, 10, 24771, 24771, [2395, 2403, 2434, 2558, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨8, 1, 19⟩, 10, 24771, 24771, [2422, 2539, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨9, 1, 1⟩, 1, 24771, 24771, [2406, 2458, 2619]⟩, ⟨⟨3, 1, 1⟩, ⟨9, 1, 1⟩, 1, 24771, 24771, [2441, 2619]⟩, ⟨⟨2, 1, 15⟩, ⟨2, 2, 3⟩, 2, 24771, 24771, [2394, 2398, 2414, 2477, 2619]⟩, ⟨⟨3, 1, 7⟩, ⟨2, 2, 3⟩, 2, 24771, 24771, [2412, 2488, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 3⟩, 2, 24771, 24771, [2604, 2619]⟩, ⟨⟨2, 1, 10⟩, ⟨3, 2, 1⟩, 1, 24771, 24771, [2396, 2408, 2456, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨3, 2, 1⟩, 1, 24771, 24771, [2518, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 24771, 24771, [2581, 2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 9 3 ps61 e := by decide +kernel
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
abbrev u : Bank := ⟨bankAt 3 26728,26728⟩
abbrev es : List Point := [⟨2, 1, 33⟩, ⟨3, 1, 25⟩, ⟨4, 1, 19⟩, ⟨5, 1, 14⟩, ⟨6, 1, 9⟩, ⟨7, 1, 1⟩]
def prA : Probe := ⟨⟨33, 0, 1⟩, 18900, 18900, [2619]⟩
def prB : Probe := ⟨⟨1, 0, 439⟩, 18900, 18900, [2619]⟩
theorem ordok : OrdinaryOK u 61 prA prB := by decide +kernel
abbrev c27 : Four := ⟨2409, 33672, 67281, 427648⟩
def ps27 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 17⟩, 9, 18900, 18900, [2399, 2422, 2514, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 17⟩, 9, 18900, 18900, [2402, 2438, 2582, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 17⟩, 9, 18900, 18900, [2425, 2554, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 17⟩, 9, 18900, 18900, [2430, 2579, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 17⟩, 9, 18900, 18900, [2533, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 1, 8⟩, 4, 18900, 18900, [2396, 2407, 2451, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 1, 8⟩, 4, 18900, 18900, [2406, 2458, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨2, 1, 8⟩, 4, 18900, 18900, [2405, 2453, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨2, 1, 8⟩, 4, 18900, 18900, [2482, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 1⟩, 1, 18900, 18900, [2411, 2483, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 1⟩, 1, 18900, 18900, [2427, 2565, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨3, 1, 1⟩, 1, 18900, 18900, [2406, 2458, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨3, 1, 1⟩, 1, 18900, 18900, [2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 18900, 18900, [2607, 2619]⟩]
theorem ok27 : Entries4 u 27 21 ps27 := by decide +kernel
theorem guard27 : ∀e∈es, Guard4 u c27 3 2 ps27 e := by decide +kernel
theorem go27 : u.Fit 27 := by decide +kernel
abbrev c36 : Four := ⟨3277, 38880, 108887, 748384⟩
def ps36 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 29⟩, 15, 18900, 18900, [2395, 2402, 2430, 2542, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 29⟩, 15, 18900, 18900, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 29⟩, 15, 18900, 18900, [2415, 2504, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 29⟩, 15, 18900, 18900, [2417, 2514, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 29⟩, 15, 18900, 18900, [2515, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 12⟩, 6, 18900, 18900, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 12⟩, 6, 18900, 18900, [2407, 2463, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 12⟩, 6, 18900, 18900, [2410, 2478, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 12⟩, 6, 18900, 18900, [2496, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 2⟩, 1, 18900, 18900, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 2⟩, 1, 18900, 18900, [2415, 2503, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨4, 1, 2⟩, 1, 18900, 18900, [2400, 2428, 2540, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 2⟩, 1, 18900, 18900, [2619]⟩, ⟨⟨2, 1, 25⟩, ⟨5, 1, 1⟩, 1, 18900, 18900, [2397, 2413, 2477, 2619]⟩, ⟨⟨4, 1, 1⟩, ⟨5, 1, 1⟩, 1, 18900, 18900, [2422, 2539, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨2, 2, 1⟩, 1, 18900, 18900, [2491, 2619]⟩]
theorem ok36 : Entries4 u 36 21 ps36 := by decide +kernel
theorem guard36 : ∀e∈es, Guard4 u c36 5 2 ps36 e := by decide +kernel
theorem go36 : u.Fit 36 := by decide +kernel
abbrev c47 : Four := ⟨4145, 47994, 166293, 1309672⟩
def ps47 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 50⟩, 25, 18900, 18900, [2398, 2418, 2498, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 50⟩, 25, 18900, 18900, [2394, 2398, 2413, 2473, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 50⟩, 25, 18900, 18900, [2408, 2469, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨1, 1, 50⟩, 25, 18900, 18900, [2406, 2458, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨1, 1, 50⟩, 25, 18900, 18900, [2491, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨3, 1, 35⟩, 18, 18900, 18900, [2397, 2413, 2477, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨3, 1, 35⟩, 18, 18900, 18900, [2403, 2443, 2603, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨3, 1, 35⟩, 18, 18900, 18900, [2400, 2428, 2540, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨3, 1, 35⟩, 18, 18900, 18900, [2471, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 26⟩, 13, 18900, 18900, [2397, 2413, 2476, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 26⟩, 13, 18900, 18900, [2409, 2473, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨4, 1, 26⟩, 13, 18900, 18900, [2413, 2493, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨4, 1, 26⟩, 13, 18900, 18900, [2498, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 1, 16⟩, 8, 18900, 18900, [2397, 2413, 2477, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 1, 16⟩, 8, 18900, 18900, [2416, 2509, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 1, 16⟩, 8, 18900, 18900, [2404, 2448, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 1, 16⟩, 8, 18900, 18900, [2608, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 4⟩, 2, 18900, 18900, [2396, 2408, 2456, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 4⟩, 2, 18900, 18900, [2423, 2544, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨6, 1, 4⟩, 2, 18900, 18900, [2422, 2539, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨6, 1, 4⟩, 2, 18900, 18900, [2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 1⟩, 1, 18900, 18900, [2434, 2600, 2619]⟩, ⟨⟨3, 1, 14⟩, ⟨7, 1, 1⟩, 1, 18900, 18900, [2413, 2494, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨7, 1, 1⟩, 1, 18900, 18900, [2603, 2619]⟩, ⟨⟨2, 1, 9⟩, ⟨2, 2, 1⟩, 1, 18900, 18900, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 1⟩, 1, 18900, 18900, [2601, 2619]⟩]
theorem ok47 : Entries4 u 47 21 ps47 := by decide +kernel
theorem guard47 : ∀e∈es, Guard4 u c47 7 2 ps47 e := by decide +kernel
theorem go47 : u.Fit 47 := by decide +kernel
abbrev c61 : Four := ⟨5447, 65354, 269124, 2378792⟩
def ps61 : List Entry := [⟨⟨2, 1, 33⟩, ⟨1, 1, 90⟩, 45, 18900, 18900, [2405, 2453, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨1, 1, 90⟩, 45, 18900, 18900, [2395, 2403, 2435, 2563, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨1, 1, 90⟩, 45, 18900, 18900, [2402, 2438, 2582, 2619]⟩, ⟨⟨5, 1, 14⟩, ⟨1, 1, 90⟩, 45, 18900, 18900, [2420, 2528, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨1, 1, 90⟩, 45, 18900, 18900, [2401, 2433, 2561, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨4, 1, 68⟩, 34, 18900, 18900, [2395, 2402, 2430, 2542, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨4, 1, 68⟩, 34, 18900, 18900, [2396, 2408, 2455, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨4, 1, 68⟩, 34, 18900, 18900, [2414, 2498, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨4, 1, 68⟩, 34, 18900, 18900, [2420, 2529, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨4, 1, 68⟩, 34, 18900, 18900, [2509, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨6, 1, 51⟩, 26, 18900, 18900, [2394, 2397, 2409, 2457, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨6, 1, 51⟩, 26, 18900, 18900, [2405, 2453, 2619]⟩, ⟨⟨4, 1, 14⟩, ⟨6, 1, 51⟩, 26, 18900, 18900, [2411, 2483, 2619]⟩, ⟨⟨6, 1, 1⟩, ⟨6, 1, 51⟩, 26, 18900, 18900, [2485, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨7, 1, 41⟩, 21, 18900, 18900, [2394, 2398, 2414, 2478, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨7, 1, 41⟩, 21, 18900, 18900, [2412, 2488, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨7, 1, 41⟩, 21, 18900, 18900, [2403, 2443, 2603, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨7, 1, 41⟩, 21, 18900, 18900, [2570, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨8, 1, 29⟩, 15, 18900, 18900, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨8, 1, 29⟩, 15, 18900, 18900, [2419, 2523, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨8, 1, 29⟩, 15, 18900, 18900, [2417, 2514, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨8, 1, 29⟩, 15, 18900, 18900, [2587, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨9, 1, 15⟩, 8, 18900, 18900, [2396, 2408, 2456, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨9, 1, 15⟩, 8, 18900, 18900, [2401, 2433, 2561, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨9, 1, 15⟩, 8, 18900, 18900, [2470, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨10, 1, 1⟩, 1, 18900, 18900, [2402, 2438, 2582, 2619]⟩, ⟨⟨3, 1, 19⟩, ⟨10, 1, 1⟩, 1, 18900, 18900, [2412, 2489, 2619]⟩, ⟨⟨5, 1, 1⟩, ⟨10, 1, 1⟩, 1, 18900, 18900, [2486, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨2, 2, 23⟩, 12, 18900, 18900, [2395, 2403, 2435, 2562, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨2, 2, 23⟩, 12, 18900, 18900, [2398, 2418, 2498, 2619]⟩, ⟨⟨4, 1, 19⟩, ⟨2, 2, 23⟩, 12, 18900, 18900, [2413, 2493, 2619]⟩, ⟨⟨5, 1, 9⟩, ⟨2, 2, 23⟩, 12, 18900, 18900, [2416, 2508, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨2, 2, 23⟩, 12, 18900, 18900, [2478, 2619]⟩, ⟨⟨2, 1, 33⟩, ⟨5, 2, 1⟩, 1, 18900, 18900, [2406, 2458, 2619]⟩, ⟨⟨3, 1, 25⟩, ⟨5, 2, 1⟩, 1, 18900, 18900, [2416, 2508, 2619]⟩, ⟨⟨4, 1, 9⟩, ⟨5, 2, 1⟩, 1, 18900, 18900, [2399, 2423, 2519, 2619]⟩, ⟨⟨7, 1, 1⟩, ⟨5, 2, 1⟩, 1, 18900, 18900, [2523, 2619]⟩, ⟨⟨2, 1, 1⟩, ⟨3, 3, 1⟩, 1, 18900, 18900, [2422, 2539, 2619]⟩]
theorem ok61 : Entries4 u 61 21 ps61 := by decide +kernel
theorem guard61 : ∀e∈es, Guard4 u c61 10 3 ps61 e := by decide +kernel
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
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 457 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 5252⟩, ⟨36, 277777778, 6120⟩, ⟨47, 212765958, 6988⟩, ⟨61, 163934427, 8724⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 9077 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 109966⟩, ⟨36, 277777778, 124722⟩, ⟨47, 212765958, 138610⟩, ⟨61, 163934427, 180356⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 38393 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 416037⟩, ⟨36, 277777778, 473312⟩, ⟨47, 212765958, 565094⟩, ⟨61, 163934427, 731926⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 339088 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3864608⟩, ⟨36, 277777778, 4655096⟩, ⟨47, 212765958, 5928660⟩, ⟨61, 163934427, 8519704⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨457, 9077, 38393, 339088⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 401 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 5252⟩, ⟨36, 277777778, 6120⟩, ⟨47, 212765958, 6988⟩, ⟨61, 163934427, 8724⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 12422 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 109966⟩, ⟨36, 277777778, 124722⟩, ⟨47, 212765958, 138610⟩, ⟨61, 163934427, 180356⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 53610 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 416037⟩, ⟨36, 277777778, 473312⟩, ⟨47, 212765958, 565094⟩, ⟨61, 163934427, 731926⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 747771 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 3864608⟩, ⟨36, 277777778, 4655096⟩, ⟨47, 212765958, 5928660⟩, ⟨61, 163934427, 8519704⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨401, 12422, 53610, 747771⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg30
namespace Reg31
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 357 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 2843⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 6962 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 54022⟩, ⟨36, 277777778, 62702⟩, ⟨47, 212765958, 76590⟩, ⟨61, 163934427, 99592⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 27642 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 107440⟩, ⟨36, 277777778, 159185⟩, ⟨47, 212765958, 237000⟩, ⟨61, 163934427, 369720⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 246777 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1172360⟩, ⟨36, 277777778, 2009760⟩, ⟨47, 212765958, 3349600⟩, ⟨61, 163934427, 5568710⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨357, 6962, 27642, 246777⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 302 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 2843⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 10339 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 54022⟩, ⟨36, 277777778, 62702⟩, ⟨47, 212765958, 76590⟩, ⟨61, 163934427, 99592⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 43006 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 107440⟩, ⟨36, 277777778, 159185⟩, ⟨47, 212765958, 237000⟩, ⟨61, 163934427, 369720⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 636420 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 1172360⟩, ⟨36, 277777778, 2009760⟩, ⟨47, 212765958, 3349600⟩, ⟨61, 163934427, 5568710⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨302, 10339, 43006, 636420⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg31
namespace Reg32
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 357 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 2843⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 6093 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 44580⟩, ⟨36, 277777778, 51958⟩, ⟨47, 212765958, 63676⟩, ⟨61, 163934427, 83206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 24490 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 89814⟩, ⟨36, 277777778, 132746⟩, ⟨47, 212765958, 202810⟩, ⟨61, 163934427, 320274⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 194379 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 770704⟩, ⟨36, 277777778, 1366248⟩, ⟨47, 212765958, 2312112⟩, ⟨61, 163934427, 3888552⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨357, 6093, 24490, 194379⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 302 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 2843⟩, ⟨47, 212765958, 3711⟩, ⟨61, 163934427, 5013⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 9578 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 44580⟩, ⟨36, 277777778, 51958⟩, ⟨47, 212765958, 63676⟩, ⟨61, 163934427, 83206⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 40347 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 89814⟩, ⟨36, 277777778, 132746⟩, ⟨47, 212765958, 202810⟩, ⟨61, 163934427, 320274⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 520387 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 770704⟩, ⟨36, 277777778, 1366248⟩, ⟨47, 212765958, 2312112⟩, ⟨61, 163934427, 3888552⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨302, 9578, 40347, 520387⟩
theorem L21 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 21) (N21.get j) := by
  fin_cases j
  · exact L21_0
  · exact L21_1
  · exact L21_2
  · exact L21_3
end Reg32
namespace Reg33
theorem L20_0 : Ledger u 21 61 es 0 84 (freeShape 20) 366 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 3277⟩, ⟨47, 212765958, 4145⟩, ⟨61, 163934427, 5447⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_1 : Ledger u 21 61 es 1 84 (freeShape 20) 5053 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 33672⟩, ⟨36, 277777778, 38880⟩, ⟨47, 212765958, 47994⟩, ⟨61, 163934427, 65354⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_2 : Ledger u 21 61 es 2 84 (freeShape 20) 20803 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 67281⟩, ⟨36, 277777778, 108887⟩, ⟨47, 212765958, 166293⟩, ⟨61, 163934427, 269124⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L20_3 : Ledger u 21 61 es 3 84 (freeShape 20) 138059 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 427648⟩, ⟨36, 277777778, 748384⟩, ⟨47, 212765958, 1309672⟩, ⟨61, 163934427, 2378792⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N20 : Four := ⟨366, 5053, 20803, 138059⟩
theorem L20 (j:Fin 4): Ledger u 21 61 es j 84 (freeShape 20) (N20.get j) := by
  fin_cases j
  · exact L20_0
  · exact L20_1
  · exact L20_2
  · exact L20_3
theorem L21_0 : Ledger u 21 61 es 0 84 (freeShape 21) 310 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 2409⟩, ⟨36, 277777778, 3277⟩, ⟨47, 212765958, 4145⟩, ⟨61, 163934427, 5447⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_1 : Ledger u 21 61 es 1 84 (freeShape 21) 8669 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 33672⟩, ⟨36, 277777778, 38880⟩, ⟨47, 212765958, 47994⟩, ⟨61, 163934427, 65354⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_2 : Ledger u 21 61 es 2 84 (freeShape 21) 37258 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 67281⟩, ⟨36, 277777778, 108887⟩, ⟨47, 212765958, 166293⟩, ⟨61, 163934427, 269124⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
theorem L21_3 : Ledger u 21 61 es 3 84 (freeShape 21) 386790 := by
  refine ⟨⟨10000000000, 476190477, [⟨27, 370370371, 427648⟩, ⟨36, 277777778, 748384⟩, ⟨47, 212765958, 1309672⟩, ⟨61, 163934427, 2378792⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c27, ps27, _, _, rfl, ok27, guard27, go27, by decide, by decide⟩
  · exact ⟨by decide +kernel, c36, ps36, _, _, rfl, ok36, guard36, go36, by decide, by decide⟩
  · exact ⟨by decide +kernel, c47, ps47, _, _, rfl, ok47, guard47, go47, by decide, by decide⟩
  · exact ⟨by decide +kernel, c61, ps61, _, _, rfl, ok61, guard61, go61, by decide, by decide⟩
def N21 : Four := ⟨310, 8669, 37258, 386790⟩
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
