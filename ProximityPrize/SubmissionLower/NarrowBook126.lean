import ProximityPrize.SubmissionLower.Core115
import ProximityPrize.SubmissionLower.NarrowGuard126
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
noncomputable section
namespace Layer89.Ax.Narrow126

open Finset Polynomial
open K1_14 (Shape Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (orderOn)
open Koala6978.ShaveS2Core (axisLength)
open Koala6978.Band78A1.Helper5 (helperBank)
open Koala6978.Band78A1.WideData (bankwideFree25)
open Dir
abbrev bank126 : Bank := ⟨helperBank 4,145000⟩

def ps33 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,33⟩,33,17901,145000,[2456,2679,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,0⟩,0,57284,145000,[2453,2663,2703]⟩]
def x33 : Row := ⟨33, 303030304, [0, 60305], [10468430422242560]⟩
theorem quote33 : Quote bank126 57284 x33 := by
  exact ⟨ps33, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps35 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,33⟩,33,17901,145000,[2446,2628,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,0⟩,0,57284,145000,[2443,2613,2703]⟩]
def x35 : Row := ⟨35, 285714286, [0, 66741], [10451722689488150]⟩
theorem quote35 : Quote bank126 57284 x35 := by
  exact ⟨ps35, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps39 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,34⟩,34,17901,145000,[2456,2679,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,0⟩,0,57284,145000,[2423,2514,2703]⟩]
def x39 : Row := ⟨39, 256410257, [0, 81451], [10470380229154511]⟩
theorem quote39 : Quote bank126 57284 x39 := by
  exact ⟨ps39, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps43 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,35⟩,35,18125,145000,[2464,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,0⟩,0,57284,145000,[2404,2420,2482,2703]⟩]
def x43 : Row := ⟨43, 232558140, [0, 99258], [10460895520785785]⟩
theorem quote43 : Quote bank126 57284 x43 := by
  exact ⟨ps43, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps45 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,35⟩,35,18125,145000,[2454,2670,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,1⟩,1,57284,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x45 : Row := ⟨45, 222222223, [0, 109645, 114568], [10182456381897638, 9296953212488660]⟩
theorem quote45 : Quote bank126 57284 x45 := by
  exact ⟨ps45, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps47 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,35⟩,35,18125,145000,[2445,2623,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,3⟩,3,57284,145000,[2409,2444,2581,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x47 : Row := ⟨47, 212765958, [0, 110494, 117698], [9929201500197701, 9137329100148032]⟩
theorem quote47 : Quote bank126 57284 x47 := by
  exact ⟨ps47, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps51 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,36⟩,36,18349,145000,[2452,2659,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,5⟩,5,57284,145000,[2406,2429,2519,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x51 : Row := ⟨51, 196078432, [0, 112059, 120828], [9712502148716126, 8987809839406352]⟩
theorem quote51 : Quote bank126 57284 x51 := by
  exact ⟨ps51, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps55 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,37⟩,37,18573,145000,[2459,2694,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,7⟩,7,57284,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x55 : Row := ⟨55, 181818182, [0, 113624, 123958], [9288950770271249, 8606087343269738]⟩
theorem quote55 : Quote bank126 57284 x55 := by
  exact ⟨ps55, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps61 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,39⟩,39,19020,145000,[2479,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,11⟩,11,57284,145000,[2406,2429,2519,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x61 : Row := ⟨61, 163934427, [0, 116754, 130218], [8946081208208519, 8371337341295618]⟩
theorem quote61 : Quote bank126 57284 x61 := by
  exact ⟨ps61, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps71 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,41⟩,41,19467,145000,[2476,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,17⟩,17,57284,145000,[2406,2430,2523,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x71 : Row := ⟨71, 140845071, [0, 119884, 139608], [8475959972609729, 8060041044370124]⟩
theorem quote71 : Quote bank126 57284 x71 := by
  exact ⟨ps71, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps87 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,45⟩,45,20140,145000,[2480,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,26⟩,26,57284,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2703]⟩]
def x87 : Row := ⟨87, 114942529, [0, 126144, 153693], [7842727623256217, 7581465000420605]⟩
theorem quote87 : Quote bank126 57284 x87 := by
  exact ⟨ps87, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps124 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,54⟩,54,21929,145000,[2451,2653,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,43⟩,43,25957,145000,[2405,2425,2503,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2634,2703]⟩]
def x124 : Row := ⟨124, 80645162, [0, 140229, 180298], [7048737210550553, 7048737210550553]⟩
theorem quote124 : Quote bank126 57284 x124 := by
  exact ⟨ps124, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps166 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,68⟩,68,24167,145000,[2421,2504,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,59⟩,59,26852,145000,[2412,2459,2643,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,57284,145000,[2414,2469,2684,2703]⟩]
def x166 : Row := ⟨166, 60240964, [0, 162139, 205338], [5748414642678455, 5748414642678455]⟩
theorem quote166 : Quote bank126 57284 x166 := by
  exact ⟨ps166, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps171 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,70⟩,70,24614,145000,[2418,2488,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,61⟩,61,27076,145000,[2409,2444,2581,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,4⟩,4,57284,145000,[2404,2420,2482,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2703]⟩]
def x171 : Row := ⟨171, 58479533, [0, 165269, 208468, 176547], [4740075396233333, 4740075396233333, 4481689768903232]⟩
theorem quote171 : Quote bank126 57284 x171 := by
  exact ⟨ps171, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps176 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,72⟩,72,24839,145000,[2413,2464,2664,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,63⟩,63,27300,145000,[2406,2429,2519,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,10⟩,10,57284,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2696,2703]⟩]
def x176 : Row := ⟨176, 56818182, [0, 168399, 211598, 185937], [4659277339309409, 4659277339309409, 4440781677040811]⟩
theorem quote176 : Quote bank126 57284 x176 := by
  exact ⟨ps176, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps181 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,74⟩,74,25062,145000,[2408,2440,2565,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,66⟩,66,27747,145000,[2411,2454,2622,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,17⟩,17,57284,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2667,2703]⟩]
def x181 : Row := ⟨181, 55248619, [0, 171529, 216293, 196892], [4584606104270240, 4584606104270240, 4401730150850240]⟩
theorem quote181 : Quote bank126 57284 x181 := by
  exact ⟨ps181, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps186 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,76⟩,76,25509,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,68⟩,68,27971,145000,[2405,2425,2503,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,24⟩,24,57284,145000,[2404,2419,2478,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2638,2703]⟩]
def x186 : Row := ⟨186, 53763441, [0, 174659, 219423, 207847], [4508085757850063, 4508085757850063, 4358469296045987]⟩
theorem quote186 : Quote bank126 57284 x186 := by
  exact ⟨ps186, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps193 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,80⟩,80,25957,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,72⟩,72,28419,145000,[2406,2430,2524,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,33⟩,33,57284,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2598,2703]⟩]
def x193 : Row := ⟨193, 51813472, [0, 180919, 225683, 221932], [4438586412472301, 4438586412472301, 4319304501255884]⟩
theorem quote193 : Quote bank126 57284 x193 := by
  exact ⟨ps193, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps201 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,85⟩,85,26852,145000,[2404,2420,2483,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,77⟩,77,29090,145000,[2408,2439,2561,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,44⟩,44,57284,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2554,2703]⟩]
def x201 : Row := ⟨201, 49751244, [0, 188744, 233508, 239147], [4340052945950165, 4340052945950165, 4256366348959604]⟩
theorem quote201 : Quote bank126 57284 x201 := by
  exact ⟨ps201, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps211 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,92⟩,92,27747,145000,[2407,2434,2539,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,83⟩,83,29761,145000,[2404,2420,2482,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,57⟩,57,57284,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2502,2703]⟩]
def x211 : Row := ⟨211, 47393365, [0, 199699, 242898, 259492], [4228417226710763, 4228417226710763, 4177348227866996]⟩
theorem quote211 : Quote bank126 57284 x211 := by
  exact ⟨ps211, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps231 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,108⟩,108,29984,145000,[2407,2434,2539,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,98⟩,98,31774,145000,[2401,2405,2421,2483,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,84⟩,84,57284,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,57284,145000,[2402,2410,2441,2562,2703]⟩]
def x231 : Row := ⟨231, 43290044, [0, 224739, 266373, 301747], [4089245272028657, 4089245272028657, 4089245272028657]⟩
theorem quote231 : Quote bank126 57284 x231 := by
  exact ⟨ps231, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps241 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,117⟩,117,31103,145000,[2404,2420,2482,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,108⟩,108,32893,145000,[2405,2425,2503,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,94⟩,94,39159,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,24⟩,24,57284,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨0,0,0⟩,⟨5,5,0⟩,0,57284,145000,[2541,2703]⟩]
def x241 : Row := ⟨241, 41493776, [0, 238824, 282023, 317397, 265131], [3800297291493464, 3800297291493464, 3800297291493464, 3754479689105912]⟩
theorem quote241 : Quote bank126 57284 x241 := by
  exact ⟨ps241, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps252 : List Entry := [⟨⟨0,0,0⟩,⟨1,1,129⟩,129,32445,145000,[2404,2420,2482,2703]⟩, ⟨⟨0,0,0⟩,⟨2,2,120⟩,120,34236,145000,[2407,2434,2539,2703]⟩, ⟨⟨0,0,0⟩,⟨3,3,106⟩,106,38935,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨4,4,50⟩,50,57284,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨0,0,0⟩,⟨5,5,0⟩,0,57284,145000,[2484,2703]⟩]
def x252 : Row := ⟨252, 39682540, [0, 257604, 300803, 336177, 305821], [3670021331350676, 3670021331350676, 3670021331350676, 3656660734506788]⟩
theorem quote252 : Quote bank126 57284 x252 := by
  exact ⟨ps252, by decide +kernel, by decide +kernel, by decide, by decide⟩

def xs126 : List Row := [x33,x35,x39,x43,x45,x47,x51,x55,x61,x71,x87,x124,x166,x171,x176,x181,x186,x193,x201,x211,x231,x241,x252]
theorem valid126 : ∀ x∈xs126, Quote bank126 57284 x := by
  intro x hx
  simp only [xs126,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact quote33
  · exact quote35
  · exact quote39
  · exact quote43
  · exact quote45
  · exact quote47
  · exact quote51
  · exact quote55
  · exact quote61
  · exact quote71
  · exact quote87
  · exact quote124
  · exact quote166
  · exact quote171
  · exact quote176
  · exact quote181
  · exact quote186
  · exact quote193
  · exact quote201
  · exact quote211
  · exact quote231
  · exact quote241
  · exact quote252

theorem new_axis {P H : Jet} {S : Finset (Ideal Ambient)} {i : Fin 2} {es : List Point}
    {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}
    (z:AxHolds S P Crt word bank126 i 145000 81 es H)
    (sx:wid P i≤19634) (sj:P.natDegree≤1013)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ 4308 := by
  exact finish (s:={bankwideFree25.shape with U:=19634}) (b:=57284) (c:=312500000) (r:=32)
    z sx sj on (by decide) (by decide) (by decide) (by decide) xs126 valid126
    (by decide +kernel) (by decide) (by decide +kernel)

end Layer89.Ax.Narrow126
end
