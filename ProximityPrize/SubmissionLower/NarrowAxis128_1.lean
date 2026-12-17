import ProximityPrize.SubmissionLower.Core115
import ProximityPrize.SubmissionLower.NarrowGuard128
import ProximityPrize.SubmissionLower.Band78A1_WideData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
noncomputable section
namespace Layer89
open Ax Ax.Narrow126 Ax.Narrow126.Refine128

open Finset Polynomial
open K1_14 (Shape Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (orderOn)
open Koala6978.ShaveS2Core (axisLength)
open Koala6978.Band78A1.Helper5 (helperBank)
open Koala6978.Band78A1.WideData (bankwideFree25)
open Dir
namespace AX1
abbrev u : Bank := ⟨helperBank 4,145000⟩

abbrev es : List Point := [⟨2, 1, 1⟩]

def ps83 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,12⟩,12,63240,145000,[2407,2434,2539,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,63240,145000,[2703]⟩]
def x83 : Row := ⟨83, 120481928, [0, 80455], [5079165080238010]⟩
theorem quote83 : Ax.Narrow126.Refine128.Quote es u 63240 x83 := by
  exact ⟨ps83, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps89 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,14⟩,14,63240,145000,[2405,2425,2503,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,63240,145000,[2703]⟩]
def x89 : Row := ⟨89, 112359551, [0, 83585], [5083047235649395]⟩
theorem quote89 : Ax.Narrow126.Refine128.Quote es u 63240 x89 := by
  exact ⟨ps89, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps101 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,18⟩,18,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,63240,145000,[2703]⟩]
def x101 : Row := ⟨101, 99009901, [0, 89845], [5029801595707060]⟩
theorem quote101 : Ax.Narrow126.Refine128.Quote es u 63240 x101 := by
  exact ⟨ps101, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps131 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,31⟩,31,63240,145000,[2404,2419,2478,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,63240,145000,[2703]⟩]
def x131 : Row := ⟨131, 76335878, [0, 110190], [5035469057254135]⟩
theorem quote131 : Ax.Narrow126.Refine128.Quote es u 63240 x131 := by
  exact ⟨ps131, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps221 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,72⟩,72,34090,145000,[2403,2415,2461,2641,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,63240,145000,[2442,2609,2703]⟩]
def x221 : Row := ⟨221, 45248869, [0, 174355], [5024998812852775]⟩
theorem quote221 : Ax.Narrow126.Refine128.Quote es u 63240 x221 := by
  exact ⟨ps221, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps239 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,83⟩,83,35820,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,9⟩,9,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,63240,145000,[2622,2703]⟩]
def x239 : Row := ⟨239, 41841005, [0, 191570, 139000], [3747814047603955, 3536399616975235]⟩
theorem quote239 : Ax.Narrow126.Refine128.Quote es u 63240 x239 := by
  exact ⟨ps239, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps251 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,92⟩,92,37055,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,28⟩,28,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,63240,145000,[2571,2703]⟩]
def x251 : Row := ⟨251, 39840638, [0, 205655, 168735], [3610577487130795, 3481959732640975]⟩
theorem quote251 : Ax.Narrow126.Refine128.Quote es u 63240 x251 := by
  exact ⟨ps251, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps257 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,98⟩,98,37796,145000,[2406,2430,2524,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,38⟩,38,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,63240,145000,[2546,2703]⟩]
def x257 : Row := ⟨257, 38910506, [0, 215045, 184385], [3520316208936970, 3424262462156890]⟩
theorem quote257 : Ax.Narrow126.Refine128.Quote es u 63240 x257 := by
  exact ⟨ps257, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps269 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,109⟩,109,39278,145000,[2405,2424,2498,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,59⟩,59,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,63240,145000,[2497,2703]⟩]
def x269 : Row := ⟨269, 37174722, [0, 232260, 217250], [3485613540827215, 3426237439836985]⟩
theorem quote269 : Ax.Narrow126.Refine128.Quote es u 63240 x269 := by
  exact ⟨ps269, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps281 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,122⟩,122,41254,145000,[2403,2415,2461,2641,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,81⟩,81,63240,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,63240,145000,[2451,2653,2703]⟩]
def x281 : Row := ⟨281, 35587189, [0, 252605, 251680], [3395495816419150, 3365808577738435]⟩
theorem quote281 : Ax.Narrow126.Refine128.Quote es u 63240 x281 := by
  exact ⟨ps281, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps299 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,147⟩,147,44466,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,117⟩,117,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,18⟩,18,63240,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨4,4,0⟩,0,63240,145000,[2509,2703]⟩]
def x299 : Row := ⟨299, 33444817, [0, 291730, 308020, 216325], [3313105283027440, 3298048254467155, 3202646391945685]⟩
theorem quote299 : Ax.Narrow126.Refine128.Quote es u 63240 x299 := by
  exact ⟨ps299, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps317 : List Entry := [⟨⟨2,1,1⟩,⟨1,1,181⟩,181,48665,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,157⟩,157,61264,145000,[2403,2415,2461,2641,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,84⟩,84,63240,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨2,1,1⟩,⟨4,4,0⟩,0,63240,145000,[2434,2569,2703]⟩]
def x317 : Row := ⟨317, 31545742, [0, 344940, 370620, 319615], [3161231696422360, 3161231696422360, 3137694152571235]⟩
theorem quote317 : Ax.Narrow126.Refine128.Quote es u 63240 x317 := by
  exact ⟨ps317, by decide +kernel, by decide +kernel, by decide, by decide⟩

def xs128 : List Row := [x83,x89,x101,x131,x221,x239,x251,x257,x269,x281,x299,x317]
theorem valid128 : ∀ x∈xs128, Ax.Narrow126.Refine128.Quote es u 63240 x := by
  intro x hx
  simp only [xs128,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact quote83
  · exact quote89
  · exact quote101
  · exact quote131
  · exact quote221
  · exact quote239
  · exact quote251
  · exact quote257
  · exact quote269
  · exact quote281
  · exact quote299
  · exact quote317

theorem result {P H : Jet} {S : Finset (Ideal Ambient)} {i : Fin 2}
    {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}
    (z:AxHolds S P Crt word u i 63240 81 es H)
    (sx:wid P i≤19634) (sj:P.natDegree≤1013)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ 2091 := by
  exact Ax.Narrow126.Refine128.finish (s:={bankwideFree25.shape with U:=19634}) (c:=123456791)
    z sx sj on (by decide) xs128 valid128 (by decide +kernel) (by decide) (by decide +kernel)

end AX1
end Layer89
end
