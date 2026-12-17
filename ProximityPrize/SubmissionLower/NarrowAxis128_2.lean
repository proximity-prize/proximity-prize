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
namespace AX2
abbrev u : Bank := ⟨helperBank 4,145000⟩

abbrev es : List Point := [⟨2, 1, 15⟩, ⟨3, 1, 11⟩, ⟨4, 1, 10⟩, ⟨5, 1, 8⟩, ⟨6, 1, 7⟩, ⟨7, 1, 1⟩]

def ps83 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,10⟩,10,55350,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,10⟩,10,55350,145000,[2436,2578,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,55350,145000,[2703]⟩]
def x83 : Row := ⟨83, 120481928, [0, 69435], [4585188417006620]⟩
theorem quote83 : Ax.Narrow126.Refine128.Quote es u 55350 x83 := by
  exact ⟨ps83, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps89 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,12⟩,12,55350,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,12⟩,12,55350,145000,[2437,2583,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,55350,145000,[2703]⟩]
def x89 : Row := ⟨89, 112359551, [0, 72565], [4597712008709465]⟩
theorem quote89 : Ax.Narrow126.Refine128.Quote es u 55350 x89 := by
  exact ⟨ps89, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps101 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,16⟩,16,55350,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,16⟩,16,55350,145000,[2436,2578,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,55350,145000,[2703]⟩]
def x101 : Row := ⟨101, 99009901, [0, 78825], [4567567296556910]⟩
theorem quote101 : Ax.Narrow126.Refine128.Quote es u 55350 x101 := by
  exact ⟨ps101, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps131 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,27⟩,27,55350,145000,[2401,2405,2421,2483,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,27⟩,27,55350,145000,[2433,2564,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,55350,145000,[2703]⟩]
def x131 : Row := ⟨131, 76335878, [0, 96040], [4566985686130475]⟩
theorem quote131 : Ax.Narrow126.Refine128.Quote es u 55350 x131 := by
  exact ⟨ps131, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps209 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,63⟩,63,35026,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,63⟩,63,37188,145000,[2422,2508,2703]⟩, ⟨⟨2,1,1⟩,⟨2,2,0⟩,0,55350,145000,[2443,2613,2703]⟩]
def x209 : Row := ⟨209, 47846890, [0, 152380], [4562355286342595]⟩
theorem quote209 : Ax.Narrow126.Refine128.Quote es u 55350 x209 := by
  exact ⟨ps209, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps233 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,76⟩,76,36324,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,76⟩,76,37837,145000,[2419,2493,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,5⟩,5,55350,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,5⟩,5,55350,145000,[2425,2523,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,55350,145000,[2602,2703]⟩]
def x233 : Row := ⟨233, 42918455, [0, 172725, 116960], [3556023963194135, 3270338110432775]⟩
theorem quote233 : Ax.Narrow126.Refine128.Quote es u 55350 x233 := by
  exact ⟨ps233, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps251 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,89⟩,89,38053,145000,[2405,2424,2498,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,89⟩,89,39350,145000,[2420,2498,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,31⟩,31,55350,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,31⟩,31,55350,145000,[2424,2518,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,55350,145000,[2527,2703]⟩]
def x251 : Row := ⟨251, 39840638, [0, 193070, 157650], [3373370068221245, 3217503156805460]⟩
theorem quote251 : Ax.Narrow126.Refine128.Quote es u 55350 x251 := by
  exact ⟨ps251, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps263 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,99⟩,99,39350,145000,[2404,2420,2482,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,99⟩,99,40647,145000,[2418,2489,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,49⟩,49,55350,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,49⟩,49,55350,145000,[2422,2508,2703]⟩, ⟨⟨2,1,1⟩,⟨3,3,0⟩,0,55350,145000,[2480,2703]⟩]
def x263 : Row := ⟨263, 38022814, [0, 208720, 185820], [3235884268851875, 3143376596692820]⟩
theorem quote263 : Ax.Narrow126.Refine128.Quote es u 55350 x263 := by
  exact ⟨ps263, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps287 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,125⟩,125,43025,145000,[2404,2419,2478,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,125⟩,125,44107,145000,[2417,2483,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,90⟩,90,55350,145000,[2403,2415,2461,2641,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,90⟩,90,55350,145000,[2420,2498,2703]⟩, ⟨⟨2,1,10⟩,⟨3,3,0⟩,0,55350,145000,[2401,2405,2421,2483,2703]⟩, ⟨⟨5,1,1⟩,⟨3,3,0⟩,0,55350,145000,[2498,2703]⟩]
def x287 : Row := ⟨287, 34843206, [0, 249410, 249985], [3165738217514885, 3143686126108835]⟩
theorem quote287 : Ax.Narrow126.Refine128.Quote es u 55350 x287 := by
  exact ⟨ps287, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps299 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,142⟩,142,45187,145000,[2404,2419,2478,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,142⟩,142,46268,145000,[2416,2479,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,112⟩,112,55350,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,112⟩,112,55350,145000,[2418,2488,2703]⟩, ⟨⟨2,1,15⟩,⟨3,3,32⟩,32,55350,145000,[2401,2405,2421,2483,2703]⟩, ⟨⟨3,1,1⟩,⟨3,3,32⟩,32,55350,145000,[2417,2483,2703]⟩, ⟨⟨2,1,1⟩,⟨4,4,0⟩,0,55350,145000,[2468,2703]⟩]
def x299 : Row := ⟨299, 33444817, [0, 276015, 284415, 214565], [2981956777977125, 2973032891913845, 2900756766437255]⟩
theorem quote299 : Ax.Narrow126.Refine128.Quote es u 55350 x299 := by
  exact ⟨ps299, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps311 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,162⟩,162,47782,145000,[2402,2410,2441,2562,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,162⟩,162,48864,145000,[2414,2468,2680,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,136⟩,136,55350,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,136⟩,136,55350,145000,[2416,2479,2703]⟩, ⟨⟨2,1,15⟩,⟨3,3,72⟩,72,55350,145000,[2401,2405,2421,2483,2703]⟩, ⟨⟨3,1,1⟩,⟨3,3,72⟩,72,55350,145000,[2415,2474,2703]⟩, ⟨⟨2,1,1⟩,⟨4,4,0⟩,0,55350,145000,[2419,2494,2703]⟩]
def x311 : Row := ⟨311, 32154341, [0, 307315, 321975, 277165], [2889306293661020, 2888164527397220, 2854578032345360]⟩
theorem quote311 : Ax.Narrow126.Refine128.Quote es u 55350 x311 := by
  exact ⟨ps311, by decide +kernel, by decide +kernel, by decide, by decide⟩

def ps323 : List Entry := [⟨⟨2,1,15⟩,⟨1,1,188⟩,188,50810,145000,[2403,2415,2462,2645,2703]⟩, ⟨⟨3,1,1⟩,⟨1,1,188⟩,188,51891,145000,[2414,2469,2684,2703]⟩, ⟨⟨2,1,15⟩,⟨2,2,163⟩,163,55350,145000,[2403,2414,2457,2625,2703]⟩, ⟨⟨3,1,1⟩,⟨2,2,163⟩,163,55350,145000,[2415,2473,2701,2703]⟩, ⟨⟨2,1,15⟩,⟨3,3,115⟩,115,55350,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨3,1,1⟩,⟨3,3,115⟩,115,55350,145000,[2414,2469,2684,2703]⟩, ⟨⟨2,1,15⟩,⟨4,4,21⟩,21,55350,145000,[2402,2409,2437,2546,2703]⟩, ⟨⟨3,1,1⟩,⟨4,4,21⟩,21,55350,145000,[2414,2469,2684,2703]⟩, ⟨⟨2,1,1⟩,⟨5,5,0⟩,0,55350,145000,[2451,2654,2703]⟩]
def x323 : Row := ⟨323, 30959753, [0, 348005, 364230, 344460, 252700], [2792936714099600, 2792936714099600, 2787197781942920, 2760561240987080]⟩
theorem quote323 : Ax.Narrow126.Refine128.Quote es u 55350 x323 := by
  exact ⟨ps323, by decide +kernel, by decide +kernel, by decide, by decide⟩

def xs128 : List Row := [x83,x89,x101,x131,x209,x233,x251,x263,x287,x299,x311,x323]
theorem valid128 : ∀ x∈xs128, Ax.Narrow126.Refine128.Quote es u 55350 x := by
  intro x hx
  simp only [xs128,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact quote83
  · exact quote89
  · exact quote101
  · exact quote131
  · exact quote209
  · exact quote233
  · exact quote251
  · exact quote263
  · exact quote287
  · exact quote299
  · exact quote311
  · exact quote323

theorem result {P H : Jet} {S : Finset (Ideal Ambient)} {i : Fin 2}
    {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}
    (z:AxHolds S P Crt word u i 55350 81 es H)
    (sx:wid P i≤19634) (sj:P.natDegree≤1013)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ 1892 := by
  exact Ax.Narrow126.Refine128.finish (s:={bankwideFree25.shape with U:=19634}) (c:=123456791)
    z sx sj on (by decide) xs128 valid128 (by decide +kernel) (by decide) (by decide +kernel)

end AX2
end Layer89
end
