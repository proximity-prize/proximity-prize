import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail8_18 : Page 18 8 5404 2262 16000 60 26871151739753230 := by
  refine run_page (i:=232) (x:=738922) (xs:=[
    ⟨237,739006⟩,
    ⟨250,740087⟩,
    ⟨273,744402⟩,
    ⟨304,753646⟩,
    ⟨344,769395⟩,
    ⟨393,792476⟩,
    ⟨451,823341⟩,
    ⟨518,862287⟩,
    ⟨593,908939⟩,
    ⟨678,964818⟩,
    ⟨771,1028895⟩,
    ⟨874,1102813⟩,
    ⟨985,1185368⟩,
    ⟨1106,1278226⟩,
    ⟨1235,1379975⟩,
    ⟨1373,1501882⟩,
    ⟨1520,1638745⟩,
    ⟨1676,1784084⟩,
    ⟨1841,1937886⟩,
    ⟨2014,2099207⟩,
    ⟨2197,2269903⟩,
    ⟨2388,2448104⟩,
    ⟨2589,2635668⟩,
    ⟨2798,2830727⟩,
    ⟨3016,3034209⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_18blk0 : Coverage 18 8 5404 2262 16000 60 26871151739753230 2359278 4455942 :=
  agree (xs:=[
    ⟨5088,71,2756886,28357942668684⟩,
    ⟨5121,68,2964141,29432484238811⟩,
    ⟨5174,67,3147491,30411578735161⟩,
    ⟨5202,65,3319998,31318175231964⟩,
    ⟨5244,64,3487091,32207690618614⟩,
    ⟨5282,63,3648254,33065817675256⟩,
    ⟨5296,61,3807755,33900858686282⟩,
    ⟨5329,60,3967477,34749117342355⟩,
    ⟨5380,60,4116648,35560289324236⟩,
    ⟨5425,60,4248270,36282043003939⟩,
    ⟨5464,60,4362343,36912019922587⟩,
    ⟨5496,60,4455941,37432983189381⟩]) sail8_18 (by decide +kernel)

theorem sail8_18blk12 : Coverage 18 8 5404 2262 16000 60 26871151739753230 4455942 4638947 :=
  agree (xs:=[
    ⟨5521,60,4529064,37844588345753⟩,
    ⟨5540,60,4584638,38158498217685⟩,
    ⟨5554,60,4625587,38390395297553⟩,
    ⟨5559,60,4638946,38473337050608⟩]) sail8_18 (by decide +kernel)

theorem sailPlan8_18 : Plan 18 8 :=
  assemble sail8_18 (Coverage.join sail8_18blk0 sail8_18blk12)

end Aster71.Swell
end
