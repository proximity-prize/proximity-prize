import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail8_6 : Page 6 8 5404 1920 16000 60 10608186784235263 := by
  refine run_page (i:=128) (x:=402430) (xs:=[
    ⟨141,403447⟩,
    ⟨178,413574⟩,
    ⟨240,441210⟩,
    ⟨327,489192⟩,
    ⟨439,559026⟩,
    ⟨575,651587⟩,
    ⟨736,768736⟩,
    ⟨923,911856⟩,
    ⟨1134,1079415⟩,
    ⟨1369,1270986⟩,
    ⟨1630,1490762⟩,
    ⟨1915,1739518⟩,
    ⟨2225,2010111⟩,
    ⟨2560,2302538⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_6blk0 : Coverage 6 8 5404 1920 16000 60 10608186784235263 786426 2468432 :=
  agree (xs:=[
    ⟨4578,76,1373727,15604395828533⟩,
    ⟨4615,71,1564113,16216943869734⟩,
    ⟨4663,70,1707445,16711156488982⟩,
    ⟨4699,69,1824283,17111255009751⟩,
    ⟨4729,68,1928991,17468555745291⟩,
    ⟨4752,67,2018410,17775021477436⟩,
    ⟨4771,66,2099845,18052383104644⟩,
    ⟨4786,65,2172933,18301746962068⟩,
    ⟨4812,65,2243227,18543405890699⟩,
    ⟨4822,64,2305920,18758981594671⟩,
    ⟨4843,64,2363569,18957349561631⟩,
    ⟨4863,64,2418474,19147173691046⟩,
    ⟨4853,62,2468431,19315941027707⟩]) sail8_6 (by decide +kernel)
theorem sail8_6blk13 : Coverage 6 8 5404 1920 16000 60 10608186784235263 2468432 2498161 :=
  agree (xs:=[
    ⟨4835,60,2498160,19412096713732⟩]) sail8_6 (by decide +kernel)
theorem sailPlan8_6 : Plan 6 8 :=
  assemble sail8_6 (Coverage.join sail8_6blk0 sail8_6blk13)
end Aster71.Swell
end
