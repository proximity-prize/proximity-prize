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
theorem sail8_5 : Page 5 8 5404 1900 16000 60 10236407801872440 := by
  refine run_page (i:=132) (x:=416693) (xs:=[
    ⟨152,418916⟩,
    ⟨212,439943⟩,
    ⟨311,491512⟩,
    ⟨450,577618⟩,
    ⟨629,701396⟩,
    ⟨847,864399⟩,
    ⟨1105,1068035⟩,
    ⟨1402,1311024⟩,
    ⟨1740,1601930⟩,
    ⟨2117,1933253⟩,
    ⟨2533,2298874⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_5blk0 : Coverage 5 8 5404 1900 16000 60 10236407801872440 655355 2319851 :=
  agree (xs:=[
    ⟨4536,77,1258316,14936400978668⟩,
    ⟨4583,72,1462640,15571048751538⟩,
    ⟨4625,70,1610737,16060884256754⟩,
    ⟨4663,69,1731298,16462629573410⟩,
    ⟨4693,68,1834663,16807240159685⟩,
    ⟨4718,67,1927946,17116165099413⟩,
    ⟨4738,66,2010697,17391218740347⟩,
    ⟨4766,66,2085273,17641458172342⟩,
    ⟨4779,65,2152736,17865702442814⟩,
    ⟨4802,65,2214923,18074773121179⟩,
    ⟨4810,64,2271691,18261790758258⟩,
    ⟨4788,61,2319850,18418611115350⟩]) sail8_5 (by decide +kernel)
theorem sailPlan8_5 : Plan 5 8 :=
  assemble sail8_5 sail8_5blk0
end Aster71.Swell
end
