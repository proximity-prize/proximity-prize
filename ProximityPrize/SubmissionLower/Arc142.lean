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
theorem sail8_11 : Page 11 8 5404 2022 16000 60 14139638231599094 := by
  refine run_page (i:=147) (x:=460094) (xs:=[
    ⟨169,462612⟩,
    ⟨232,484408⟩,
    ⟨337,538461⟩,
    ⟨485,629361⟩,
    ⟨674,759069⟩,
    ⟨906,931405⟩,
    ⟨1180,1146552⟩,
    ⟨1496,1404079⟩,
    ⟨1854,1717557⟩,
    ⟨2254,2069074⟩,
    ⟨2696,2457532⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_11blk0 : Coverage 11 8 5404 2022 16000 60 14139638231599094 1441781 3202492 :=
  agree (xs:=[
    ⟨4791,73,1954451,19408640584770⟩,
    ⟨4820,69,2142770,20119241656084⟩,
    ⟨4865,68,2290892,20705300881930⟩,
    ⟨4886,66,2416623,21193585002929⟩,
    ⟨4928,66,2528487,21640261784845⟩,
    ⟨4952,65,2632407,22048139260359⟩,
    ⟨4971,64,2725796,22415516241008⟩,
    ⟨4987,63,2813740,22760097349165⟩,
    ⟨5001,62,2898810,23093381472078⟩,
    ⟨5030,62,2980953,23419002255813⟩,
    ⟨5057,62,3057432,23724702573828⟩,
    ⟨5065,61,3130535,24009313104499⟩,
    ⟨5090,61,3202491,24295416534568⟩]) sail8_11 (by decide +kernel)
theorem sail8_11blk13 : Coverage 11 8 5404 2022 16000 60 14139638231599094 3202492 3390551 :=
  agree (xs:=[
    ⟨5095,60,3270395,24561737966616⟩,
    ⟨5117,60,3334754,24817645576977⟩,
    ⟨5137,60,3390550,25051266760112⟩]) sail8_11 (by decide +kernel)
theorem sailPlan8_11 : Plan 11 8 :=
  assemble sail8_11 (Coverage.join sail8_11blk0 sail8_11blk13)
end Aster71.Swell
end
