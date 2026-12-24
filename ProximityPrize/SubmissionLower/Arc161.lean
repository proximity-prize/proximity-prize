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
theorem sail8_17 : Page 17 8 5404 2218 16000 60 24764854697282845 := by
  refine run_page (i:=223) (x:=715338) (xs:=[
    ⟨393,775101⟩,
    ⟨564,876089⟩,
    ⟨735,991674⟩,
    ⟨906,1116484⟩,
    ⟨1077,1248037⟩,
    ⟨1248,1384741⟩,
    ⟨1419,1539447⟩,
    ⟨1590,1699784⟩,
    ⟨1760,1859274⟩,
    ⟨1931,2019765⟩,
    ⟨2102,2180302⟩,
    ⟨2273,2340874⟩,
    ⟨2444,2501472⟩,
    ⟨2615,2662091⟩,
    ⟨2786,2822726⟩,
    ⟨2957,2983375⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_17blk0 : Coverage 17 8 5404 2218 16000 60 24764854697282845 2228207 4398757 :=
  agree (xs:=[
    ⟨5060,71,2688382,26886880971475⟩,
    ⟨5098,68,2905610,27958966791571⟩,
    ⟨5115,65,3085805,28848889626035⟩,
    ⟨5138,63,3247851,29660172907080⟩,
    ⟨5175,62,3404966,30453507280037⟩,
    ⟨5232,62,3566430,31272134601415⟩,
    ⟨5266,61,3722583,32061912916370⟩,
    ⟨5317,61,3869380,32817022064499⟩,
    ⟨5344,60,4012580,33538687319295⟩,
    ⟨5388,60,4141305,34208425887984⟩,
    ⟨5424,60,4246626,34762511887860⟩,
    ⟨5453,60,4331468,35211311342080⟩,
    ⟨5476,60,4398756,35568785353273⟩]) sail8_17 (by decide +kernel)
theorem sail8_17blk13 : Coverage 17 8 5404 2218 16000 60 24764854697282845 4398757 4461501 :=
  agree (xs:=[
    ⟨5494,60,4451416,35849478160118⟩,
    ⟨5508,60,4492374,36068353171789⟩]) sail8_17 (by decide +kernel)
theorem sailPlan8_17 : Plan 17 8 :=
  assemble sail8_17 (Coverage.join sail8_17blk0 sail8_17blk13)
end Aster71.Swell
end
