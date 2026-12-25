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
theorem sail8_12 : Page 12 8 5404 2046 16000 60 14839048292732928 := by
  refine run_page (i:=148) (x:=460331) (xs:=[
    ⟨162,461405⟩,
    ⟨201,471617⟩,
    ⟨267,500143⟩,
    ⟨359,549828⟩,
    ⟨478,622777⟩,
    ⟨622,719306⟩,
    ⟨793,842052⟩,
    ⟨991,991834⟩,
    ⟨1215,1168019⟩,
    ⟨1465,1370276⟩,
    ⟨1741,1607854⟩,
    ⟨2044,1872294⟩,
    ⟨2373,2159451⟩,
    ⟨2728,2469320⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_12blk0 : Coverage 12 8 5404 2046 16000 60 14839048292732928 1572852 3359476 :=
  agree (xs:=[
    ⟨4844,73,2083386,20391023509479⟩,
    ⟨4880,70,2263894,21096554463664⟩,
    ⟨4897,67,2410472,21675699352182⟩,
    ⟨4945,67,2536430,22195368305616⟩,
    ⟨4959,65,2652577,22659487010178⟩,
    ⟨4983,64,2760001,23095126439594⟩,
    ⟨5019,64,2858829,23501021506576⟩,
    ⟨5036,63,2951636,23877915176086⟩,
    ⟨5050,62,3038893,24231450899829⟩,
    ⟨5062,61,3123208,24572481744687⟩,
    ⟨5090,61,3203794,24902907228201⟩,
    ⟨5099,60,3283419,25223694757954⟩,
    ⟨5125,60,3359475,25536161137860⟩]) sail8_12 (by decide +kernel)
theorem sail8_12blk13 : Coverage 12 8 5404 2046 16000 60 14839048292732928 3359476 3568801 :=
  agree (xs:=[
    ⟨5149,60,3429681,25826047698501⟩,
    ⟨5171,60,3494037,26092990561615⟩,
    ⟨5190,60,3549616,26324455860483⟩,
    ⟨5197,60,3568800,26409946523787⟩]) sail8_12 (by decide +kernel)
theorem sailPlan8_12 : Plan 12 8 :=
  assemble sail8_12 (Coverage.join sail8_12blk0 sail8_12blk13)
end Aster71.Swell
end
