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
theorem sail8_18 : Page 18 8 5404 2262 16000 60 23688145563201874 := by
  refine run_page (i:=189) (x:=578121) (xs:=[
    ⟨204,579119⟩,
    ⟨247,589278⟩,
    ⟨319,618450⟩,
    ⟨420,670718⟩,
    ⟨550,747820⟩,
    ⟨709,851392⟩,
    ⟨896,982235⟩,
    ⟨1113,1142760⟩,
    ⟨1358,1331872⟩,
    ⟨1632,1561573⟩,
    ⟨1935,1825861⟩,
    ⟨2266,2114651⟩,
    ⟨2627,2429671⟩,
    ⟨3016,2769164⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_18blk0 : Coverage 18 8 5404 2262 16000 60 23688145563201874 2359278 4639441 :=
  agree (xs:=[
    ⟨5141,71,2889561,29086143563784⟩,
    ⟨5175,67,3151542,30425961819207⟩,
    ⟨5202,64,3373305,31582857384093⟩,
    ⟨5257,63,3580100,32688270387106⟩,
    ⟨5306,62,3776465,33738180308211⟩,
    ⟨5329,60,3969118,34749117342355⟩,
    ⟨5390,60,4147558,35720196699271⟩,
    ⟨5444,60,4305521,36588443695132⟩,
    ⟨5489,60,4437157,37318028841181⟩,
    ⟨5524,60,4539541,37894090843395⟩,
    ⟨5551,60,4618522,38340660833675⟩,
    ⟨5559,60,4639440,38473337050608⟩]) sail8_18 (by decide +kernel)
theorem sailPlan8_18 : Plan 18 8 :=
  assemble sail8_18 sail8_18blk0
end Aster71.Swell
end
