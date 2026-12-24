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
theorem sail8_21 : Page 21 8 5404 2415 16000 60 35766061192643463 := by
  refine run_page (i:=256) (x:=813442) (xs:=[
    ⟨441,876986⟩,
    ⟨626,984755⟩,
    ⟨811,1108461⟩,
    ⟨997,1242940⟩,
    ⟨1182,1384049⟩,
    ⟨1367,1549657⟩,
    ⟨1552,1722788⟩,
    ⟨1738,1897046⟩,
    ⟨1923,2070497⟩,
    ⟨2108,2244037⟩,
    ⟨2293,2417643⟩,
    ⟨2479,2592238⟩,
    ⟨2664,2765932⟩,
    ⟨2849,2939655⟩,
    ⟨3034,3113403⟩,
    ⟨3220,3288109⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_21blk0 : Coverage 21 8 5404 2415 16000 60 35766061192643463 2752491 5175341 :=
  agree (xs:=[
    ⟨5314,71,3325230,36072488457529⟩,
    ⟨5319,65,3645352,37962104622890⟩,
    ⟨5382,63,3936422,39800102828553⟩,
    ⟨5436,61,4220365,41583667509529⟩,
    ⟨5506,60,4495118,43338099160434⟩,
    ⟨5588,60,4735015,44916930772201⟩,
    ⟨5655,60,4931028,46221797986109⟩,
    ⟨5706,60,5080233,47232451214843⟩,
    ⟨5742,60,5185553,47950607239997⟩]) sail8_21 (by decide +kernel)
theorem sailPlan8_21 : Plan 21 8 :=
  assemble sail8_21 sail8_21blk0
end Aster71.Swell
end
