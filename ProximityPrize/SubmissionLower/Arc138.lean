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
theorem sail8_9 : Page 9 8 5404 1980 16000 60 12440393655680347 := by
  refine run_page (i:=134) (x:=420370) (xs:=[
    ⟨147,421350⟩,
    ⟨186,431924⟩,
    ⟨250,460362⟩,
    ⟨339,509287⟩,
    ⟨454,580759⟩,
    ⟨595,676462⟩,
    ⟨761,796980⟩,
    ⟨953,943634⟩,
    ⟨1170,1115663⟩,
    ⟨1413,1313492⟩,
    ⟨1682,1542201⟩,
    ⟨1976,1798808⟩,
    ⟨2295,2077253⟩,
    ⟨2640,2378405⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_9blk0 : Coverage 9 8 5404 1980 16000 60 12440393655680347 1179639 2852085 :=
  agree (xs:=[
    ⟨4698,74,1702370,17707549566810⟩,
    ⟨4745,71,1891757,18393759274849⟩,
    ⟨4779,69,2033832,18916307738464⟩,
    ⟨4815,68,2157093,19373933490185⟩,
    ⟨4842,67,2260363,19758663434213⟩,
    ⟨4851,65,2354627,20103910525674⟩,
    ⟨4884,65,2443847,20437910495080⟩,
    ⟨4899,64,2523352,20734132666120⟩,
    ⟨4926,64,2597473,21011697551419⟩,
    ⟨4936,63,2666680,21268929847923⟩,
    ⟨4959,63,2730807,21509459398128⟩,
    ⟨4981,63,2792146,21740675614895⟩,
    ⟨4970,61,2852084,21958266731108⟩]) sail8_9 (by decide +kernel)
theorem sail8_9blk13 : Coverage 9 8 5404 1980 16000 60 12440393655680347 2852085 3033481 :=
  agree (xs:=[
    ⟨4990,61,2909645,22172805823113⟩,
    ⟨5009,61,2964329,22377745844208⟩,
    ⟨5010,60,3016626,22572671348997⟩,
    ⟨5016,60,3033480,22637812260444⟩]) sail8_9 (by decide +kernel)
theorem sailPlan8_9 : Plan 9 8 :=
  assemble sail8_9 (Coverage.join sail8_9blk0 sail8_9blk13)
end Aster71.Swell
end
