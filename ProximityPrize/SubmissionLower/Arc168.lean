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
theorem sail7_20 : Page 20 7 6485 3002 24000 67 59416139117393119 := by
  refine run_page (i:=241) (x:=747332) (xs:=[
    ⟨268,749684⟩,
    ⟨349,773830⟩,
    ⟨484,837806⟩,
    ⟨673,947238⟩,
    ⟨915,1105030⟩,
    ⟨1212,1315926⟩,
    ⟨1562,1580633⟩,
    ⟨1966,1934268⟩,
    ⟨2424,2336433⟩,
    ⟨2937,2787068⟩,
    ⟨3502,3283492⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_20blk0 : Coverage 20 7 6485 3002 24000 67 59416139117393119 2621420 4818151 :=
  agree (xs:=[
    ⟨6506,96,3186322,74671984832359⟩,
    ⟨6532,88,3529123,79319071393109⟩,
    ⟨6602,84,3844388,83796644612429⟩,
    ⟨6654,80,4151135,88138835349612⟩,
    ⟨6742,78,4456206,92537406483362⟩,
    ⟨6797,75,4763121,96903457837605⟩,
    ⟨6821,75,4818150,97735789469520⟩]) sail7_20 (by decide +kernel)
theorem sailPlan7_20 : Plan 20 7 :=
  assemble sail7_20 sail7_20blk0
end Aster71.Swell
end
