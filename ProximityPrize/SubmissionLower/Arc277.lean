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
theorem sail9_3 : Page .std 3 9 7000 2538 31500 62 42725723969803786 := by
  refine run_page (i:=240) (x:=797428) (xs:=[
    ⟨269,800306⟩,
    ⟨357,829554⟩,
    ⟨505,905978⟩,
    ⟨711,1034238⟩,
    ⟨976,1218998⟩,
    ⟨1301,1465080⟩,
    ⟨1684,1818008⟩,
    ⟨2126,2226381⟩,
    ⟨2627,2689503⟩,
    ⟨3187,3207301⟩,
    ⟨3807,3780660⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_3blk0 : Coverage 3 9 7000 2538 31500 62 42725723969803786 393213 2141173 :=
  agree (xs:=[
    ⟨5756,94,1110454,46848890390479⟩,
    ⟨5854,89,1369069,49395533583447⟩,
    ⟨5931,87,1557388,51312792863635⟩,
    ⟨5989,85,1715045,52907714096797⟩,
    ⟨6034,83,1852595,54294581608577⟩,
    ⟨6070,81,1977271,55553135549730⟩,
    ⟨6111,80,2092583,56723654372443⟩,
    ⟨5913,62,2141172,57132687246946⟩]) sail9_3 (by decide +kernel)
theorem sail9_3Plan : ModePlan .std 3 9 :=
  assemble sail9_3 sail9_3blk0
end Aster71.Swell
end
