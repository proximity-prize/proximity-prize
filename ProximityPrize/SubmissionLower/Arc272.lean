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
theorem sail8_18 : Page .std 18 8 7000 2876 31500 62 72678482898435766 := by
  refine run_page (i:=290) (x:=943540) (xs:=[
    ⟨319,946030⟩,
    ⟨407,972250⟩,
    ⟨553,1042762⟩,
    ⟨758,1164723⟩,
    ⟨1022,1342046⟩,
    ⟨1344,1602944⟩,
    ⟨1725,1953661⟩,
    ⟨2164,2358664⟩,
    ⟨2662,2818604⟩,
    ⟨3218,3332415⟩,
    ⟨3834,3901864⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_18blk0 : Coverage 18 8 7000 2876 31500 62 72678482898435766 2359278 4639207 :=
  agree (xs:=[
    ⟨6602,91,2810369,77658630841525⟩,
    ⟨6645,87,3027454,80661087949202⟩,
    ⟨6700,85,3213074,83292979854643⟩,
    ⟨6728,82,3391114,85774800989457⟩,
    ⟨6765,80,3557520,88133253817258⟩,
    ⟨6837,80,3716126,90429253914238⟩,
    ⟨6843,77,3874601,92632028294098⟩,
    ⟨6910,77,4027868,94847525605184⟩,
    ⟨6929,75,4179719,96985903233775⟩,
    ⟨6968,74,4328864,99109134830350⟩,
    ⟨6979,72,4475648,101182235218978⟩,
    ⟨7013,71,4622726,103274504645846⟩,
    ⟨6784,62,4639206,103452229660542⟩]) sail8_18 (by decide +kernel)
theorem sail8_18Plan : ModePlan .std 18 8 :=
  assemble sail8_18 sail8_18blk0
end Aster71.Swell
end
